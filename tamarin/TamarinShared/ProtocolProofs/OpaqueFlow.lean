import TamarinShared.ProtocolProofs.SealedFlow
import TamarinShared.ProtocolProofs.ExposureFlow

namespace Tamarin.Semantics.OpaqueFlow
open Exposure
open SealedExposure (Atom)

abbrev Views := FunctionSymbolName → Option ArgumentView
mutual
def encode (ops : Views) : TheoryTerm → Expr Atom
  | .fresh v => nomatch v
  | .pub _ => .zero
  | .var v => .var (.variable v)
  | .app f xs => match ops f with
    | none => .var (.box f xs)
    | some v => v.expr (encodeList ops xs)
def encodeList (ops : Views) : List TheoryTerm → List (Expr Atom)
  | [] => []
  | x :: xs => encode ops x :: encodeList ops xs
end

structure Observer (E : List Equation) (ops : Views) where
  view : MsgE FV PV E → Bits
  literal : ∀ p : PV, view (Msg.cls E (.pub p)) = clear
  ordinary : ∀ f xs op, ops f = some op →
    view (Msg.cls E (.app f xs)) = op.run (xs.map (fun x => view (Msg.cls E x)))

variable {E : List Equation} {ops : Views}
def Observer.value (C : Observer E ops) (σ : GSubst FV PV) : Atom → Bits
  | .variable v => C.view (Msg.cls E (σ v))
  | .box f xs => C.view (Msg.cls E (((.app f xs : TheoryTerm)).inst σ))

mutual
theorem sound (C : Observer E ops) (σ : GSubst FV PV) (t : TheoryTerm) :
    (encode ops t).eval (C.value σ) = C.view (Msg.cls E (t.inst σ)) := by
  cases t with
  | fresh v => cases v
  | pub s => exact (C.literal _).symm
  | var => rfl
  | app f xs =>
    rw [encode]
    split
    · rfl
    · rename_i op h
      rw [ArgumentView.eval_expr,soundList,Term.inst_app,C.ordinary f _ op h,List.map_map]
      rfl
theorem soundList (C : Observer E ops) (σ : GSubst FV PV) (xs : List TheoryTerm) :
    (encodeList ops xs).map (Expr.eval (C.value σ)) = xs.map (fun t => C.view (Msg.cls E (t.inst σ))) := by
  cases xs with
  | nil => rfl
  | cons t ts => simp only [encodeList,List.map_cons,sound C σ t,soundList C σ ts]
end

def inputs (ops : Views) (cols : Columns) (r : Rule) :=
  (r.premises.flatMap (select cols)).flatMap fun t => (encode ops t).fields

def exceptions (ops : Views) (cols : Columns) (rs : List Rule) :=
  rs.flatMap fun r => ((r.conclusions.flatMap (select cols)).flatMap (fun t => (encode ops t).needs)).eraseDups.filterMap fun a =>
    if (SealedExposure.publicSort a || (inputs ops cols r).contains a) then none else some (r,a)

def Safe (C : Observer E ops) (cols : Columns) (f : GFact FV PV E) := ∀ x ∈ select cols f, C.view x = clear

theorem Observer.input (C : Observer E ops) (cols : Columns) {r : Rule} {σ : GSubst FV PV}
    (pre : ∀ p ∈ r.premises, Safe C cols (p.inst E σ)) (a : Atom) (field : a ∈ inputs ops cols r) :
    C.value σ a = clear := by
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp field
  obtain ⟨p,hp,sel⟩ := List.mem_flatMap.mp hu
  have selected := List.mem_map_of_mem (f := fun z : TheoryTerm => (z.inst σ).cls E) sel
  rw [← select_inst] at selected
  exact (encode ops u).clear_fields _ ((sound C σ u).trans (pre p hp _ selected)) a mem

theorem preserves (C : Observer E ops) (cols : Columns) {T : Theory} {r : Rule} {rs : List Rule}
    (member : r ∈ rs) {σ : GSubst FV PV} (sorted : σ.RespectsSorts T.sig)
    (nat : ∀ x : Msg FV PV, x.IsNat → C.view (Msg.cls E x) = clear)
    (pre : ∀ p ∈ r.premises, Safe C cols (p.inst E σ))
    (extra : ∀ a, (r,a) ∈ exceptions ops cols rs → C.value σ a = clear) :
    ∀ q ∈ r.conclusions, Safe C cols (q.inst E σ) := by
  intro q hq x hx
  rw [select_inst] at hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  rw [← sound C σ t]
  apply Expr.clear_of_needs
  intro a ha
  by_cases h : SealedExposure.publicSort a = true
  · cases a with
    | box => contradiction
    | «variable» v =>
      simp only [SealedExposure.publicSort,Bool.or_eq_true,beq_iff_eq] at h
      have dom := sorted v
      rcases h with p | n
      · rw [p] at dom
        obtain ⟨b,hb⟩ := dom
        change C.view (Msg.cls E (σ v)) = _
        rw [hb,C.literal]
      · rw [n] at dom
        exact nat _ dom
  by_cases field : a ∈ inputs ops cols r
  · exact C.input cols pre a field
  apply extra
  apply List.mem_flatMap.mpr
  refine ⟨r,member,List.mem_filterMap.mpr ⟨a,List.mem_eraseDups.mpr ?_,?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨t,List.mem_flatMap.mpr ⟨q,hq,ht⟩,ha⟩
  · simp [h,field,List.contains_iff_mem]

end Tamarin.Semantics.OpaqueFlow
