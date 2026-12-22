import TamarinDyLean.Equations.TermLemmas
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.FreeMessages

namespace TamarinDyLean.FreshPath
open DY Tamarin Tamarin.Semantics

/-- Select a field through declared free constructors. The path indexes
arguments from the outside inward. -/
def select (sig : Signature) : List Nat → TheoryTerm → Option TheoryTerm
  | [], t => some t
  | i :: path, .app f xs =>
    if freeSym sig f && sig.hasSym f xs.length then xs[i]?.bind (select sig path) else none
  | _ :: _, _ => none

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

private def readValue : List Nat → Bytes → Option Bytes
  | [], b => some b
  | i :: path, b => (b.view? AppF).bind fun app => app.args[i]?.bind (readValue path)

private theorem selected {sig : Signature} (ok : SigOK sig) (σ : GSubst FV PV)
    {path : List Nat} {t a : TheoryTerm} (found : select sig path t = some a) :
    readValue path (vl sig id (t.inst σ)) = some (vl sig id (a.inst σ)) := by
  induction path generalizing t with
  | nil => obtain rfl := Option.some.inj found; rfl
  | cons i path ih =>
    cases t with
    | var => cases found
    | pub => cases found
    | fresh f => exact nomatch f
    | app f xs =>
      simp only [select] at found
      split at found
      next h =>
        obtain ⟨free,decl⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp found
        rw [Term.inst_app,vl_app ok.natsyms (by simpa using decl),app_of_freeSym _ free]
        simp only [readValue,view_node,Option.bind_some,List.getElem?_map,hv,Option.map_some]
        exact ih rest
      next => contradiction

def check (sig : Signature) (index : Nat) (path : List Nat) (r : Rule) (a : Fact TheoryTerm) : Bool :=
  ((a.args[index]?).bind (select sig path)).any fun t =>
    t.declared sig && r.premises.contains ⟨"Fr",false,[t]⟩

private theorem consumes {T : Theory} (ok : SigOK T.sig) {g : GroundRuleInstance FV PV T.sig.equations}
    (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    {f : GFact FV PV T.sig.equations} (act : f ∈ g.actions) (index : Nat) (path : List Nat)
    (checks : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.actions.all fun a =>
      a.name != f.name || check T.sig index path r a) = true)
    (key : M) (field : f.args[index]? = some (Msg.cls T.sig.equations key)) :
    ∃ a : M, a.Built T.sig ∧ readValue path (vl T.sig id key) = some (vl T.sig id a) ∧
      ⟨"Fr",false,[a.cls T.sig.equations]⟩ ∈ g.premises := by
  obtain ⟨r,hr,σ,sorted,rfl⟩ := inst
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp act
  have hc : check T.sig index path r p = true := by
    simpa [Fact.inst] using List.all_eq_true.mp (List.all_eq_true.mp checks r hr) p hp
  cases hidx : p.args[index]? with
  | none => simp [check,hidx] at hc
  | some root =>
    cases hx : select T.sig path root with
    | none => simp [check,hidx,hx] at hc
    | some leaf =>
      simp [check,hidx,hx] at hc
      simp only [Fact.inst,List.getElem?_map,hidx,Option.map_some,Option.some.injEq] at field
      refine ⟨leaf.inst σ,Term.inst_built ok.natsyms sorted _ hc.1,?_,?_⟩
      · rw [← ok.respects inj_id field]
        exact selected ok σ hx
      · exact List.mem_map.mpr ⟨⟨"Fr",false,[leaf]⟩,hc.2,rfl⟩

/-- If two actions use an equal field, a common constructor path to a fresh
premise identifies their execution positions. -/
theorem time {T : Theory} (ok : SigOK T.sig) {tr : Trace FV PV T.sig.equations}
    (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {f g : GFact FV PV T.sig.equations} (i j : Nat) (path : List Nat)
    (first : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.actions.all fun a =>
      a.name != f.name || check T.sig i path r a) = true)
    (second : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r => r.actions.all fun a =>
      a.name != g.name || check T.sig j path r a) = true)
    (key : M) (left : f.args[i]? = some (Msg.cls T.sig.equations key))
    (right : g.args[j]? = some (Msg.cls T.sig.equations key))
    {u v : Rat} (seenF : tr.actionOccursAt f u) (seenG : tr.actionOccursAt g v) : u = v := by
  obtain ⟨ex,hv,rfl⟩ := valid
  obtain ⟨k,rfl,⟨hk,hlen⟩,hf⟩ := seenF
  obtain ⟨l,rfl,⟨hl,llen⟩,hg⟩ := seenG
  simp only [Execution.trace,traceOf_length] at hlen llen
  obtain ⟨a,ba,ha,ma⟩ := consumes ok (followsSteps_instance hv.2.1 (k := k-1) (by omega))
    ((traceOf_at ex.seq hk hlen f).mp hf) i path first key left
  obtain ⟨b,bb,hb,mb⟩ := consumes ok (followsSteps_instance hv.2.1 (k := l-1) (by omega))
    ((traceOf_at ex.seq hl llen g).mp hg) j path second key right
  have same := ok.decides inj_id ba bb (Option.some.inj (ha.symm.trans hb))
  rw [← same] at mb
  have indices := ex.fresh_consumers_unique hv (fun r hr p hp =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp clean r hr) p hp)) _
    (i := k-1) (j := l-1) (by omega) (by omega) ma mb
  exact congrArg Nat.cast (show k = l by omega)

end TamarinDyLean.FreshPath
