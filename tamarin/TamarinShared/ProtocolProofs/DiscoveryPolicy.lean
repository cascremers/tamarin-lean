import TamarinShared.ProtocolProofs.DiscoveryDerivation
import TamarinShared.PairClass

namespace Tamarin.Semantics.DiscoveryMask
open Exposure
abbrev M := Msg FV PV
abbrev Q (E : List Equation) := MsgE FV PV E
abbrev lit (s : String) : M := .pub s.toUTF8
abbrev tagged (s : String) (m : M) : M := .app "pair" [lit s,m]

structure Policy where
  columns : String → List (Nat × Layout)
  wire : String → Bool
  packet : String → Layout

variable {α : Type}

def Policy.basic (P : Policy) (p : Fact α) : List (α × Layout) :=
  (P.columns p.name).filterMap fun (i,s) => p.args[i]?.map (·,s)

def Policy.payload (P : Policy) (p : Fact α) : Option α :=
  if P.wire p.name then p.args[3]? else none

private theorem payload_inst {E} (P : Policy) (p : Fact TheoryTerm) (σ : GSubst FV PV) :
    P.payload (p.inst E σ) = (P.payload p).map (fun t => (t.inst σ).cls E) := by
  simp only [Policy.payload,Fact.inst,List.getElem?_map]
  split <;> rfl

abbrev Packet {E} (P : Policy) (view : Q E → Bits) (x : Q E) : Prop :=
  (∃ s : String, x = Msg.cls E (lit s)) ∨
    ∃ (s : String) (m : M), x = Msg.cls E (tagged s m) ∧ view x = (P.packet s).bits

structure TagLaws (E : List Equation) : Prop where
  literals : ∀ {s t : String}, Msg.cls E (lit s) = Msg.cls E (lit t) → s = t
  disjoint : ∀ (pub tag : String) (m : M), Msg.cls E (lit pub) ≠ Msg.cls E (tagged tag m)
  tags : ∀ {a b : String} {x y : M}, Msg.cls E (tagged a x) = Msg.cls E (tagged b y) → a = b

theorem Packet.value {E} {P : Policy} {view : Q E → Bits} (laws : TagLaws E)
    {s : String} {m : M} (h : Packet P view (Msg.cls E (tagged s m))) :
    view (Msg.cls E (tagged s m)) = (P.packet s).bits := by
  rcases h with ⟨a,litEq⟩ | ⟨b,y,pairEq,v⟩
  · exact (laws.disjoint a s m litEq.symm).elim
  · obtain rfl := laws.tags pairEq
    exact v

structure Safe {E} (P : Policy) (view : Q E → Bits) (f : GFact FV PV E) : Prop where
  fields : ∀ xs ∈ P.basic f, view xs.1 = xs.2.bits
  wire : ∀ x, P.payload f = some x → Packet P view x
  service : f.name = "Secret" → f.args[1]? = some (Msg.cls E (lit "RSC")) →
    ∀ x, f.args[2]? = some x → view x = marked

def Policy.inputs (P : Policy) (p : Fact TheoryTerm) : List (TheoryTerm × Layout) :=
  P.basic p ++ match P.payload p with
    | some (.app "pair" [.pub s,m]) => [(.app "pair" [.pub s,m],P.packet s)]
    | _ => []

def Policy.outputs (P : Policy) (p : Fact TheoryTerm) : List (TheoryTerm × Layout) :=
  P.inputs p ++ (if p.name == "Secret" && p.args[1]? == some (.pub "RSC") then
    (p.args[2]?.map (·,Layout.full)).toList else [])

private theorem basic_inst {E} (P : Policy) (p : Fact TheoryTerm) (σ : GSubst FV PV) :
    P.basic (p.inst E σ) = (P.basic p).map (fun a => (Msg.cls E (a.1.inst σ),a.2)) := by
  simp only [Policy.basic,Fact.inst,List.getElem?_map,List.map_filterMap]
  congr 1
  funext ⟨i,s⟩
  cases h : p.args[i]? <;> rfl

theorem input_values {E} (P : Policy) {ex : Execution FV PV E} {reg : String}
    (ok : (model ex reg).Respects E) (laws : TagLaws E) (p : Fact TheoryTerm) (σ : GSubst FV PV)
    (h : Safe P ((model ex reg).onClass ok) (p.inst E σ)) (a : TheoryTerm × Layout) (ha : a ∈ P.inputs p) :
    (encode a.1).eval (environment ex reg σ) = a.2.bits := by
  rw [sound]
  rcases List.mem_append.mp ha with basic | wire
  · exact h.fields _ (basic_inst P p σ ▸ List.mem_map_of_mem basic)
  · unfold Policy.inputs at *
    split at wire
    next s m eq =>
      obtain rfl := List.mem_singleton.mp wire
      apply Packet.value (P := P) (view := (model ex reg).onClass ok) (s := s) (m := m.inst σ) laws
      apply h.wire
      rw [payload_inst,eq]
      rfl
    next => contradiction

def Policy.compatible (P : Policy) (r : Rule) (p : Fact TheoryTerm) : Bool :=
  (p.name != "Secret" || (p.args[1]?.any fun t => match t with | .pub _ => true | _ => false)) &&
  (match P.payload p with
   | none | some (.pub _) | some (.app "pair" [.pub _,_]) => true
   | some t => r.premises.any (fun q => P.payload q == some t))

theorem safe_of_outputs {E} (P : Policy) {ex : Execution FV PV E} {reg : String}
    (ok : (model ex reg).Respects E) (laws : TagLaws E) (r : Rule) (p : Fact TheoryTerm) (σ : GSubst FV PV)
    (pre : ∀ q ∈ r.premises, Safe P ((model ex reg).onClass ok) (q.inst E σ))
    (fits : P.compatible r p = true)
    (values : ∀ a ∈ P.outputs p, (encode a.1).eval (environment ex reg σ) = a.2.bits) :
    Safe P ((model ex reg).onClass ok) (p.inst E σ) := by
  unfold Policy.compatible at fits
  simp only [Bool.and_eq_true] at fits
  have cfg := fits
  have value (a : TheoryTerm × Layout) (ha : a ∈ P.outputs p) :
      (model ex reg).eval (a.1.inst σ) = a.2.bits := (sound ex reg σ _).symm.trans (values _ ha)
  constructor
  · intro a ha
    rw [basic_inst] at ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact value _ (List.mem_append_left _ (List.mem_append_left _ hb))
  · intro x hx
    rw [payload_inst] at hx
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hx
    generalize hp : P.payload p = w at cfg
    rw [ht] at hp
    subst w
    rcases cfg with ⟨_,wire⟩
    split at wire
    next => contradiction
    next s eq =>
      cases eq
      exact Or.inl ⟨s,rfl⟩
    next s m eq =>
      cases eq
      refine Or.inr ⟨s,m.inst σ,rfl,value (.app "pair" [.pub s,m],P.packet s) (List.mem_append_left _ (List.mem_append_right _ ?_))⟩
      simp only [ht,List.mem_singleton]
    next z eq =>
      obtain ⟨q,hq,payload⟩ := List.any_eq_true.mp wire
      have actual := (pre q hq).wire
      apply actual
      rw [payload_inst,beq_iff_eq.mp payload]
      cases eq
      rfl
  · intro name tag x hx
    change p.name = "Secret" at name
    change (p.args.map _)[1]? = _ at tag
    change (p.args.map _)[2]? = _ at hx
    rw [List.getElem?_map] at tag hx
    obtain ⟨t,ht,e⟩ := Option.map_eq_some_iff.mp tag
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hx
    have scalar := cfg.1
    simp only [name,bne_self_eq_false,Bool.false_or,ht,Option.any_some] at scalar
    cases t with
    | pub s =>
      obtain rfl : s = "RSC" := laws.literals e
      apply value (v,.full) (List.mem_append_right _ ?_)
      simp [name,ht,hv]
    | fresh | var | app => contradiction

end Tamarin.Semantics.DiscoveryMask
