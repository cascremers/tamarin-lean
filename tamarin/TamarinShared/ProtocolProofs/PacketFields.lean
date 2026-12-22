import TamarinShared.ProtocolProofs.ConstructorSchedule
import TamarinShared.ProtocolProofs.ExecutionAgreement
import TamarinShared.PairClass

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure TupleTags
abbrev Message := Msg FV PV
private abbrev lit (s : String) : Message := .pub s.toUTF8
private abbrev tagged (s : String) (m : Message) : Message := .app "pair" [lit s,m]

/-- Ordinary state columns and public fields of each secure-channel packet.
Paths are relative to the body, immediately after its public type tag. -/
structure PacketPolicy where
  columns : Columns
  channels : List String
  index : Nat
  paths : String → List (List Side)

def PacketPolicy.payload {α : Type} (P : PacketPolicy) (p : Fact α) : Option α :=
  if P.channels.contains p.name then p.args[P.index]? else none

private theorem payload_inst {E} (P : PacketPolicy) (p : Fact TheoryTerm) (σ : GSubst FV PV) :
    P.payload (p.inst E σ) = (P.payload p).map (fun t => (t.inst σ).cls E) := by
  simp only [PacketPolicy.payload,Fact.inst,List.getElem?_map]
  split <;> rfl

def PacketPolicy.exposed (P : PacketPolicy) (p : Fact TheoryTerm) : List TheoryTerm :=
  match P.payload p with
  | some (.app "pair" [.pub tag,b]) => (P.paths tag).filterMap fun path => rawField path b
  | _ => []

def PacketPolicy.terms (P : PacketPolicy) (p : Fact TheoryTerm) := select P.columns p ++ P.exposed p

def PacketPolicy.compatible (P : PacketPolicy) (r : Rule) (p : Fact TheoryTerm) : Bool :=
  match P.payload p with
  | none | some (.pub _) => true
  | some (.app "pair" [.pub tag,b]) => (P.paths tag).all fun path => (rawField path b).isSome
  | some t => r.premises.any fun q => P.payload q == some t

structure PacketLaws (E : List Equation) : Prop where
  signature : TagSignature FV PV E
  separate : ∀ s tag (m : Message), Msg.cls E (lit s) ≠ Msg.cls E (tagged tag m)

structure PacketPolicy.Safe {E} (P : PacketPolicy) (view : Q E → Bits) (f : GFact FV PV E) : Prop where
  fields : ∀ x ∈ select P.columns f, view x = clear
  packet : ∀ x, P.payload f = some x → ∀ tag (body : Message), x = Msg.cls E (tagged tag body) →
    ∀ path ∈ P.paths tag, view (field path (Msg.cls E body)) = clear

theorem PacketPolicy.input {E} (P : PacketPolicy) (laws : PacketLaws E) {view : Q E → Bits}
    {p : Fact TheoryTerm} {σ : GSubst FV PV} (safe : P.Safe view (p.inst E σ)) (t : TheoryTerm) (ht : t ∈ P.terms p) :
    view ((t.inst σ).cls E) = clear := by
  rcases List.mem_append.mp ht with basic | extra
  · exact safe.fields _ (select_inst P.columns p σ ▸ List.mem_map_of_mem basic)
  unfold exposed at extra
  split at extra
  next tag b h =>
    obtain ⟨path,mem,eq⟩ := List.mem_filterMap.mp extra
    rw [← field_sound laws.signature.fstEq laws.signature.sndEq σ path b t eq]
    exact safe.packet _ (by rw [payload_inst,h]; rfl) tag (b.inst σ) rfl path mem
  next => contradiction

theorem PacketPolicy.output {E} (P : PacketPolicy) (laws : PacketLaws E) {view : Q E → Bits}
    {r : Rule} {σ : GSubst FV PV} (pre : ∀ q ∈ r.premises, P.Safe view (q.inst E σ)) {p : Fact TheoryTerm}
    (comp : P.compatible r p = true) (checked : ∀ t ∈ P.terms p, view ((t.inst σ).cls E) = clear) :
    P.Safe view (p.inst E σ) := by
  constructor
  · intro x hx
    rw [select_inst] at hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact checked t (List.mem_append_left _ ht)
  · intro x hx tag body same path hpath
    rw [payload_inst] at hx
    obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hx
    unfold compatible at comp
    generalize he : P.payload p = opt at comp
    rw [ht] at he
    subst opt
    split at comp
    next => contradiction
    next value eq =>
      obtain rfl := Option.some.inj eq
      exact (laws.separate value tag body same).elim
    next s b eq =>
      obtain rfl := Option.some.inj eq
      have splitPair := pairClassParts laws.signature.fstEq laws.signature.sndEq same
      obtain rfl := laws.signature.literals s tag splitPair.1
      rw [← splitPair.2]
      obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp comp path hpath)
      change view (field path (Msg.cls E (b.inst σ))) = clear
      rw [field_sound laws.signature.fstEq laws.signature.sndEq σ path b u hu]
      apply checked
      apply List.mem_append_right
      simp only [exposed,ht]
      exact List.mem_filterMap.mpr ⟨path,hpath,hu⟩
    next val _ _ eq =>
      obtain rfl := Option.some.inj eq
      obtain ⟨q,hq,qeq⟩ := List.any_eq_true.mp comp
      have got := beq_iff_eq.mp qeq
      exact (pre q hq).packet _ (by rw [payload_inst,got]; rfl) tag body same path hpath

end Tamarin.Semantics.ConstructorOccurrence
