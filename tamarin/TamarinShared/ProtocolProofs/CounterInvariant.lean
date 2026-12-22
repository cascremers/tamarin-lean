import TamarinShared.ProtocolProofs.NamedInvariant
import TamarinShared.ProtocolProofs.QuotientAC

namespace Tamarin.Semantics.SequenceCounter

/-- A counter stores its current value, its base and the accumulated offset. -/
structure Row (α : Type) where
  total : α
  base : α
  offset : α
  deriving DecidableEq

def row {α : Type} : List α → Option (Row α)
  | [_,_,t,b,n] => some ⟨t,b,n⟩
  | _ => none

private abbrev plus (x y : TheoryTerm) : TheoryTerm := .app "union" [x,y]

private def sumOf (t a b : TheoryTerm) : Bool := t == plus a b || t == plus b a

private def extendsBy (old new : Row TheoryTerm) (d : TheoryTerm) : Bool :=
  new.base == old.base && sumOf new.total old.total d && sumOf new.offset old.offset d

private def step (old new : Row TheoryTerm) : Bool :=
  old == new || match new.total with
    | .app "union" [a,b] => extendsBy old new a || extendsBy old new b
    | _ => false

def checked (names : List String) (ep : Rule × Fact TheoryTerm) : Bool :=
  (row ep.2.args).any fun new => sumOf new.total new.base new.offset ||
    ep.1.premises.any (fun p => names.contains p.name && (row p.args).any (step · new))

variable {F P : Type} [PubConst P] {E : List Equation}
private abbrev value (σ : GSubst F P) (t : TheoryTerm) := Msg.cls E (t.inst σ)
private def liftRow (σ : GSubst F P) (r : Row TheoryTerm) : Row (MsgE F P E) :=
  ⟨value σ r.total,value σ r.base,value σ r.offset⟩

private noncomputable abbrev add := MsgE.binary (F := F) (P := P) (E := E) "union"
private def balanced (r : Row (MsgE F P E)) := r.total = add r.base r.offset

private theorem row_map {α β : Type} (g : α → β) (args : List α) :
    row (args.map g) = (row args).map (fun r => ⟨g r.total,g r.base,g r.offset⟩) := by
  rcases args with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,fs⟩⟩⟩⟩⟩⟩ <;> rfl

private theorem sum_sound [Std.Commutative (add (F := F) (P := P) (E := E))]
    (σ : GSubst F P) {t a b : TheoryTerm} (h : sumOf t a b = true) :
    value (E := E) σ t = add (value σ a) (value σ b) := by
  simp only [sumOf,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact Msg.cls_binary _ _ _
  · exact (Msg.cls_binary _ _ _).trans (Std.Commutative.comm _ _)

private theorem extends_sound [Std.Associative (add (F := F) (P := P) (E := E))]
    [Std.Commutative (add (F := F) (P := P) (E := E))] (σ : GSubst F P)
    {old new : Row TheoryTerm} {d : TheoryTerm} (h : extendsBy old new d = true)
    (previous : balanced (liftRow (E := E) σ old)) : balanced (liftRow (E := E) σ new) := by
  simp only [extendsBy,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨base,total⟩,offset⟩ := h
  change value σ old.total = add (value σ old.base) (value σ old.offset) at previous
  change value σ new.total = add (value σ new.base) (value σ new.offset)
  rw [sum_sound σ total,sum_sound σ offset,base,previous]
  exact Std.Associative.assoc _ _ _

private theorem step_sound [Std.Associative (add (F := F) (P := P) (E := E))]
    [Std.Commutative (add (F := F) (P := P) (E := E))] (σ : GSubst F P)
    {old new : Row TheoryTerm} (h : step old new = true) (previous : balanced (liftRow (E := E) σ old)) :
    balanced (liftRow (E := E) σ new) := by
  rcases Bool.or_eq_true_iff.mp h with same | changed
  · exact eq_of_beq same ▸ previous
  · split at changed
    next =>
      rcases Bool.or_eq_true_iff.mp changed with l | r
      · exact extends_sound σ l previous
      · exact extends_sound σ r previous
    next => contradiction

theorem invariant {T : Theory} (names : List String)
    (ha : (acEqs "union")[0]'(by decide) ∈ T.sig.equations)
    (hc : (acEqs "union")[1]'(by decide) ∈ T.sig.equations)
    (checks : (T.namedOutputs names).all (checked names) = true)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t : Rat} {name : String} (hn : name ∈ names) {a b total base offset : MsgE F P T.sig.equations}
    (seen : tr.actionOccursAt ⟨name,false,[a,b,total,base,offset]⟩ t) : total = add base offset := by
  letI : Std.Associative (add (F := F) (P := P) (E := T.sig.equations)) := MsgE.associative_binary "union" ha
  letI : Std.Commutative (add (F := F) (P := P) (E := T.sig.equations)) := MsgE.commutative_binary "union" hc
  let I (args : List (MsgE F P T.sig.equations)) := ∀ r, row args = some r → balanced r
  apply Theory.named_invariant valid names I _ seen hn ⟨total,base,offset⟩ rfl
  intro ep he σ _ pre r hr
  have check := List.all_eq_true.mp checks ep he
  change row (ep.2.args.map (value σ)) = some r at hr
  rw [row_map] at hr
  obtain ⟨new,hnew,rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [checked,hnew,Option.any_some,Bool.or_eq_true] at check
  rcases check with initial | changeRow
  · exact sum_sound σ initial
  · obtain ⟨p,hp,h⟩ := List.any_eq_true.mp changeRow
    obtain ⟨named,old⟩ := Bool.and_eq_true_iff.mp h
    cases hov : row p.args with
    | none => simp [hov] at old
    | some prev =>
      have hold := pre p hp (List.contains_iff_mem.mp named) (liftRow σ prev)
      apply step_sound σ (by simpa [hov] using old) (hold ?_)
      change row (p.args.map (value σ)) = _
      rw [row_map,hov]
      rfl

end Tamarin.Semantics.SequenceCounter
