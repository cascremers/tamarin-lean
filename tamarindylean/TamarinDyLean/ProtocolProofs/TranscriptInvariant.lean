import TamarinDyLean.ProtocolProofs.TranscriptPattern

namespace TamarinDyLean.Transcript
open DY Tamarin Tamarin.Semantics GroundExecution TaggedColumns
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The state stores the transcript at a fixed offset. The observation
carries just the transcript. -/
private def column {α : Type _} (offset : Nat) (args : List α) : Option α :=
  args[if args.length = 1 then 0 else offset]?

private theorem column_map {α : Type _} {β : Type _} (g : α → β) (offset : Nat) (args : List α) :
    column offset (args.map g) = (column offset args).map g := by simp [column]

def checked (sig : Signature) (tags : List String) (state : String) (offset : Nat)
    (ep : Rule × Fact TheoryTerm) : Bool :=
  (column offset ep.2.args).any fun t =>
    Pattern.base sig tags t || ep.1.premises.any (fun f => f.name == state &&
      (column offset f.args).any (fun u => u == t || Pattern.replace sig u t))

theorem invariant {T : Theory} (L : Laws T.sig) (tags : List String) (state action : String) (offset : Nat)
    (ok : (T.namedOutputs [state,action]).all (checked T.sig tags state offset) = true)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {q : Q T.sig} {i : Rat} (seen : tr.actionOccursAt ⟨action,false,[q]⟩ i) : Record L tags q := by
  let I := fun args => ∀ x, column offset args = some x → Record L tags x
  apply Theory.named_invariant valid [state,action] I _ seen (by simp) q rfl
  intro ep he σ hσ prior x hx
  have check := List.all_eq_true.mp ok ep he
  change column _ (ep.2.args.map _) = some x at hx
  rw [column_map] at hx
  obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hx
  simp only [checked,ht,Option.any_some,Bool.or_eq_true] at check
  rcases check with initial | advance
  · exact Pattern.base_sound L initial σ hσ
  · obtain ⟨f,hf,matchF⟩ := List.any_eq_true.mp advance
    obtain ⟨name,matchCol⟩ := Bool.and_eq_true_iff.mp matchF
    cases cv : column offset f.args with
    | none => simp [cv] at matchCol
    | some u =>
      have old := prior f hf (by simp [eq_of_beq name]) ((u.inst σ).cls T.sig.equations) (by
        change column _ (f.args.map _) = _
        rw [column_map,cv]
        rfl)
      simp only [cv,Option.any_some,Bool.or_eq_true,beq_iff_eq] at matchCol
      rcases matchCol with rfl | step
      · exact old
      · exact Pattern.replace_sound L step σ hσ old

end TamarinDyLean.Transcript
