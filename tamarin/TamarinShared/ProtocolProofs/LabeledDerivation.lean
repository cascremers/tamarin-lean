import TamarinShared.ProtocolProofs.PacketFields

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure TupleTags
variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- A public label in one constructor argument separates sibling branches
of a key schedule. Both the label and its static exclusion are checked. -/
noncomputable def taggedGuard {E} (g : Guard E) (tag : Tag) : Guard E := by
  classical
  exact fun xs => g xs && decide (tag.holds xs)

def labelExcludes (tag : Tag) : Site → Bool
  | .application xs => !(tag.fits ⟨"",false,xs⟩)
  | .variable _ => false

private theorem clearLabel {s : Pattern} {g : Guard T.sig.equations} (sig : TagSignature FV PV T.sig.equations)
    (tag : Tag) {σ : GSubst FV PV} (xs : List TheoryTerm)
    (good : value s g σ (.application xs) = clear ∨ labelExcludes tag (.application xs) = true) :
    value s (taggedGuard g tag) σ (.application xs) = clear := by
  classical
  funext p
  change (g _ && decide (tag.holds _)) = false
  rcases good with h | h
  · have eq := congrFun h []
    change g _ = false at eq
    rw [eq,Bool.false_and]
  · have reject : ¬ tag.holds (xs.map (fun x => (x.inst σ).cls T.sig.equations)) := by
      intro holds
      have fits := tag.fits_of_holds sig.fstEq sig.sndEq sig.literals ⟨"",false,xs⟩ σ holds
      change (!tag.fits ⟨"",false,xs⟩) = true at h
      rw [fits] at h
      contradiction
    rw [decide_eq_false reject,Bool.and_false]

def labeledCheck (test : Rule → Site → Bool) (tag : Tag) (r : Rule) (s : Site) := test r s || labelExcludes tag s

noncomputable def Layer.labeled (L : Layer T ex) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (next : Pattern) (cols : Columns) (arg : Nat) (path : List Bool) (tag : Tag)
    (sig : TagSignature FV PV T.sig.equations)
    (laws : (model next (taggedGuard (guardedBy L.symbol L.guard L.laws arg path) tag)).Respects T.sig.equations)
    (checked : (obligations next cols (T.protocolAndDeductionRules ++ [freshRule])).all
      (fun ep => labeledCheck (checkedInputs L.check arg) tag ep.1 ep.2) = true) : Layer T ex := by
  let test := labeledCheck (checkedInputs L.check arg) tag
  have clearSite {j r σ} (fire : Execution.Fired T ex j r σ) (s : Site) (h : test r s = true) :
      value next (taggedGuard (guardedBy L.symbol L.guard L.laws arg path) tag) σ s = clear := by
    cases s with
    | «variable» => contradiction
    | application xs =>
      apply clearLabel sig tag xs
      rcases Bool.or_eq_true_iff.mp h with a | b
      · exact Or.inl (L.clearSite fire next arg path _ a)
      · exact Or.inr b
  have prot : Protected ex next _ laws cols := protect valid (fun ep he {_ _} f => clearSite f ep.2 (List.all_eq_true.mp checked ep he))
  exact ⟨_,_,laws,cols,prot,nestedCheck next cols test,fun f t h => nestedSound prot (fun f' => clearSite f') f t h⟩

end Tamarin.Semantics.ConstructorOccurrence
