/- More restrictions keep an all-traces lemma (design decision D414 of `tamarindylean`).

A theory read with an `#ifdef` flag that adds only restrictions has the rules and the signature
of the theory read without it, and at least its restrictions. Its admissible traces are among
those of the theory without the flag, so an all-traces lemma that holds there holds here too.
`Holds.of_restrictions_sublist` says so; `restrictions_sublist` proves its condition on the
restrictions of two concrete theories, whose lists hold different constants with the same
definitions. -/
import Tamarin.Semantics.Restrictions

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

/-- An all-traces lemma that holds of `T` holds of every theory `T'` with the signature and the
rules of `T` whose restrictions include those of `T`, in their order: `T'` admits only traces
that `T` admits (`Theory.Admits`). The lemma list does not matter (`Holds` does not read it).
The proof of `T`'s lemma comes first, so that it fixes `T` before the conditions are checked:
`h.of_restrictions_sublist rfl rfl (by restrictions_sublist) rfl`. -/
theorem Holds.of_restrictions_sublist {T T' : Theory} {L : Lemma}
    (h : Holds FreshValue PublicConstant T L)
    (hsig : T'.sig = T.sig) (hrules : T'.rules = T.rules)
    (hres : T.restrictions.Sublist T'.restrictions) (hL : L.traceQuantifier = .allTraces) :
    Holds FreshValue PublicConstant T' L := by
  obtain ⟨sig, rules, rs, ls⟩ := T
  obtain ⟨sig', rules', rs', ls'⟩ := T'
  simp only at hsig hrules hres
  subst hsig hrules
  simp only [Holds, hL, Theory.IsAdmissibleTrace, Theory.Admits, Theory.protocolAndDeductionRules] at h ⊢
  exact fun tr ⟨htr, hadm⟩ => h tr ⟨htr, fun ρ hρ => hadm ρ (hres.subset hρ)⟩

end Tamarin.Semantics

/-- Proves `l₁.Sublist l₂` for two lists that unfold to list literals, matching an element of `l₁`
with the first element of `l₂` that is equal to it by unfolding (`List.Sublist.cons_cons`) and
skipping the others (`List.Sublist.cons`). -/
macro "restrictions_sublist" : tactic => `(tactic| (
  repeat (first
    | exact List.Sublist.slnil
    | exact List.nil_sublist _
    | apply List.Sublist.cons_cons
    | apply List.Sublist.cons)))
