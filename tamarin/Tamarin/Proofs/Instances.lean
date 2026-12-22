/- Rules that are instances keep an all-traces lemma (design decision D414 of `tamarindylean`).

Two corpus files can state the same protocol, one with a rule that is an instance of the other's:
`sp14/Chen_Kudla` reveals a stored session key `kdf(sek)` where `ake/bilinear/Chen_Kudla` reveals
any stored `sessKey`. Each ground instance of the first rule is one of the second, so a theory with
such rules has only steps, executions and traces of the other, and an all-traces lemma that holds
there holds here too. `Holds.of_rule_instances` says so, for rules paired in their order. -/
import Tamarin.Semantics.Restrictions

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant]

/-- An element of the first of two lists of the same length is paired with one of the second. -/
theorem exists_mem_zip_of_mem {α β : Type} : ∀ {l1 : List α} {l2 : List β} {a : α},
    l1.length = l2.length → a ∈ l1 → ∃ b, (a, b) ∈ l1.zip l2
  | [], _, _, _, hm => by simp at hm
  | _ :: _, [], _, h, _ => by simp at h
  | a' :: l1, b' :: l2, a, h, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨b', by simp⟩
    · obtain ⟨b, hb⟩ := exists_mem_zip_of_mem (by simpa using h) hm
      exact ⟨b, by simp [hb]⟩

/-- An all-traces lemma that holds of `T` holds of every theory `T'` with the signature of `T`,
whose rules are those of `T` or instances of them, in their order, and whose restrictions include
those of `T`, in their order: each ground instance of a rule of `T'` is one of the paired rule of
`T`, so `T'` has only steps, executions and traces of `T`, and it admits only traces that `T`
admits. The proof of `T`'s lemma comes first, so that it fixes `T` before the conditions are
checked, as for `Holds.of_restrictions_sublist`. -/
theorem Holds.of_rule_instances {T T' : Theory} {L : Lemma}
    (h : Holds FreshValue PublicConstant T L) (hsig : T'.sig = T.sig)
    (hlen : T'.rules.length = T.rules.length)
    (hrules : ∀ p ∈ T'.rules.zip T.rules, p.1 = p.2 ∨
      ∀ θ' : GSubst FreshValue PublicConstant, θ'.RespectsSorts T.sig →
        ∃ θ : GSubst FreshValue PublicConstant, θ.RespectsSorts T.sig ∧
          p.1.inst T.sig.equations θ' = p.2.inst T.sig.equations θ)
    (hres : T.restrictions.Sublist T'.restrictions) (hL : L.traceQuantifier = .allTraces) :
    Holds FreshValue PublicConstant T' L := by
  obtain ⟨sig, rules, rs, ls⟩ := T
  obtain ⟨sig', rules', rs', ls'⟩ := T'
  simp only at hsig hlen hrules hres
  subst hsig
  simp only [Holds, hL, Theory.IsAdmissibleTrace, Theory.Admits, Theory.protocolAndDeductionRules] at h ⊢
  -- a ground instance of a rule of `T'` is one of `T`
  have hinst : ∀ g : GroundRuleInstance FreshValue PublicConstant sig'.equations,
      IsGroundInstance sig' (rules' ++ messageDeductionRules sig' ++ [freshRule]) g →
      IsGroundInstance sig' (rules ++ messageDeductionRules sig' ++ [freshRule]) g := by
    rintro g ⟨ru', hru', θ', hθ', rfl⟩
    simp only [List.mem_append] at hru'
    rcases hru' with (hru' | hru') | hru'
    · obtain ⟨ru, hp⟩ := exists_mem_zip_of_mem hlen hru'
      have hru := (List.of_mem_zip hp).2
      rcases hrules _ hp with he | hi
      · exact ⟨ru, by simp [hru], θ', hθ', by rw [show ru' = ru from he]⟩
      · obtain ⟨θ, hθ, he⟩ := hi θ' hθ'
        exact ⟨ru, by simp [hru], θ, hθ, he⟩
    · exact ⟨ru', by simp [hru'], θ', hθ', rfl⟩
    · exact ⟨ru', by simp [hru'], θ', hθ', rfl⟩
  -- so a step of `T'` is one of `T`, and an execution of `T'` is one of `T`
  have hsteps : ∀ (seq : StepSequence FreshValue PublicConstant sig'.equations)
      (S : State FreshValue PublicConstant sig'.equations),
      followsSteps sig' (rules' ++ messageDeductionRules sig') S seq →
      followsSteps sig' (rules ++ messageDeductionRules sig') S seq := by
    intro seq
    induction seq with
    | nil => intro _ _; trivial
    | cons p rest ih =>
      obtain ⟨g, S'⟩ := p
      intro S ⟨hs, hr⟩
      exact ⟨⟨hinst _ hs.1, hs.2⟩, ih _ hr⟩
  rintro tr ⟨⟨ex, ⟨h1, h2, h3⟩, rfl⟩, hadm⟩
  exact h _ ⟨⟨ex, ⟨h1, hsteps _ _ h2, h3⟩, rfl⟩, fun ρ hρ => hadm ρ (hres.subset hρ)⟩

end Tamarin.Semantics
