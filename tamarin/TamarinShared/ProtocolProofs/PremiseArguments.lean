import TamarinShared.ProtocolProofs.RuleOccurrence
import TamarinShared.ProtocolProofs.TermProjection

namespace Tamarin.Semantics.CausalPredecessor

theorem premiseArguments (T : Theory) (source carrier : TermProjection)
    (carriers : List TermProjection) (arity : Nat)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (ProjectedRoute.check TermProjection.raw ⟨[source], carriers, []⟩) = true)
    (typed : (T.actionPatterns source.name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    (hn : TamarinDyLean.NatSyms T.sig)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {r : Rule} {θ : GSubst FV PV} {t : Rat} (firing : RuleOccurrence T tr t r θ)
    (p : Fact TheoryTerm) (hp : p ∈ r.premises) (inc : carrier ∈ carriers)
    {k : List (MsgE FV PV T.sig.equations)} (hk : TermProjection.ground _ carrier (p.inst _ θ) = some k) :
    ∃ (q : Rat) (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations := ⟨source.name, false, (List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a q ∧ TermProjection.ground _ source a = some k) ∧ q < t := by
  have progress := ProjectedRoute.propagates TermProjection.raw (TermProjection.ground _)
    (TermProjection.natural _) ⟨[source], carriers, []⟩ (sig := T.sig) checked k
  obtain ⟨q, s, he, ⟨v, hv, hs⟩, hlt⟩ := firing.before _ _ progress
    ⟨_, List.mem_map_of_mem hp, carrier, inc, hk⟩
  obtain rfl := List.mem_singleton.mp hv
  have nameEq : s.name = v.name := by
    unfold TermProjection.ground TermProjection.key at hs
    split at hs
    · exact ‹_ ∧ _›.1
    · contradiction
  obtain ⟨xs, built, rfl⟩ := T.action_arguments v.name arity hn typed valid he nameEq
  exact ⟨q, xs, built, ⟨he, hs⟩, hlt⟩

end Tamarin.Semantics.CausalPredecessor
