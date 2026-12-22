import TamarinShared.ProtocolProofs.ActionOrigin
import TamarinShared.ProtocolProofs.FactProjection
import TamarinShared.Sorted

namespace Tamarin.Semantics

/-- A declared term of a rule denotes a member of its message domain. -/
theorem Theory.built_term (T : Theory) (hn : TamarinDyLean.NatSyms T.sig)
    {θ : GSubst FV PV} (sorted : θ.RespectsSorts T.sig) (p : TheoryTerm)
    (declared : p.declared T.sig = true) : (p.inst θ).Built T.sig :=
  Term.inst_built hn sorted p declared

/-- Recover representatives in the message domain for the arguments of an event.
The source checks provide the arity, multiplicity, and well-formedness of its terms. -/
theorem Theory.action_arguments (T : Theory) (name : String) (arity : Nat)
    (hn : TamarinDyLean.NatSyms T.sig)
    (checked : (T.actionPatterns name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV T.sig.equations} {t : Rat} (occ : tr.actionOccursAt f t) (hname : f.name = name) :
    ∃ (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      f = ⟨name, false, (List.ofFn xs).map (Msg.cls T.sig.equations)⟩ := by
  obtain ⟨a, ha, θ, sorted, rfl⟩ := T.action_origin valid occ
  rw [hname] at ha
  have hc := List.all_eq_true.mp checked a ha
  simp only [Bool.and_eq_true_iff, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨hp, rfl⟩, hdecl⟩ := hc
  refine ⟨fun i => (a.args[i.val]).inst θ, ?_, ?_⟩
  · intro i
    exact Term.inst_built hn sorted _ (List.all_eq_true.mp hdecl _ (List.getElem_mem _))
  · change a.name = name at hname
    simp only [Fact.inst, hname, hp, Fact.mk.injEq, true_and]
    apply List.ext_getElem <;> simp

namespace CausalPredecessor

/-- Recover well-sorted source arguments after a projected route chooses one
of several possible source actions. -/
theorem Projection.arguments (p : Projection) (T : Theory) (arity : Nat)
    (hn : TamarinDyLean.NatSyms T.sig)
    (typed : (T.actionPatterns p.name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV T.sig.equations} {t : Rat} (event : tr.actionOccursAt f t)
    {k : List (MsgE FV PV T.sig.equations)} (key : p.key f = some k) :
    ∃ (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      f = ⟨p.name, false, (List.ofFn xs).map (Msg.cls _)⟩ := by
  have hname : f.name = p.name := by
    unfold Projection.key at key
    split at key
    · exact ‹_ ∧ _›.1
    · contradiction
  exact T.action_arguments p.name arity hn typed valid event hname

/-- A projected predecessor with representatives for existential message witnesses. -/
theorem priorArguments (T : Theory) (source target : Projection) (carriers : List Projection) (arity : Nat)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (Route.check ⟨[source], carriers, [target]⟩) = true)
    (typed : (T.actionPatterns source.name).all (fun a =>
      !a.persistent && a.args.length == arity && a.args.all (Term.declared T.sig)) = true)
    (hn : TamarinDyLean.NatSyms T.sig)
    {tr : Trace FV PV T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {f : GFact FV PV T.sig.equations} {t : Rat} (event : tr.actionOccursAt f t)
    {k : List (MsgE FV PV T.sig.equations)} (hk : target.key f = some k) :
    ∃ (q : Rat) (xs : Fin arity → Msg FV PV), (∀ i, (xs i).Built T.sig) ∧
      (let a : GFact FV PV T.sig.equations := ⟨source.name, false, (List.ofFn xs).map (Msg.cls _)⟩
       tr.actionOccursAt a q ∧ source.key a = some k) ∧ q < t := by
  obtain ⟨q, s, he, hm, hlt⟩ := Route.sound _ checked k valid event ⟨target, .head _, hk⟩
  obtain ⟨p, hp, hs⟩ := hm
  obtain rfl := List.mem_singleton.mp hp
  obtain ⟨xs, built, rfl⟩ := p.arguments T arity hn typed valid he hs
  exact ⟨q, xs, built, ⟨he, hs⟩, hlt⟩

end CausalPredecessor

end Tamarin.Semantics
