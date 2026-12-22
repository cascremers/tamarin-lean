import Tamarin.Proofs.Rules

/-! # The adversary's deduction steps

A lemma about the adversary's knowledge (`K(x) @ #i`) needs an invariant of the messages `m`
with `!K(m)` in the state. This file reduces its step case for the adversary's rules to
conditions on the property alone: `isGroundInstance_messageDeduction_cases` says that an instance of an
adversary's rule learns a message that was sent, supplies a message that it knows, takes a fresh
value, or deduces a message from messages that it knows; and a property of messages that is
closed under the signature's deduction rules (`DeductionClosed`) is preserved by the last kind.
-/

namespace Tamarin.Semantics

variable {FreshValue PublicConstant : Type} [PubConst PublicConstant] {sig : Signature}

/-- The property `P` of messages modulo E is closed under the adversary's deductions for the
signature: it holds of the public constants and (with the built-in) the numbers, and the
application of a public symbol that is not a destructor, the rule of a public destructor's
equation (at instances that respect sorts) and the element rule of a sum lead from messages with
`P` to a message with `P`. The conditions are those of the adversary's rules
(`messageDeductionRules`) and no stronger: a private destructor gives the adversary nothing. -/
structure DeductionClosed (sig : Signature) (P : MsgE FreshValue PublicConstant sig.equations → Prop) : Prop where
  /-- `[ ]-->[ !K($x) ]`. -/
  pub : ∀ p : PublicConstant, P (Msg.cls _ (.pub p))
  /-- `[ ]-->[ !K(%x) ]`, with the built-in `natural-numbers`. -/
  nat : sig.nat = true → ∀ t : Msg FreshValue PublicConstant, t.IsNat → P (Msg.cls _ t)
  /-- `[ !K(x1), …, !K(xn) ]-->[ !K(f(x1, …, xn)) ]`. -/
  app : ∀ f ∈ sig.funs, f.priv = false → sig.destructors.contains f.name = false →
    ∀ args : List (Msg FreshValue PublicConstant), args.length = f.arity →
      (∀ a ∈ args, P (Msg.cls _ a)) → P (Msg.cls _ (.app f.name args))
  /-- `[ !K(p₁), …, !K(pₙ) ]-->[ !K(r) ]` for the equation `f(p₁, …, pₙ) = r` of a destructor. -/
  dest : ∀ e ∈ sig.stated, ∀ (f : FunctionSymbolName) (ps : List EquationTerm), e.lhs = .app f ps →
    sig.destructors.contains f = true → sig.isPublic f ps.length = true →
    ∀ θ : GSubst FreshValue PublicConstant, θ.RespectsSorts sig →
      (∀ p ∈ ps, P (Msg.cls _ ((EquationTerm.term p).inst θ))) → P (Msg.cls _ ((EquationTerm.term e.rhs).inst θ))
  /-- `[ !K(f(x, y)) ]-->[ !K(x) ]` for the union and for an AC symbol with an element
  destructor. -/
  elem : ∀ f : FunctionSymbolName,
    (sig.multiset = true ∧ f = ("union" : FunctionSymbolName)) ∨ (∃ s ∈ sig.ac, s.elem.isSome = true ∧ s.name = f) →
    ∀ x y : Msg FreshValue PublicConstant, P (Msg.cls _ (.app f [x, y])) → P (Msg.cls _ x)

/-- The ground fact `!K(m)`, the adversary's knowledge of `m`. -/
abbrev kFact {E : List Equation} (m : MsgE FreshValue PublicConstant E) : GFact FreshValue PublicConstant E :=
  ⟨"K", true, [m]⟩

/-- **The adversary's steps.** An instance of one of the adversary's rules

* learns a message that was sent, `[ Out(m) ]-->[ !K(m) ]`,
* supplies a message that it knows, `[ !K(m) ]--[ K(m) ]->[ In(m) ]`,
* takes a fresh value, `[ Fr(n) ]-->[ !K(n) ]`, or
* deduces a message from messages that it knows, `[ !K(m₁), …, !K(mₖ) ]-->[ !K(m) ]`, and then
  `m` has every property that is closed under deduction and that `m₁, …, mₖ` have. -/
theorem isGroundInstance_messageDeduction_cases {g : GroundRuleInstance FreshValue PublicConstant sig.equations}
    (hg : IsGroundInstance sig (messageDeductionRules sig) g) :
    (∃ m, g = ⟨[⟨"Out", false, [m]⟩], [], [kFact m]⟩) ∨
    (∃ m, g = ⟨[kFact m], [⟨"K", false, [m]⟩], [⟨"In", false, [m]⟩]⟩) ∨
    (∃ k : FreshValue, g = ⟨[frFact (Msg.cls _ (.fresh k))], [], [kFact (Msg.cls _ (.fresh k))]⟩) ∨
    (∃ (ms : List (MsgE FreshValue PublicConstant sig.equations)) (m : MsgE FreshValue PublicConstant sig.equations),
      g = ⟨ms.map kFact, [], [kFact m]⟩ ∧
      ∀ P : MsgE FreshValue PublicConstant sig.equations → Prop, DeductionClosed sig P →
        (∀ m' ∈ ms, P m') → P m) := by
  obtain ⟨ru, hru, θ, hθ, rfl⟩ := hg
  simp only [messageDeductionRules, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
    List.not_mem_nil, or_false, destKRules, List.mem_filterMap] at hru
  rcases hru with ((((((rfl | rfl | rfl | rfl) | ⟨f, ⟨hf, hc⟩, rfl⟩) | ⟨e, he, hd⟩) | hu) | ⟨s, ⟨hs, hel⟩, rfl⟩) | hn)
  · exact .inl ⟨_, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · obtain ⟨k, hk⟩ := hθ ⟨"x", .fresh⟩
    refine .inr (.inr (.inl ⟨k, ?_⟩))
    simp [freshKRule, Rule.inst, Fact.inst, Term.inst_var, hk]
  · obtain ⟨p, hp⟩ := hθ ⟨"x", .pub⟩
    refine .inr (.inr (.inr ⟨[], _, rfl, fun P hP _ => ?_⟩))
    simp only [Term.inst_var, hp]
    exact hP.pub p
  · simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    refine .inr (.inr (.inr ⟨(List.range f.arity).map (fun i => Msg.cls sig.equations (θ (deductionArgVar i))),
      Msg.cls _ (.app f.name ((List.range f.arity).map fun i => θ (deductionArgVar i))), ?_, fun P hP h => ?_⟩))
    · simp [appKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_app, Function.comp_def]
    · refine hP.app f hf hc.1 hc.2 _ (by simp) ?_
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact h _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · cases hl : e.lhs with
    | fresh n => exact n.elim
    | pub p => exact p.elim
    | var x => simp [hl] at hd
    | app f ps =>
      simp only [hl] at hd
      split at hd
      · rename_i hcond
        obtain rfl := Option.some.inj hd
        simp only [Bool.and_eq_true] at hcond
        refine .inr (.inr (.inr ⟨ps.map (fun p => Msg.cls sig.equations ((EquationTerm.term p).inst θ)),
          Msg.cls _ ((EquationTerm.term e.rhs).inst θ), ?_, fun P hP h => ?_⟩))
        · simp [destKRule, Rule.inst, Fact.inst, Function.comp_def]
        · exact hP.dest e he f ps hl hcond.1 hcond.2 θ hθ (fun p hp => h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      · cases hd
  · split at hu
    · rename_i hm
      obtain rfl := List.mem_singleton.mp hu
      refine .inr (.inr (.inr ⟨[_], _, rfl, fun P hP h => ?_⟩))
      have := h _ (List.mem_singleton.mpr rfl)
      simp only [deductionVarX, deductionVarY, Term.inst_app, Term.inst_var, List.map] at this ⊢
      exact hP.elem _ (.inl ⟨hm, rfl⟩) _ _ this
    · cases hu
  · refine .inr (.inr (.inr ⟨[_], _, rfl, fun P hP h => ?_⟩))
    have := h _ (List.mem_singleton.mpr rfl)
    simp only [deductionVarX, deductionVarY, Term.inst_app, Term.inst_var, List.map] at this ⊢
    exact hP.elem s.name (.inr ⟨s, hs, hel, rfl⟩) _ _ this
  · split at hn
    · rename_i hnat
      obtain rfl := List.mem_singleton.mp hn
      refine .inr (.inr (.inr ⟨[], _, rfl, fun P hP _ => ?_⟩))
      simp only [Term.inst_var]
      exact hP.nat hnat _ (hθ ⟨"x", .nat⟩)
    · cases hn

/-! ## Invariants of the adversary's knowledge -/

/-- The message is known to the adversary or on the network: the state has `!K(m)`, `Out(m)`
or `In(m)`. -/
def Known {E : List Equation} (S : State FreshValue PublicConstant E) (m : MsgE FreshValue PublicConstant E) : Prop :=
  S.toSet (kFact m) ∨ S.toSet ⟨"Out", false, [m]⟩ ∨ S.toSet ⟨"In", false, [m]⟩

/-- The theory's rules leave the adversary's knowledge to the adversary's rules: no rule of
the theory has a conclusion named `K` or `In`, or an action named `K`. The semantics assumes
this of a theory and does not enforce it (`FactsAndRules.lean`). For the rules of a concrete
theory, `by decide` proves it. -/
def LeavesKnowledge (R : List Rule) : Prop :=
  ∀ ru ∈ R, (∀ c ∈ ru.conclusions, c.name ≠ "K" ∧ c.name ≠ "In") ∧ ∀ a ∈ ru.actions, a.name ≠ "K"

instance (R : List Rule) : Decidable (LeavesKnowledge R) := by
  unfold LeavesKnowledge; infer_instance

/-- **The action `K(m)`.** A step with the action `K(m)` is the adversary supplying `m`, so
the state before the step has `!K(m)`: the adversary knows `m`. -/
theorem Theory.known_of_action {T : Theory} (hT : LeavesKnowledge T.rules)
    {S S' : State FreshValue PublicConstant T.sig.equations}
    {g : GroundRuleInstance FreshValue PublicConstant T.sig.equations}
    (hs : Steps T.sig T.protocolAndDeductionRules S g S') {m : MsgE FreshValue PublicConstant T.sig.equations}
    (ha : ⟨"K", false, [m]⟩ ∈ g.actions) : S.toSet (kFact m) := by
  rcases Theory.steps_cases hs with hg | hg | ⟨k, rfl⟩
  · obtain ⟨ru, hru, θ, -, rfl⟩ := hg
    obtain ⟨a, ha', h⟩ := List.mem_map.mp ha
    exact ((hT ru hru).2 a ha' (congrArg Fact.name h)).elim
  · obtain ⟨m', hm, hp, -⟩ := (isGroundInstance_messageDeduction hg).2.2 _ ha
    simp only [Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hm
    exact hs.premise_mem (by rw [hp, hm]; exact List.mem_singleton.mpr rfl)
  · simp [freshInst] at ha

/-- **Induction for the adversary's knowledge together with the theory's facts.** A rule that
sends what it reads from the state (`[ St(x) ]-->[ Out(x) ]`, a key from `!Ltk(k)`) needs to know
what the state holds, so the invariant has two parts: a property `P` of the messages that the
adversary knows or that are on the network (`Known`), and a property `Q` of the facts of the
theory's rules. Both may depend on the steps so far, and further steps do not destroy them. They
hold in every reachable state if

* `P` is closed under the adversary's deductions (`DeductionClosed`),
* `P` holds of a fresh value when the adversary takes it, and
* a step of a rule of the theory, from a state with both parts, gives `P` for each message that
  it sends and `Q` for each of its conclusions.

`Q` is not asked of the facts `!K`, `In` and `Fr`, which the theory's rules do not produce. -/
theorem Reachable.knowledge_fact_invariant {T : Theory}
    {P : StepSequence FreshValue PublicConstant T.sig.equations → MsgE FreshValue PublicConstant T.sig.equations → Prop}
    {Q : StepSequence FreshValue PublicConstant T.sig.equations → GFact FreshValue PublicConstant T.sig.equations → Prop}
    (hT : LeavesKnowledge T.rules)
    (mono : ∀ seq x m, P seq m → P (seq ++ [x]) m)
    (monoQ : ∀ seq x f, Q seq f → Q (seq ++ [x]) f)
    (closed : ∀ seq, DeductionClosed T.sig (P seq))
    (fresh : ∀ {seq S S'} (k : FreshValue), Reachable T.sig T.protocolAndDeductionRules seq S →
      Steps T.sig T.protocolAndDeductionRules S
        ⟨[frFact (Msg.cls _ (.fresh k))], [], [kFact (Msg.cls _ (.fresh k))]⟩ S' →
      P (seq ++ [(⟨[frFact (Msg.cls _ (.fresh k))], [], [kFact (Msg.cls _ (.fresh k))]⟩, S')]) (Msg.cls _ (.fresh k)))
    (protocol : ∀ {seq S g S'}, Reachable T.sig T.protocolAndDeductionRules seq S →
      (∀ m, Known S m → P seq m) →
      (∀ f, S.toSet f → f.name ≠ "K" → f.name ≠ "In" → f.name ≠ "Fr" → Q seq f) →
      Steps T.sig T.protocolAndDeductionRules S g S' → IsGroundInstance T.sig T.rules g →
      (∀ m, ⟨"Out", false, [m]⟩ ∈ g.conclusions → P (seq ++ [(g, S')]) m) ∧
        ∀ f ∈ g.conclusions, Q (seq ++ [(g, S')]) f)
    {seq : StepSequence FreshValue PublicConstant T.sig.equations} {S : State FreshValue PublicConstant T.sig.equations}
    (h : Reachable T.sig T.protocolAndDeductionRules seq S) :
    (∀ m, Known S m → P seq m) ∧
      ∀ f, S.toSet f → f.name ≠ "K" → f.name ≠ "In" → f.name ≠ "Fr" → Q seq f := by
  have key := Reachable.fact_invariant (sig := T.sig) (R := T.protocolAndDeductionRules)
    (Q := fun seq f => (∀ m, (f = kFact m ∨ f = ⟨"Out", false, [m]⟩ ∨ f = ⟨"In", false, [m]⟩) → P seq m) ∧
      (f.name ≠ "K" → f.name ≠ "In" → f.name ≠ "Fr" → Q seq f))
    (fun seq x f hQ => ⟨fun m hm => mono seq x m (hQ.1 m hm), fun h1 h2 h3 => monoQ seq x f (hQ.2 h1 h2 h3)⟩) ?_ h
  · refine ⟨?_, fun f hf => (key f hf).2⟩
    rintro m (hm | hm | hm)
    · exact (key _ hm).1 m (.inl rfl)
    · exact (key _ hm).1 m (.inr (.inl rfl))
    · exact (key _ hm).1 m (.inr (.inr rfl))
  · intro seq S g S' hr ih hs _ f hf
    have ih' : ∀ m, Known S m → P seq m := by
      rintro m (hm | hm | hm)
      · exact (ih _ hm).1 m (.inl rfl)
      · exact (ih _ hm).1 m (.inr (.inl rfl))
      · exact (ih _ hm).1 m (.inr (.inr rfl))
    rcases Theory.steps_cases hs with hg | hg | ⟨k, rfl⟩
    · have hp := protocol hr ih' (fun f hf => (ih f hf).2) hs hg
      refine ⟨fun m hm => ?_, fun _ _ _ => hp.2 f hf⟩
      obtain ⟨ru, hru, c, hc, hn, -⟩ := isGroundInstance_conclusion_name hg hf
      rcases hm with rfl | rfl | rfl
      · exact (((hT ru hru).1 c hc).1 hn.symm).elim
      · exact hp.1 m hf
      · exact (((hT ru hru).1 c hc).2 hn.symm).elim
    · refine ⟨fun m hm => ?_, fun h1 h2 _ => ?_⟩
      · rcases isGroundInstance_messageDeduction_cases hg with ⟨m', rfl⟩ | ⟨m', rfl⟩ | ⟨k, rfl⟩ | ⟨ms, m', rfl, hP⟩
        · have hm' : m = m' := by
            rcases hm with rfl | rfl | rfl <;> simp_all [kFact]
          subst hm'
          exact mono _ _ _ (ih' m (.inr (.inl (hs.premise_mem (List.mem_singleton.mpr rfl)))))
        · have hm' : m = m' := by
            rcases hm with rfl | rfl | rfl <;> simp_all [kFact]
          subst hm'
          exact mono _ _ _ (ih' m (.inl (hs.premise_mem (List.mem_singleton.mpr rfl))))
        · have hm' : m = Msg.cls _ (.fresh k) := by
            rcases hm with rfl | rfl | rfl <;> simp_all [kFact]
          subst hm'
          exact fresh k hr hs
        · have hm' : m = m' := by
            rcases hm with rfl | rfl | rfl <;> simp_all [kFact]
          subst hm'
          refine mono _ _ _ (hP _ (closed seq) fun m₁ hm₁ => ih' m₁ (.inl (hs.premise_mem ?_)))
          exact List.mem_map.mpr ⟨m₁, hm₁, rfl⟩
      · rcases isGroundInstance_messageDeduction_cases hg with ⟨m', rfl⟩ | ⟨m', rfl⟩ | ⟨k, rfl⟩ | ⟨ms, m', rfl, -⟩ <;>
          (obtain rfl := List.mem_singleton.mp hf) <;> first | exact absurd rfl h1 | exact absurd rfl h2
    · refine ⟨fun m hm => ?_, fun _ _ h3 => ?_⟩
      · rcases hm with rfl | rfl | rfl <;> simp [freshInst, kFact] at hf
      · obtain rfl := List.mem_singleton.mp hf
        exact absurd rfl h3

/-- **Induction for the adversary's knowledge**, for a theory whose rules send only what the
messages known before justify (`knowledge_fact_invariant` without a property of the facts). A
property `P` of messages, which may depend on the steps so far and which further steps do not
destroy, holds of every message that the adversary knows or that is on the network (`Known`), if

* `P` is closed under the adversary's deductions (`DeductionClosed`),
* `P` holds of a fresh value when the adversary takes it, and
* `P` holds of each message that a rule of the theory sends, given `P` for the messages known
  before the step (among them the messages that the rule receives). -/
theorem Reachable.knowledge_invariant {T : Theory}
    {P : StepSequence FreshValue PublicConstant T.sig.equations → MsgE FreshValue PublicConstant T.sig.equations → Prop}
    (hT : LeavesKnowledge T.rules)
    (mono : ∀ seq x m, P seq m → P (seq ++ [x]) m)
    (closed : ∀ seq, DeductionClosed T.sig (P seq))
    (fresh : ∀ {seq S S'} (k : FreshValue), Reachable T.sig T.protocolAndDeductionRules seq S →
      Steps T.sig T.protocolAndDeductionRules S
        ⟨[frFact (Msg.cls _ (.fresh k))], [], [kFact (Msg.cls _ (.fresh k))]⟩ S' →
      P (seq ++ [(⟨[frFact (Msg.cls _ (.fresh k))], [], [kFact (Msg.cls _ (.fresh k))]⟩, S')]) (Msg.cls _ (.fresh k)))
    (protocol : ∀ {seq S g S'}, Reachable T.sig T.protocolAndDeductionRules seq S →
      (∀ m, Known S m → P seq m) → Steps T.sig T.protocolAndDeductionRules S g S' → IsGroundInstance T.sig T.rules g →
      ∀ m, ⟨"Out", false, [m]⟩ ∈ g.conclusions → P (seq ++ [(g, S')]) m)
    {seq : StepSequence FreshValue PublicConstant T.sig.equations} {S : State FreshValue PublicConstant T.sig.equations}
    (h : Reachable T.sig T.protocolAndDeductionRules seq S) : ∀ m, Known S m → P seq m :=
  (Reachable.knowledge_fact_invariant (Q := fun _ _ => True) hT mono (fun _ _ _ h => h) closed
    (fun k hr hs => fresh k hr hs)
    (fun hr ih _ hs hg => ⟨protocol hr ih hs hg, fun _ _ => trivial⟩) h).1

end Tamarin.Semantics
