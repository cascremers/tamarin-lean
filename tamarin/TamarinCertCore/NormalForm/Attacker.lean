/-
  What the book's attacker knows in an execution.

  In the book's semantics the attacker's knowledge is the persistent facts `!K(c)` of the
  states. They come from the message deduction rules only (protocol rules of the fragment
  have no conclusion `K`). For every signature these are `Out` (a message sent), `In`,
  `FreshK` (a fresh name it generated) and rules of the knowledge alone (`PureK`: `PubK`,
  `App_f`, `Dest_f`, `Elem_f`, `NatK`; `mdr_cases`). So every `!K(c)` of the state after `j`
  steps is, for each representative of `c`, in `Knows` of the messages sent and the fresh
  names generated in the first `j` steps (`k_knows`): the closure under the book's rules,
  modulo the equations. A realisation (`Cert/NormalForm/Realisation.lean`) turns it into
  normal message deduction.
-/
import TamarinCertCore.NormalForm.Canon

namespace Tamarin.Cert.NormalForm

open Tamarin.Semantics Tamarin.Cert

set_option linter.unusedSimpArgs false

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
variable {R0 : List Semantics.Rule}

/-! ## States of an execution -/

variable {E : List Equation} {sig : Signature}

/-- The state after `j` steps. -/
def stateAt (ex : Semantics.Execution FN PN E) : Nat → Semantics.State FN PN E
  | 0 => ex.init
  | j + 1 => match ex.seq[j]? with
    | some p => p.2
    | none => stateAt ex j

omit [DecidableEq FN] [DecidableEq PN] in
/-- A step of a chain, by its index. -/
theorem chain_step {sig : Signature} {R : List Semantics.Rule} :
    ∀ (seq : List (GroundRuleInstance FN PN E × Semantics.State FN PN E)) (S : Semantics.State FN PN E), Semantics.followsSteps sig R S seq →
      ∀ j (p : GroundRuleInstance FN PN E × Semantics.State FN PN E), seq[j]? = some p →
        ∃ S0, (j = 0 → S0 = S) ∧ (∀ j', j = j' + 1 → ∃ q, seq[j']? = some q ∧ S0 = q.2) ∧
          Semantics.Steps sig R S0 p.1 p.2
  | [], _, _, j, p, h => by simp at h
  | (g, S') :: rest, S, hc, j, p, h => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨S, fun _ => rfl, fun _ e => (by cases e), hc.1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨S0, h0, hs, hst⟩ := chain_step rest S' hc.2 j p h
      refine ⟨S0, fun e => (by cases e), fun j' e => ?_, hst⟩
      cases e
      cases j with
      | zero => exact ⟨(g, S'), rfl, h0 rfl⟩
      | succ j'' =>
        obtain ⟨q, hq, rfl⟩ := hs j'' rfl
        exact ⟨q, by simpa using hq, rfl⟩

omit [DecidableEq FN] [DecidableEq PN] in
/-- The step from the state after `j` steps to the next one. -/
theorem steps_at {sig : Signature} {R : List Semantics.Rule} {ex : Semantics.Execution FN PN E}
    (hc : Semantics.followsSteps sig R ex.init ex.seq) {j : Nat} {p : GroundRuleInstance FN PN E × Semantics.State FN PN E}
    (hp : ex.seq[j]? = some p) : Semantics.Steps sig R (stateAt ex j) p.1 p.2 ∧ stateAt ex (j + 1) = p.2 := by
  obtain ⟨S0, h0, hs, hst⟩ := chain_step ex.seq ex.init hc j p hp
  refine ⟨?_, by simp [stateAt, hp]⟩
  cases j with
  | zero => rw [h0 rfl] at hst; exact hst
  | succ j =>
    obtain ⟨q, hq, rfl⟩ := hs j rfl
    have : stateAt ex (j + 1) = q.2 := by simp [stateAt, hq]
    rw [this]; exact hst

/-! ## What the attacker received -/

/-- The fact `!K(c)`. -/
def kFactG (c : MsgE FN PN E) : GFact FN PN E := ⟨"K", true, [c]⟩

/-- The classes sent to the attacker (by the `Out` rule) in the first `j` steps. -/
def outsBefore (ex : Semantics.Execution FN PN E) (j : Nat) (c : MsgE FN PN E) : Prop :=
  ∃ i < j, ∃ p, ex.seq[i]? = some p ∧ (⟨"Out", false, [c]⟩ : GFact FN PN E) ∈ p.1.premises

/-- The fresh names the attacker generated (by the `FreshK` rule) in the first `j` steps. -/
def freshBefore (ex : Semantics.Execution FN PN E) (j : Nat) (n : FN) : Prop :=
  ∃ i < j, ∃ p, ex.seq[i]? = some p ∧
    (⟨"Fr", false, [Msg.cls E (Term.fresh n)]⟩ : GFact FN PN E) ∈ p.1.premises ∧
    kFactG (Msg.cls E (Term.fresh n)) ∈ p.1.conclusions

/-- No protocol rule of the fragment concludes `K`. -/
theorem no_K_conc {sig : Signature} {ru : Semantics.Rule} (h : ru.inFragment sig = true)
    {fa : Semantics.Fact TheoryTerm} (hfa : fa ∈ ru.conclusions) : fa.name ≠ "K" := by
  simp only [Rule.inFragment, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 fa hfa
  intro hk
  simp [hk, reservedName] at this

/-! ## Counting, for any decidable equality (the book's multisets count classically) -/

theorem count_zero_iff_inst {α : Type} (d : DecidableEq α) (l : List α) (a : α) :
    @List.count α (@instBEqOfDecidableEq α d) a l = 0 ↔ a ∉ l := by
  letI := d; exact List.count_eq_zero

theorem count_pos_iff_inst {α : Type} (d : DecidableEq α) (l : List α) (a : α) :
    0 < @List.count α (@instBEqOfDecidableEq α d) a l ↔ a ∈ l := by
  letI := d; exact List.count_pos_iff

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- The count of a persistent fact among the linear facts is zero. -/
theorem lfacts_persistent {l : List (GFact FN PN E)} {f : GFact FN PN E} (hf : f.persistent = true) :
    lfacts l f = 0 := by
  simp only [lfacts, Semantics.Multiset.ofList]
  exact (count_zero_iff_inst _ _ _).2 (by simp [hf])

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem ofList_pos {l : List (GFact FN PN E)} {f : GFact FN PN E} (h : 0 < Semantics.Multiset.ofList l f) :
    f ∈ l := by
  simp only [Semantics.Multiset.ofList] at h
  exact (count_pos_iff_inst _ _ _).1 h

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
theorem pfacts_mem {l : List (GFact FN PN E)} {f : GFact FN PN E} (hf : f ∈ l) (hp : f.persistent = true) :
    (pfacts l).toSet f := by
  simp only [pfacts, Semantics.Multiset.toSet, Semantics.Multiset.ofList]
  exact (count_pos_iff_inst _ _ _).2 (by simp [hf, hp])

/-! ## The book's rules of the attacker's knowledge -/

/-- A rule of the attacker's knowledge alone: no actions, and only premises and conclusions
    `!K(t)`. -/
def PureK (r : Semantics.Rule) : Prop :=
  r.actions = [] ∧ (∀ fa ∈ r.premises, ∃ u, fa = ⟨"K", true, [u]⟩) ∧
    (∀ fa ∈ r.conclusions, ∃ u, fa = ⟨"K", true, [u]⟩)

omit [PubConst PN] [DecidableEq FN] [DecidableEq PN] in
/-- **The book's message deduction rules**, for every signature: `Out`, `In`, `FreshK`, and
    rules of the attacker's knowledge alone (`PubK`, `App_f`, `Dest_f`, `Elem_f`, `NatK`). -/
theorem mdr_cases {sig : Signature} {r : Semantics.Rule} (h : r ∈ messageDeductionRules sig) :
    r = outRule ∨ r = inRule ∨ r = freshKRule ∨ PureK r := by
  have hk : ∀ (n : String) (ps : List TheoryTerm) (c : TheoryTerm),
      PureK ⟨n, ps.map (fun p => ⟨"K", true, [p]⟩), [], [⟨"K", true, [c]⟩]⟩ := by
    intro n ps c
    refine ⟨rfl, ?_, ?_⟩
    · intro fa hfa
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hfa
      exact ⟨p, rfl⟩
    · intro fa hfa
      simp only [List.mem_singleton] at hfa
      exact ⟨c, hfa⟩
  simp only [messageDeductionRules, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_filter, List.not_mem_nil, or_false] at h
  rcases h with (((((rfl | rfl | rfl | rfl) | ⟨f, -, rfl⟩) | hd) | hu) | ⟨s, -, rfl⟩) | hn
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (by simpa [pubKRule] using hk "PubK" [] (.var ⟨"x", .pub⟩))))
  · refine .inr (.inr (.inr ?_))
    simpa [appKRule, List.map_map, Function.comp_def] using
      hk ("App_" ++ f.name.text) ((List.range f.arity).map (fun i => .var (deductionArgVar i)))
        (.app f.name ((List.range f.arity).map (fun i => .var (deductionArgVar i))))
  · refine .inr (.inr (.inr ?_))
    simp only [destKRules, List.mem_filterMap] at hd
    obtain ⟨e, -, he⟩ := hd
    split at he
    · split at he
      · cases he
        rename_i f ps _ _
        simpa [destKRule, List.map_map, Function.comp_def] using
          hk ("Dest_" ++ f.text) (ps.map EquationTerm.term) (EquationTerm.term e.rhs)
      · cases he
    · cases he
  · refine .inr (.inr (.inr ?_))
    split at hu
    · simp only [List.mem_singleton] at hu
      subst hu
      simpa [unionKRule, elemKRule] using
        hk _ [.app "union" [deductionVarX, deductionVarY]] deductionVarX
    · cases hu
  · refine .inr (.inr (.inr ?_))
    simpa [elemKRule] using hk _ [.app s.name [deductionVarX, deductionVarY]] deductionVarX
  · refine .inr (.inr (.inr ?_))
    split at hn
    · simp only [List.mem_singleton] at hn
      subst hn
      simpa [natKRule] using hk "NatK" [] (.var ⟨"x", .nat⟩)
    · cases hn

/-! ## What the attacker knows -/

variable (sig) in
/-- **What the book's attacker knows**, from the messages sent (`O`) and the fresh names it
    generated (`F`): the closure under the book's message deduction rules
    (`messageDeductionRules`) whose premises are facts `!K(u)`, modulo the equations. It is
    one definition for every signature; `Cert/NormalForm/Instance.lean` reads it in the
    fragment `GraphSig` (`knows_bk`). -/
inductive Knows (O : Msg FN PN → Prop) (F : FN → Prop) : Msg FN PN → Prop
  | out {m : Msg FN PN} : O m → Knows O F m
  | fresh {n : FN} : F n → Knows O F (.fresh n)
  | rule {r : Semantics.Rule} {θ : Semantics.GSubst FN PN} {t : TheoryTerm} :
      r ∈ messageDeductionRules sig → θ.RespectsSorts sig →
      (∀ fa ∈ r.premises, ∃ u, fa = ⟨"K", true, [u]⟩) →
      (∀ u, (⟨"K", true, [u]⟩ : Semantics.Fact TheoryTerm) ∈ r.premises → Knows O F (u.inst θ)) →
      (⟨"K", true, [t]⟩ : Semantics.Fact TheoryTerm) ∈ r.conclusions → Knows O F (t.inst θ)
  | eqv {m m' : Msg FN PN} : Knows O F m → Semantics.EqE sig.equations m m' → Knows O F m'

omit [DecidableEq FN] [DecidableEq PN] in
theorem knows_mono {O O' : Msg FN PN → Prop} {F F' : FN → Prop}
    (hO : ∀ m, O m → O' m) (hF : ∀ n, F n → F' n) {m : Msg FN PN} (h : Knows sig O F m) :
    Knows sig O' F' m := by
  induction h with
  | out ho => exact .out (hO _ ho)
  | fresh hn => exact .fresh (hF _ hn)
  | rule hr hθ hp _ hc ih => exact .rule hr hθ hp ih hc
  | eqv _ he ih => exact .eqv ih he

omit [DecidableEq FN] [DecidableEq PN] in
/-- **What the book's attacker knows in an execution.** Every `!K(c)` of the state after `j`
    steps is, for each representative of `c`, in `Knows` of the messages sent and the fresh
    names generated in the first `j` steps. -/
theorem k_knows {T : Theory} (hfrag : R0.all (Rule.inFragment T.sig) = true)
    {ex : Semantics.Execution FN PN T.sig.equations}
    (hv : ex.Valid T.sig (R0 ++ messageDeductionRules T.sig)) :
    ∀ j (c : MsgE FN PN T.sig.equations), 0 < stateAt ex j (kFactG c) →
      ∀ m : Msg FN PN, m.cls T.sig.equations = c →
        Knows T.sig (fun m => outsBefore ex j (m.cls _)) (freshBefore ex j) m := by
  intro j
  induction j with
  | zero =>
    intro c h
    have h0 : ex.init = Semantics.Multiset.empty := hv.1
    simp only [stateAt, h0, Semantics.Multiset.empty] at h
    exact absurd h (Nat.lt_irrefl 0)
  | succ j ih =>
    intro c hpos m hm
    -- a representative of a class with `!K` in the previous state
    have hprev : ∀ (c' : MsgE FN PN T.sig.equations), 0 < stateAt ex j (kFactG c') →
        ∀ m', m'.cls T.sig.equations = c' →
          Knows T.sig (fun m => outsBefore ex (j + 1) (m.cls _)) (freshBefore ex (j + 1)) m' :=
      fun c' h m' hm' => knows_mono (fun _ ⟨i, hi, p, hp, hl⟩ => ⟨i, by omega, p, hp, hl⟩)
        (fun _ ⟨i, hi, p, hp, hl⟩ => ⟨i, by omega, p, hp, hl⟩) (ih c' h m' hm')
    cases hp : ex.seq[j]? with
    | none =>
      simp only [stateAt, hp] at hpos
      exact hprev c hpos m hm
    | some p =>
      obtain ⟨⟨hgi, hS', _, hpf⟩, heq⟩ := steps_at hv.2.1 hp
      rw [heq, hS'] at hpos
      simp only [Semantics.Multiset.union, Semantics.Multiset.diff,
        lfacts_persistent (show (kFactG c).persistent = true from rfl), Nat.sub_zero] at hpos
      by_cases hold : 0 < stateAt ex j (kFactG c)
      · exact hprev c hold m hm
      · have hnew : 0 < Semantics.Multiset.ofList p.1.conclusions (kFactG c) := by omega
        have hmem := ofList_pos hnew
        obtain ⟨ru, hru, θ, hθ, hg⟩ := hgi
        rw [hg] at hmem
        simp only [Rule.inst, List.mem_map] at hmem
        obtain ⟨fa, hfa, hfc⟩ := hmem
        -- the `K` fact as a rule's conclusion
        have hname : fa.name = "K" := by
          have := congrArg Fact.name hfc; simpa [Fact.inst, kFactG] using this
        have hargs : fa.args.map (fun t => (t.inst θ).cls T.sig.equations) = [c] := by
          have := congrArg Fact.args hfc; simpa [Fact.inst, kFactG] using this
        simp only [List.mem_append, List.mem_singleton] at hru
        rcases hru with (hru | hru) | hru
        · exact absurd hname (no_K_conc (List.all_eq_true.1 hfrag ru hru) hfa)
        · rcases mdr_cases hru with rfl | rfl | rfl | ⟨-, hprem, hconc⟩
          · -- `Out`: a message sent
            simp only [outRule, List.mem_singleton] at hfa
            subst hfa
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            refine .out ⟨j, by omega, p, hp, ?_⟩
            rw [hg]
            simp [Rule.inst, outRule, Fact.inst, deductionVarX, hm, ← hargs]
          · simp [inRule] at hfa; subst hfa; simp at hname
          · -- `FreshK`: a fresh name generated
            simp only [freshKRule, List.mem_singleton] at hfa
            subst hfa
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            obtain ⟨n, hn⟩ := hθ ⟨"x", .fresh⟩
            simp only [Term.inst_var, Term.inst_pub, Term.inst_app, hn] at hargs
            have hfr : freshBefore ex (j + 1) n := by
              refine ⟨j, by omega, p, hp, ?_, ?_⟩
              · rw [hg]; simp [Rule.inst, freshKRule, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, hn]
              · rw [hg]; simp [Rule.inst, freshKRule, Fact.inst, Term.inst_var, Term.inst_pub, Term.inst_app, hn, kFactG]
            exact .eqv (.fresh hfr) (Quotient.exact (hargs.trans hm.symm))
          · -- a rule of the knowledge alone, whose premises are known
            obtain ⟨t, rfl⟩ := hconc fa hfa
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hargs
            refine .eqv (.rule hru hθ hprem (fun u hu => ?_) hfa)
              (Quotient.exact (hargs.trans hm.symm))
            apply hprev ((u.inst θ).cls T.sig.equations) _ _ rfl
            apply hpf
            rw [hg]
            apply pfacts_mem _ rfl
            exact List.mem_map.2 ⟨_, hu, by simp [Fact.inst, kFactG]⟩
        · -- the Fresh rule concludes `Fr`, not `K`
          subst hru
          simp [freshRule] at hfa
          subst hfa
          simp at hname

end Tamarin.Cert.NormalForm
