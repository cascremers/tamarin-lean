/-
  Proof of design document §15.5, item 4: from semantics executions to the DSL's traces.

  For every execution of the semantics, there is a list of entries of `ReachableL` with
  `LinearL` whose actions correspond to the execution's trace (`fromSemantics`). The list is
  built step by step:
  * a Fresh instance: nothing (its `Fr` fact waits for the step that consumes it);
  * `[Fr(~x)] --> [!K(~x)]`: the attacker's random value;
  * `[!K(x)] --[K(x)]-> [In(x)]`: `isend`;
  * other deduction steps (`Out`, public constants, function symbols, an element of a
    sum): nothing;
  * an instance of a rule of the theory: the DSL's rule step, with the handles of the
    facts that the instance consumes.

  Fresh values are renamed (`semanticsRen`). The DSL generates a rule's fresh values when the
  rule fires, at the current trace index; the semantics generates them earlier, with Fresh
  instances. The renaming is fixed in advance from the execution: the number of entries
  that each semantics step appends depends only on the step (`entLen`), so the index at which
  the DSL generates the value for a `Fr` fact is known before the simulation starts.
-/
import TamarinDyLean.Correspondence.ToSemantics

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The entries of each semantics step, and the renaming of fresh values -/

section Ren

attribute [local instance] Classical.propDecidable

variable {T : Theory}

/-- The number of `Fr` facts in a list. -/
def countFr {E : List Equation} (l : List (GFact FV PV E)) : Nat := l.countP (fun f => f.name == "Fr")

/-- The number of entries that the simulation appends for a semantics step:
    * a Fresh instance (a `Fr` conclusion): none;
    * a deduction step with conclusion `!K`: two (a random value) for `[Fr(~x)] --> [!K(~x)]`,
      none for the others;
    * `[!K(x)] --[K(x)]-> [In(x)]` (action `K`): two (`isend`);
    * an instance of a rule of the theory: its fresh values, its event, its conclusions.
    Each case is at least the number of `Fr` premises, which the renaming uses. -/
def entLen {E : List Equation} (g : GroundRuleInstance FV PV E) : Nat :=
  if g.conclusions.any (fun f => f.name == "Fr") then countFr g.premises
  else if g.conclusions.any (fun f => f.name == "K") then 2 * countFr g.premises
  else if g.actions.any (fun f => f.name == "K") then 2 + countFr g.premises
  else countFr g.premises + 1 + g.conclusions.length

theorem countFr_le_entLen {E : List Equation} (g : GroundRuleInstance FV PV E) : countFr g.premises ≤ entLen g := by
  unfold entLen
  split
  · exact Nat.le_refl _
  · split
    · omega
    · split <;> omega

/-- The number of entries for the first `j` steps. -/
def Lpos {E : List Equation} (seq : List (GroundRuleInstance FV PV E × State FV PV E)) (j : Nat) : Nat :=
  ((seq.take j).map (fun p => entLen p.1)).sum

theorem Lpos_succ {E : List Equation} (seq : List (GroundRuleInstance FV PV E × State FV PV E)) {j : Nat}
    (hj : j < seq.length) : Lpos seq (j + 1) = Lpos seq j + entLen seq[j].1 := by
  simp only [Lpos, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem Lpos_mono {E : List Equation} (seq : List (GroundRuleInstance FV PV E × State FV PV E)) {j j' : Nat}
    (h : j ≤ j') : Lpos seq j ≤ Lpos seq j' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := ih (by omega)
    rcases Nat.lt_or_ge (j + d) seq.length with hm | hm
    · rw [show j + (d + 1) = (j + d) + 1 by omega, Lpos_succ seq hm]; omega
    · have e : Lpos seq (j + (d + 1)) = Lpos seq (j + d) := by
        simp only [Lpos, List.take_of_length_le (show seq.length ≤ j + (d + 1) by omega),
          List.take_of_length_le hm]
      omega

/-- `Fr(n)` as a ground fact. -/
abbrev frOf (sig : Signature) (n : FV) : GFact FV PV sig.equations := frFact (Msg.cls sig.equations (.fresh n : M))

/-- The first step whose premises contain `Fr(n)`. -/
noncomputable def firstCons (seq : List (BStep T)) (n : FV) : Option Nat :=
  seq.findIdx? (fun p => decide (frOf T.sig n ∈ p.1.premises))

/-- The position of `Fr(n)` among the `Fr` premises of the step `j`. -/
noncomputable def frIdx (seq : List (BStep T)) (j : Nat) (n : FV) : Nat :=
  ((seq[j]?.map (fun p => (p.1.premises.filter (fun f => f.name == "Fr")).idxOf (frOf T.sig n))).getD 0)

/-- **The renaming of fresh values.** A fresh value whose `Fr` fact some step consumes
    becomes the random value that the DSL generates for it: its index is the number of
    entries before the step plus its position among the step's `Fr` premises, its size
    32. An unconsumed semantics name is encoded at its own index with size zero. -/
noncomputable def semanticsRen (seq : List (BStep T)) (n : FV) : FV :=
  match firstCons seq n with
  | some j => freshName (Lpos seq j + frIdx seq j n) 32
  | none => freshName n 0

theorem firstCons_some {seq : List (BStep T)} {n : FV} {j : Nat} (h : firstCons seq n = some j) :
    ∃ hj : j < seq.length, frOf T.sig n ∈ seq[j].1.premises ∧ ∀ j' (hj' : j' < j), frOf T.sig n ∉ (seq[j']'(by omega)).1.premises := by
  unfold firstCons at h
  obtain ⟨hj, h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  refine ⟨hj, by simpa using h1, fun j' hj' => ?_⟩
  have := h2 j' hj'
  simpa using this

theorem firstCons_none {seq : List (BStep T)} {n : FV} (h : firstCons seq n = none) :
    ∀ p ∈ seq, frOf T.sig n ∉ p.1.premises := by
  unfold firstCons at h
  intro p hp
  have := List.findIdx?_eq_none_iff.1 h p hp
  simpa using this

/-- The first consumer is the step that consumes `Fr(n)` if no earlier step did. -/
theorem firstCons_eq {seq : List (BStep T)} {n : FV} {j : Nat} (hj : j < seq.length)
    (hin : frOf T.sig n ∈ seq[j].1.premises) (hbefore : ∀ j' (hj' : j' < j), frOf T.sig n ∉ (seq[j']'(by omega)).1.premises) :
    firstCons seq n = some j := by
  unfold firstCons
  apply List.findIdx?_eq_some_iff_getElem.2
  refine ⟨hj, by simpa using hin, fun j' hj' => ?_⟩
  simpa using hbefore j' hj'

theorem frIdx_lt {seq : List (BStep T)} {n : FV} {j : Nat} (hj : j < seq.length)
    (hin : frOf T.sig n ∈ seq[j].1.premises) : frIdx seq j n < countFr seq[j].1.premises := by
  simp only [frIdx, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, countFr,
    List.countP_eq_length_filter]
  apply List.idxOf_lt_length_of_mem
  exact List.mem_filter.2 ⟨hin, by simp [frOf, frFact]⟩

theorem frIdx_get {seq : List (BStep T)} {n : FV} {j : Nat} (hj : j < seq.length)
    (hin : frOf T.sig n ∈ seq[j].1.premises) :
    ∃ hlt : frIdx seq j n < (seq[j].1.premises.filter (fun f => f.name == "Fr")).length,
      (seq[j].1.premises.filter (fun f => f.name == "Fr"))[frIdx seq j n] = frOf T.sig n := by
  have hmem : frOf T.sig n ∈ seq[j].1.premises.filter (fun f => f.name == "Fr") :=
    List.mem_filter.2 ⟨hin, by simp [frOf, frFact]⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  simp only [frIdx, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  exact ⟨hlt, List.getElem_idxOf hlt⟩

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- **The renaming is injective.** -/
theorem semanticsRen_inj (hs : SigOK T.sig) (seq : List (BStep T)) : Inj (semanticsRen seq) := by
  intro a b h
  have key : ∀ {a b : FV} {j j' : Nat}, firstCons seq a = some j → firstCons seq b = some j' → j < j' →
      Lpos seq j + frIdx seq j a ≠ Lpos seq j' + frIdx seq j' b := by
    intro a b j j' ha hb hlt
    obtain ⟨hj, hina, -⟩ := firstCons_some ha
    have h1 := frIdx_lt hj hina
    have h2 := countFr_le_entLen seq[j].1
    have h3 := Lpos_succ seq hj
    have h4 := Lpos_mono seq (show j + 1 ≤ j' by omega)
    omega
  unfold semanticsRen at h
  cases ha : firstCons seq a <;> cases hb : firstCons seq b <;> simp only [ha, hb] at h
  · simp only [freshName_inj] at h
    exact h.1
  · simp only [freshName_inj] at h; omega
  · simp only [freshName_inj] at h; omega
  · rename_i j j'
    simp only [freshName_inj] at h
    rcases Nat.lt_trichotomy j j' with hlt | rfl | hgt
    · exact absurd h.1 (key ha hb hlt)
    · have hi : frIdx seq j a = frIdx seq j b := by omega
      obtain ⟨hj, hina, -⟩ := firstCons_some ha
      obtain ⟨_, hinb, -⟩ := firstCons_some hb
      obtain ⟨h1, e1⟩ := frIdx_get hj hina
      obtain ⟨h2, e2⟩ := frIdx_get hj hinb
      have e : frOf T.sig a = frOf T.sig b := by
        rw [← e1, ← e2]; simp only [hi]
      simp only [frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at e
      exact fresh_cls_inj hs e
    · exact absurd h.1.symm (key hb ha hgt)

end Ren

/-! ## States along an execution, and multisets as lists -/

section States

variable {E : List Equation}

/-- The state before step `j` of an execution that starts in `S0`. -/
def stateAt (S0 : State FV PV E) (seq : List (GroundRuleInstance FV PV E × State FV PV E)) : Nat → State FV PV E
  | 0 => S0
  | j + 1 => (seq[j]?.map Prod.snd).getD Multiset.empty

theorem stateAt_cons (S0 : State FV PV E) (p : GroundRuleInstance FV PV E × State FV PV E)
    (rest : List (GroundRuleInstance FV PV E × State FV PV E)) (j : Nat) :
    stateAt S0 (p :: rest) (j + 1) = stateAt p.2 rest j := by
  cases j <;> simp [stateAt]

/-- Each step of a chain. -/
theorem chain_at {sig : Signature} {R : List Rule} :
    ∀ {S0 : State FV PV E} {seq : List (GroundRuleInstance FV PV E × State FV PV E)}, followsSteps sig R S0 seq →
      ∀ (j : Nat) (hj : j < seq.length), Steps sig R (stateAt S0 seq j) seq[j].1 seq[j].2
  | _, [], _, j, hj => by simp at hj
  | S0, (g, S') :: rest, h, j, hj => by
    match j with
    | 0 => exact h.1
    | j + 1 =>
      rw [stateAt_cons]
      exact chain_at h.2 j (by simpa using hj)

theorem stateAt_succ (S0 : State FV PV E) (seq : List (GroundRuleInstance FV PV E × State FV PV E)) {j : Nat}
    (hj : j < seq.length) : stateAt S0 seq (j + 1) = seq[j].2 := by
  simp [stateAt, List.getElem?_eq_getElem hj]

section Generic

variable {α : Type}

open Classical in
/-- A sub-multiset of a list is a prefix of a permutation of it. -/
theorem perm_of_sub : ∀ (L A : List α), (Multiset.ofList L).Sub (Multiset.ofList A) →
    ∃ A', A.Perm (L ++ A')
  | [], A, _ => ⟨A, List.Perm.refl _⟩
  | x :: L, A, h => by
    have hx : x ∈ A := by
      have := h x
      simp only [Multiset.ofList_apply, List.count_cons, beq_self_eq_true, ↓reduceIte] at this
      exact List.count_pos_iff.1 (by omega)
    have hsub : (Multiset.ofList L).Sub (Multiset.ofList (A.erase x)) := by
      intro a
      have := h a
      simp only [Multiset.ofList_apply, List.count_cons, List.count_erase] at this ⊢
      split at this <;> split <;> simp_all <;> omega
    obtain ⟨A', hA'⟩ := perm_of_sub L (A.erase x) hsub
    exact ⟨A', (List.perm_cons_erase hx).trans (hA'.cons x)⟩

open Classical in
theorem mem_of_sub {L A : List α} (h : (Multiset.ofList L).Sub (Multiset.ofList A)) {x : α}
    (hx : x ∈ L) : x ∈ A := by
  have := h x
  simp only [Multiset.ofList_apply] at this
  exact List.count_pos_iff.1 (Nat.lt_of_lt_of_le (List.count_pos_iff.2 hx) this)

open Classical in
/-- Elements that occur at most once: a list without duplicates. -/
theorem nodup_of_sub : ∀ {L A : List α}, (Multiset.ofList L).Sub (Multiset.ofList A) →
    (∀ x ∈ L, (Multiset.ofList A) x ≤ 1) → L.Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: L, A, h, h1 => by
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, nodup_of_sub (A := A) (fun a => ?_) (fun y hy => h1 y (by simp [hy]))⟩
    · have e1 := h x
      have e2 := h1 x (by simp)
      have e3 := List.count_pos_iff.2 hx
      simp only [Multiset.ofList_apply, List.count_cons, beq_self_eq_true, ↓reduceIte] at e1 e2
      omega
    · have := h a
      simp only [Multiset.ofList_apply, List.count_cons] at this ⊢
      split at this <;> omega

open Classical in
/-- **Choosing handles.** For premises whose linear part is a sub-multiset of the facts of
    some handles, and whose persistent part occurs among them, there are handles for all
    premises, distinct for the linear ones. -/
theorem choose_handles (lin : α → Bool) : ∀ (PI : List α) (stored : List (Nat × α)),
    (Multiset.ofList (PI.filter lin)).Sub (Multiset.ofList (stored.map Prod.snd)) →
    (∀ y ∈ PI, lin y = false → y ∈ stored.map Prod.snd) →
    ∃ (hs : List Nat) (R : List (Nat × α)), hs.length = PI.length ∧
      (∀ i (h1 : i < hs.length) (h2 : i < PI.length), (hs[i], PI[i]) ∈ stored) ∧
      stored.Perm ((hs.zip PI).filter (fun p => lin p.2) ++ R)
  | [], stored, _, _ => ⟨[], stored, rfl, by simp, by simp⟩
  | y :: PI, stored, hc, hp => by
    have hy : y ∈ stored.map Prod.snd := by
      cases hly : lin y
      · exact hp y (by simp) hly
      · exact mem_of_sub hc (by simp [List.filter_cons, hly])
    obtain ⟨p, hp_mem, hpy⟩ := List.mem_map.1 hy
    cases hly : lin y
    · -- persistent: use `p` and keep it
      have hc' : (Multiset.ofList (PI.filter lin)).Sub (Multiset.ofList (stored.map Prod.snd)) := by
        intro z; have := hc z; simpa [List.filter_cons, hly] using this
      obtain ⟨hs, R, hlen, hmem, hperm⟩ := choose_handles lin PI stored hc' (fun z hz => hp z (by simp [hz]))
      refine ⟨p.1 :: hs, R, by simp [hlen], ?_, ?_⟩
      · intro i h1 h2
        match i with
        | 0 => simpa [← hpy] using hp_mem
        | i + 1 => exact hmem i (by simpa using h1) (by simpa using h2)
      · simpa [List.zip_cons_cons, List.filter_cons, hly] using hperm
    · -- linear: use `p` and remove it
      have hc' : (Multiset.ofList (PI.filter lin)).Sub (Multiset.ofList ((stored.erase p).map Prod.snd)) := by
        intro z
        have h1 := hc z
        have hperm := ((List.perm_cons_erase hp_mem).map Prod.snd).count_eq z
        simp only [List.map_cons, List.count_cons] at hperm
        simp only [Multiset.ofList_apply, List.filter_cons, hly, ↓reduceIte, List.count_cons] at h1 ⊢
        rw [hpy] at hperm
        split at h1 <;> split at hperm <;> simp_all <;> omega
      have hp' : ∀ z ∈ PI, lin z = false → z ∈ (stored.erase p).map Prod.snd := by
        intro z hz hzl
        obtain ⟨q, hq, hqz⟩ := List.mem_map.1 (hp z (by simp [hz]) hzl)
        have hne : q ≠ p := by
          intro e; subst e; rw [hpy] at hqz; subst hqz; rw [hly] at hzl; cases hzl
        exact List.mem_map.2 ⟨q, (List.mem_erase_of_ne hne).2 hq, hqz⟩
      obtain ⟨hs, R, hlen, hmem, hperm⟩ := choose_handles lin PI (stored.erase p) hc' hp'
      refine ⟨p.1 :: hs, R, by simp [hlen], ?_, ?_⟩
      · intro i h1 h2
        match i with
        | 0 => simpa [← hpy] using hp_mem
        | i + 1 =>
          simp only [List.getElem_cons_succ]
          exact List.mem_of_mem_erase (hmem i (by simpa using h1) (by simpa using h2))
      · refine (List.perm_cons_erase hp_mem).trans ?_
        simp only [List.zip_cons_cons, List.filter_cons, hly, ↓reduceIte, List.cons_append]
        rw [show (p.1, y) = p by rw [← hpy]]
        exact hperm.cons p

end Generic

/-- The state after a step, from a decomposition of the state before it. -/
theorem state_step {sig : Signature} {R : List Rule} {A A' : List (GFact FV PV E)} {g : GroundRuleInstance FV PV E}
    {S' : State FV PV E} (h : Steps sig R (Multiset.ofList A) g S')
    (hp : A.Perm (g.premises.filter (fun f => !f.persistent) ++ A')) : S' = Multiset.ofList (A' ++ g.conclusions) := by
  rw [h.2.1, Multiset.ofList_perm hp, Multiset.ofList_append, Multiset.ofList_append]
  rw [show lfacts g.premises = Multiset.ofList (g.premises.filter (fun f => !f.persistent)) from rfl,
    Multiset.union_diff_cancel_left]

/-- The linear premises of a step are in its state. -/
theorem lin_mem {sig : Signature} {R : List Rule} {A : List (GFact FV PV E)} {g : GroundRuleInstance FV PV E}
    {S' : State FV PV E} (h : Steps sig R (Multiset.ofList A) g S') {f : GFact FV PV E}
    (hf : f ∈ g.premises) (hl : f.persistent = false) : f ∈ A :=
  mem_of_sub h.2.2.1 (List.mem_filter.2 ⟨hf, by simp [hl]⟩)

/-- The persistent premises of a step are in its state. -/
theorem pers_mem {sig : Signature} {R : List Rule} {A : List (GFact FV PV E)} {g : GroundRuleInstance FV PV E}
    {S' : State FV PV E} (h : Steps sig R (Multiset.ofList A) g S') {f : GFact FV PV E}
    (hf : f ∈ g.premises) (hp : f.persistent = true) : f ∈ A := by
  have := h.2.2.2 f
  simp only [pfacts, Multiset.toSet_ofList] at this
  exact this (List.mem_filter.2 ⟨hf, by simp [hp]⟩)

end States

/-! ## The invariant of the simulation -/

section Inv

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A semantics fact and a stored fact of the DSL correspond. -/
def FactRel (sig : Signature) (ν : FV → FV) (f : GFact FV PV sig.equations) : LFact DFact → Prop
  | .In b => f.name = "In" ∧ f.persistent = false ∧ ∃ c, f.args = [c] ∧ VRel sig ν c b
  | .user u => f.name ≠ "In" ∧ f.name = u.name ∧ f.persistent = u.persistent ∧
      ListRel (VRel sig ν) f.args u.args

variable {sig : Signature} {ν : FV → FV}

theorem VRel.unique (hs : SigOK sig) (hν : Inj ν) {c : MsgE FV PV sig.equations} {b b' : Bytes}
    (h : VRel sig ν c b) (h' : VRel sig ν c b') : b = b' := by
  obtain ⟨m, -, rfl, rfl⟩ := h
  obtain ⟨m', -, hm', rfl⟩ := h'
  exact hs.respects hν hm'

theorem VRel.unique_left (hs : SigOK sig) (hν : Inj ν) {c c' : MsgE FV PV sig.equations} {b : Bytes}
    (h : VRel sig ν c b) (h' : VRel sig ν c' b) : c = c' := by
  obtain ⟨m, hmb, rfl, rfl⟩ := h
  obtain ⟨m', hmb', rfl, hm'⟩ := h'
  exact ((vl_eq_iff hs hν hmb hmb').1 hm'.symm)

theorem ListRel.unique (hs : SigOK sig) (hν : Inj ν) : ∀ {cs : List (MsgE FV PV sig.equations)} {bs bs' : List Bytes},
    ListRel (VRel sig ν) cs bs → ListRel (VRel sig ν) cs bs' → bs = bs'
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, .cons h1' h2' => by
    rw [VRel.unique hs hν h1 h1', ListRel.unique hs hν h2 h2']

theorem FactRel.unique (hs : SigOK sig) (hν : Inj ν) {f : GFact FV PV sig.equations} :
    ∀ {d d' : LFact DFact}, FactRel sig ν f d → FactRel sig ν f d' → d = d'
  | .In b, .In b', ⟨_, _, c, hc, hb⟩, ⟨_, _, c', hc', hb'⟩ => by
    rw [hc] at hc'; simp only [List.cons.injEq, and_true] at hc'; subst hc'
    rw [VRel.unique hs hν hb hb']
  | .In _, .user _, ⟨h1, _⟩, ⟨h2, _⟩ => absurd h1 h2
  | .user _, .In _, ⟨h1, _⟩, ⟨h2, _⟩ => absurd h2 h1
  | .user ⟨n, p, as⟩, .user ⟨n', p', as'⟩, ⟨_, hn, hp, ha⟩, ⟨_, hn', hp', ha'⟩ => by
    simp only at hn hp hn' hp' ha ha'
    rw [← hn, ← hn', ← hp, ← hp', ListRel.unique hs hν ha ha']

theorem KnowsL.mono {es : List Entry} (new : List Entry) {b : Bytes} (h : KnowsL sig es b) :
    KnowsL sig (es ++ new) b := by
  induction h with
  | sent hi => exact .sent (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi)
  | lit l => exact .lit l
  | app f args hp _ ih => exact .app f args hp ih
  | elem hms _ hv hx ih => exact .elem hms ih hv hx
  | acElem hs hel _ hv hx ih => exact .acElem hs hel ih hv hx

/-- The semantics state as a list: the facts of the stored handles, `!K` facts, the `Fr` facts
    of the fresh values that wait for their step, and `Out` facts. -/
def stateList (sig : Signature) (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M)
    (frs : List FV) (outs : List M) : List (GFact FV PV sig.equations) :=
  stored.map Prod.snd ++ ks.map (fun m => kFact (m.cls sig.equations)) ++ frs.map (frOf sig) ++
    outs.map (fun m => outFact (m.cls sig.equations))

/-- **The invariant of the simulation** after `j` steps of the execution `seq`: the list of
    entries `es` with the positions `pos` of its events, and the state as `stateList`. -/
structure InvB (T : Theory) (seq : List (BStep T)) (j : Nat) (es : List Entry) (pos : Nat → Nat)
    (stored : List (Nat × GFact FV PV T.sig.equations)) (ks : List M) (frs : List FV) (outs : List M) : Prop where
  len : es.length = Lpos seq j
  reach : ReachableL T es
  lin : LinearL es
  ce : ConsumesEarlier es
  state : stateAt Multiset.empty seq j = Multiset.ofList (stateList T.sig stored ks frs outs)
  live : (stored.map Prod.fst).Perm (liveHandles es)
  st : ∀ p ∈ stored, p.2.name ≠ "Fr" ∧ p.2.name ≠ "K" ∧ p.2.name ≠ "Out" ∧
    ∃ d, es[p.1]? = some (.st d) ∧ FactRel T.sig (semanticsRen seq) p.2 d
  ks : ∀ m ∈ ks, KnowsL T.sig es (vl T.sig (semanticsRen seq) m)
  outs : ∀ m ∈ outs, KnowsL T.sig es (vl T.sig (semanticsRen seq) m)
  frsNodup : frs.Nodup
  frsFresh : ∀ n ∈ frs, ∃ j' < j, (seq[j']?.map Prod.fst) = some (freshInst (Msg.cls T.sig.equations (.fresh n : M)))
  frsPending : ∀ n ∈ frs, ∀ j' (_ : j' < j) (hl : j' < seq.length), frOf T.sig n ∉ (seq[j']).1.premises
  consumed : ∀ n j' (_ : j' < j) (hl : j' < seq.length), frOf T.sig n ∈ (seq[j']).1.premises →
    ∃ j'' < j, (seq[j'']?.map Prod.fst) = some (freshInst (Msg.cls T.sig.equations (.fresh n : M)))
  corr : CorrAt T.sig (semanticsRen seq) es (traceOf (seq.take j)) pos

/-- The invariant at the start. -/
theorem InvB.nil (T : Theory) (seq : List (BStep T)) : InvB T seq 0 [] (fun _ => 0) [] [] [] [] := by
  refine ⟨by simp [Lpos], .nil, ?_, ?_, ?_, ?_, by simp, by simp, by simp, List.nodup_nil, by simp, by simp,
    by intro n j' hj'; omega, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i₁ i₂ k₁ k₂ h r₁ r₂ h1; simp at h1
  · intro i ri hi; simp at hi
  · simp [stateAt, stateList, Multiset.ofList_nil]
  · simp [liveHandles]
  · rintro i j ⟨ri, hi⟩; simp at hi
  · rintro i ⟨ri, hi⟩; simp at hi
  · intro i ri hi; simp at hi
  · intro i ri hi; simp at hi
  · intro k f hk; simp [Semantics.idx, traceOf] at hk; omega
  · intro i ri hi; simp at hi

end Inv

/-! ## The kinds of semantics steps -/

section Kinds

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory}

/-- A semantics step is a Fresh instance, a deduction step, or an instance of a rule of the theory. -/
theorem isGroundInstance_cases {g : GroundRuleInstance FV PV T.sig.equations} (h : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g) :
    (∃ k : FV, g = freshInst (Msg.cls T.sig.equations (.fresh k : M))) ∨
    (∃ m : M, g = ⟨[outFact (m.cls T.sig.equations)], [], [kFact (m.cls T.sig.equations)]⟩) ∨
    (∃ m : M, m.Built T.sig ∧ g = ⟨[kFact (m.cls T.sig.equations)], [⟨"K", false, [m.cls T.sig.equations]⟩],
      [⟨"In", false, [m.cls T.sig.equations]⟩]⟩) ∨
    (∃ k : FV, g = ⟨[frOf T.sig k], [], [kFact (Msg.cls T.sig.equations (.fresh k : M))]⟩) ∨
    (∃ p : PV, g = ⟨[], [], [kFact (Msg.cls T.sig.equations (.pub p : M))]⟩) ∨
    (∃ fs ∈ T.sig.funs, fs.priv = false ∧ T.sig.destructors.contains fs.name = false ∧
      ∃ ms : List M, ms.length = fs.arity ∧
      g = ⟨ms.map (fun m => kFact (m.cls T.sig.equations)), [], [kFact (Msg.cls T.sig.equations (.app fs.name ms : M))]⟩) ∨
    (∃ e ∈ T.sig.rules, ∃ (f : String) (ps : List EquationTerm), e.lhs = .app f ps ∧
      T.sig.destructors.contains f = true ∧ T.sig.isPublic f ps.length = true ∧ ∃ θ : Nat → M,
      g = ⟨ps.map (fun p => kFact ((p.inst θ).cls T.sig.equations)), [],
        [kFact ((e.rhs.inst θ).cls T.sig.equations)]⟩) ∨
    (∃ f : String, T.sig.hasElem f = true ∧ ∃ a b : M, a.Built T.sig ∧ b.Built T.sig ∧
      g = ⟨[kFact (Msg.cls T.sig.equations (.app f [a, b] : M))], [], [kFact (a.cls T.sig.equations)]⟩) ∨
    (T.sig.nat = true ∧ ∃ m : M, m.IsNat ∧ g = ⟨[], [], [kFact (m.cls T.sig.equations)]⟩) ∨
    (∃ ru ∈ T.rules, ∃ θ : GSubst FV PV, θ.RespectsSorts T.sig ∧
      g = ru.inst T.sig.equations θ) := by
  obtain ⟨ru, hru, θ, hsort, rfl⟩ := h
  simp only [Theory.protocolAndDeductionRules, messageDeductionRules, List.mem_append, List.mem_cons, List.mem_map, List.mem_filter,
    List.not_mem_nil, or_false] at hru
  rcases hru with ((hru | ((((((rfl | rfl | rfl | rfl) | ⟨fs, ⟨hfs, hpriv⟩, rfl⟩) | hdest) | hun) |
    ⟨s, ⟨hs, hel⟩, rfl⟩) | hnat)) | rfl)
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨ru, hru, θ, hsort, rfl⟩))))))))
  · exact .inr (.inl ⟨θ ⟨"x", .msg⟩, by simp [outRule, Rule.inst, Fact.inst, Term.inst_var, deductionVarX, outFact, kFact]⟩)
  · exact .inr (.inr (.inl ⟨θ ⟨"x", .msg⟩, hsort ⟨"x", .msg⟩, by simp [inRule, Rule.inst, Fact.inst, Term.inst_var, deductionVarX, kFact]⟩))
  · obtain ⟨k, hk⟩ := hsort ⟨"x", .fresh⟩
    exact .inr (.inr (.inr (.inl ⟨k, by
      simp [freshKRule, Rule.inst, Fact.inst, Term.inst_var, hk, frOf, frFact, kFact]⟩)))
  · obtain ⟨p, hp⟩ := hsort ⟨"x", .pub⟩
    exact .inr (.inr (.inr (.inr (.inl ⟨p, by simp [pubKRule, Rule.inst, Fact.inst, Term.inst_var, hp, kFact]⟩))))
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpriv
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨fs, hfs, hpriv.1, hpriv.2,
      ((List.range fs.arity).map (fun i => Term.var (deductionArgVar i))).map (Term.inst θ), by simp, ?_⟩)))))
    simp [appKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_app, kFact, List.map_map, Function.comp_def]
  · obtain ⟨e, he, f, ps, hl, hdf, hpub, rfl⟩ := mem_destKRules hdest
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, he, f, ps, hl, hdf, hpub,
      fun n => θ (equationVar n), ?_⟩))))))
    simp [destKRule, Rule.inst, Fact.inst, EquationTerm.term_inst, kFact, List.map_map, Function.comp_def]
  · by_cases hms : T.sig.multiset = true
    · simp only [hms, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hun
      subst hun
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨"union", by simp [Signature.hasElem, hms],
        θ ⟨"x", .msg⟩, θ ⟨"y", .msg⟩, hsort ⟨"x", .msg⟩, hsort ⟨"y", .msg⟩, by
        simp [unionKRule, elemKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_app, deductionVarX, deductionVarY, kFact]⟩)))))))
    · simp [hms] at hun
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s.name, ?_,
      θ ⟨"x", .msg⟩, θ ⟨"y", .msg⟩, hsort ⟨"x", .msg⟩, hsort ⟨"y", .msg⟩, by
      simp [elemKRule, Rule.inst, Fact.inst, Term.inst_var, Term.inst_app, deductionVarX, deductionVarY, kFact]⟩)))))))
    simp only [Signature.hasElem, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact .inr ⟨s, hs, rfl, hel⟩
  · by_cases hn : T.sig.nat = true
    · simp only [hn, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hnat
      subst hnat
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hn, θ ⟨"x", .nat⟩,
        hsort ⟨"x", .nat⟩, by simp [natKRule, Rule.inst, Fact.inst, Term.inst_var, kFact]⟩))))))))
    · simp [hn] at hnat
  · obtain ⟨k, hk⟩ := hsort ⟨"x", .fresh⟩
    exact .inl ⟨k, by simp [freshRule, Rule.inst, Fact.inst, Term.inst_var, hk, freshInst]⟩

end Kinds

/-! ## Moving facts in and out of the state list -/

section StateList

variable {sig : Signature}

theorem exists_perm_cons {α : Type} {a : α} {l : List α} (h : a ∈ l) : ∃ rest, l.Perm (a :: rest) := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase h⟩

theorem stateList_congr {stored stored' : List (Nat × GFact FV PV sig.equations)} {ks ks' : List M}
    {frs frs' : List FV} {outs outs' : List M} (h1 : stored.Perm stored') (h2 : ks.Perm ks')
    (h3 : frs.Perm frs') (h4 : outs.Perm outs') :
    (stateList sig stored ks frs outs).Perm (stateList sig stored' ks' frs' outs') :=
  (((h1.map _).append (h2.map _)).append (h3.map _)).append (h4.map _)

theorem stateList_addK (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M) (frs : List FV)
    (outs : List M) (m : M) :
    (stateList sig stored ks frs outs ++ [kFact (m.cls sig.equations)]).Perm
      (stateList sig stored (ks ++ [m]) frs outs) := by
  simp only [stateList, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  rw [← List.append_assoc]
  exact List.perm_append_singleton _ _

theorem stateList_addKs (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M) (frs : List FV)
    (outs : List M) (ms : List M) :
    (stateList sig stored ks frs outs ++ ms.map (fun m => kFact (m.cls sig.equations))).Perm
      (stateList sig stored (ks ++ ms) frs outs) := by
  simp only [stateList, List.map_append, List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  rw [← List.append_assoc]
  exact List.perm_append_comm

theorem stateList_addFr (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M) (frs : List FV)
    (outs : List M) (n : FV) :
    (stateList sig stored ks frs outs ++ [frOf sig n]).Perm (stateList sig stored ks (frs ++ [n]) outs) := by
  simp only [stateList, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ (List.Perm.append_left _ ?_))
  exact List.perm_append_singleton _ _

theorem stateList_addOuts (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M) (frs : List FV)
    (outs : List M) (ms : List M) :
    stateList sig stored ks frs outs ++ ms.map (fun m => outFact (m.cls sig.equations)) =
      stateList sig stored ks frs (outs ++ ms) := by
  simp [stateList, List.append_assoc]

theorem stateList_addStored (stored : List (Nat × GFact FV PV sig.equations)) (ks : List M) (frs : List FV)
    (outs : List M) (new : List (Nat × GFact FV PV sig.equations)) :
    (stateList sig stored ks frs outs ++ new.map Prod.snd).Perm (stateList sig (stored ++ new) ks frs outs) := by
  simp only [stateList, List.map_append, List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.trans (by simp only [List.append_assoc]; exact List.Perm.refl _)

theorem stateList_removeOut {stored : List (Nat × GFact FV PV sig.equations)} {ks : List M} {frs : List FV}
    {outs rest : List M} {m : M} (h : outs.Perm (m :: rest)) :
    (stateList sig stored ks frs outs).Perm (outFact (m.cls sig.equations) :: stateList sig stored ks frs rest) := by
  refine (stateList_congr (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _) h).trans ?_
  simp only [stateList, List.map_cons]
  exact List.perm_middle

theorem stateList_removeFr {stored : List (Nat × GFact FV PV sig.equations)} {ks : List M} {frs rest : List FV}
    {outs : List M} {n : FV} (h : frs.Perm (n :: rest)) :
    (stateList sig stored ks frs outs).Perm (frOf sig n :: stateList sig stored ks rest outs) := by
  refine (stateList_congr (List.Perm.refl _) (List.Perm.refl _) h (List.Perm.refl _)).trans ?_
  simp only [stateList, List.map_cons, List.append_assoc, List.cons_append]
  rw [← List.append_assoc]
  exact List.perm_middle.trans (by simp only [List.append_assoc]; exact List.Perm.refl _)

theorem stateList_removeStored {stored Q R : List (Nat × GFact FV PV sig.equations)} {ks : List M} {frs : List FV}
    {outs : List M} (h : stored.Perm (Q ++ R)) :
    (stateList sig stored ks frs outs).Perm (Q.map Prod.snd ++ stateList sig R ks frs outs) := by
  refine (stateList_congr h (List.Perm.refl _) (List.Perm.refl _) (List.Perm.refl _)).trans ?_
  simp [stateList, List.append_assoc]

/-- What is in the state list, by the name of the fact. -/
theorem mem_stateList {stored : List (Nat × GFact FV PV sig.equations)} {ks : List M} {frs : List FV}
    {outs : List M} {f : GFact FV PV sig.equations} (hf : f ∈ stateList sig stored ks frs outs) :
    (∃ p ∈ stored, p.2 = f) ∨ (∃ m ∈ ks, f = kFact (m.cls sig.equations)) ∨ (∃ n ∈ frs, f = frOf sig n) ∨
      (∃ m ∈ outs, f = outFact (m.cls sig.equations)) := by
  simp only [stateList, List.mem_append, List.mem_map] at hf
  rcases hf with ((⟨p, hp, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨n, hn, rfl⟩) | ⟨m, hm, rfl⟩
  · exact .inl ⟨p, hp, rfl⟩
  · exact .inr (.inl ⟨m, hm, rfl⟩)
  · exact .inr (.inr (.inl ⟨n, hn, rfl⟩))
  · exact .inr (.inr (.inr ⟨m, hm, rfl⟩))

end StateList

/-! ## Steps without entries -/

section Quiet

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} {seq : List (BStep T)} {j : Nat} {es : List Entry} {pos : Nat → Nat}
  {stored : List (Nat × GFact FV PV T.sig.equations)} {ks : List M} {frs : List FV} {outs : List M}

theorem take_succ_eq {α : Type} (l : List α) {j : Nat} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

/-- A step that appends no entries, has no actions and consumes no `Fr` fact. -/
theorem InvB.quiet (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (ha : seq[j].1.actions = []) (hlen : entLen seq[j].1 = 0) (hnofr : ∀ n, frOf T.sig n ∉ seq[j].1.premises)
    {ks' outs' : List M} (hS : seq[j].2 = Multiset.ofList (stateList T.sig stored ks' frs outs'))
    (hks : ∀ m ∈ ks', KnowsL T.sig es (vl T.sig (semanticsRen seq) m))
    (houts : ∀ m ∈ outs', KnowsL T.sig es (vl T.sig (semanticsRen seq) m)) :
    InvB T seq (j + 1) es pos stored ks' frs outs' := by
  refine ⟨by simp [Lpos_succ seq hj, hlen, h.len], h.reach, h.lin, h.ce, by rw [stateAt_succ _ _ hj, hS],
    h.live, h.st, hks, houts, h.frsNodup, ?_, ?_, ?_, ?_⟩
  · intro n hn; obtain ⟨j', hj', e⟩ := h.frsFresh n hn; exact ⟨j', by omega, e⟩
  · intro n hn j' hj' hl
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact h.frsPending n hn j' hlt hl
    · obtain rfl : j' = j := by omega
      exact hnofr n
  · intro n j' hj' hl hin
    rcases Nat.lt_or_ge j' j with hlt | hge
    · obtain ⟨j'', hj'', e⟩ := h.consumed n j' hlt hl hin; exact ⟨j'', by omega, e⟩
    · obtain rfl : j' = j := by omega
      exact absurd hin (hnofr n)
  · have hc := h.corr.extend_quiet (new := []) (ext := [seq[j]]) (by simp) (by simp [ha])
    rw [List.append_nil, ← take_succ_eq seq hj] at hc
    exact hc

/-- A Fresh instance: its fresh value waits for the step that consumes its `Fr` fact. -/
theorem InvB.fresh (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length) (hE3 : freshValuesUnique seq)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2) (k : FV)
    (hg : seq[j].1 = freshInst (Msg.cls T.sig.equations (.fresh k : M))) :
    InvB T seq (j + 1) es pos stored ks (frs ++ [k]) outs := by
  rw [h.state] at hstep
  have hS : seq[j].2 = Multiset.ofList (stateList T.sig stored ks (frs ++ [k]) outs) := by
    rw [state_step hstep (A' := stateList T.sig stored ks frs outs) (by rw [hg]; simp [freshInst])]
    apply Multiset.ofList_perm
    rw [hg]
    exact stateList_addFr stored ks frs outs k
  have hfj : (seq[j]?.map Prod.fst) = some (freshInst (Msg.cls T.sig.equations (.fresh k : M))) := by
    rw [List.getElem?_eq_getElem hj, Option.map_some, hg]
  have hnew : ∀ j', j' < j → (seq[j']?.map Prod.fst) ≠ some (freshInst (Msg.cls T.sig.equations (.fresh k : M))) := by
    intro j' hj' e
    have := hE3 j' j _ e hfj
    omega
  have hl0 : seq[j].1.premises = [] := by rw [hg]; rfl
  refine ⟨by rw [Lpos_succ seq hj, h.len]; simp [entLen, hg, freshInst, countFr], h.reach, h.lin, h.ce,
    by rw [stateAt_succ _ _ hj, hS], h.live, h.st, h.ks, h.outs, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨h.frsNodup, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb; subst hab
    obtain ⟨j', hj', e⟩ := h.frsFresh a ha
    exact hnew j' hj' e
  · intro n hn
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨j', hj', e⟩ := h.frsFresh n hn; exact ⟨j', by omega, e⟩
    · simp only [List.mem_singleton] at hn; subst hn; exact ⟨j, by omega, hfj⟩
  · intro n hn j' hj' hl
    rcases Nat.lt_or_ge j' j with hlt | hge
    · rcases List.mem_append.1 hn with hn | hn
      · exact h.frsPending n hn j' hlt hl
      · simp only [List.mem_singleton] at hn; subst hn
        intro hin
        obtain ⟨j'', hj'', e⟩ := h.consumed n j' hlt hl hin
        exact hnew j'' hj'' e
    · obtain rfl : j' = j := by omega
      rw [hl0]; simp
  · intro n j' hj' hl hin
    rcases Nat.lt_or_ge j' j with hlt | hge
    · obtain ⟨j'', hj'', e⟩ := h.consumed n j' hlt hl hin; exact ⟨j'', by omega, e⟩
    · obtain rfl : j' = j := by omega
      rw [hl0] at hin; simp at hin
  · have hc := h.corr.extend_quiet (new := []) (ext := [seq[j]]) (by simp) (by simp [hg, freshInst])
    rw [List.append_nil, ← take_succ_eq seq hj] at hc
    exact hc

/-- `[Out(x)] --> [!K(x)]`: the message was sent when the rule that output it fired. -/
theorem InvB.out (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2) (m : M)
    (hg : seq[j].1 = ⟨[outFact (m.cls T.sig.equations)], [], [kFact (m.cls T.sig.equations)]⟩) :
    ∃ ks' outs', InvB T seq (j + 1) es pos stored ks' frs outs' := by
  rw [h.state] at hstep
  have hmem := lin_mem hstep (f := outFact (m.cls T.sig.equations)) (by rw [hg]; simp) rfl
  obtain ⟨m', hm', he⟩ : ∃ m' ∈ outs, outFact (m.cls T.sig.equations) = outFact (m'.cls T.sig.equations) := by
    rcases mem_stateList hmem with ⟨p, hp, hpe⟩ | ⟨m', -, he⟩ | ⟨n, -, he⟩ | ⟨m', hm', he⟩
    · exact absurd (by rw [hpe]; rfl) (h.st p hp).2.2.1
    · simp [outFact, kFact] at he
    · simp [outFact, frOf, frFact] at he
    · exact ⟨m', hm', he⟩
  obtain ⟨rest, hrest⟩ := exists_perm_cons hm'
  have hS := state_step hstep (A' := stateList T.sig stored ks frs rest)
    (by rw [hg, he]; simpa [outFact] using stateList_removeOut (stored := stored) (ks := ks) (frs := frs) hrest)
  refine ⟨ks ++ [m'], rest, h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact, outFact])
    (by rw [hg]; simp [frOf, frFact, outFact]) ?_ ?_ ?_⟩
  · rw [hS, hg]
    apply Multiset.ofList_perm
    have he' : kFact (m.cls T.sig.equations) = kFact (m'.cls T.sig.equations) := by
      simp only [outFact, kFact, Fact.mk.injEq] at he ⊢; exact he
    rw [he']
    exact stateList_addK stored ks frs rest m'
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx; exact h.outs _ hm'
  · intro x hx; exact h.outs x (hrest.mem_iff.2 (List.mem_cons_of_mem _ hx))

/-- `[] --> [!K($x)]`: public constants are known. -/
theorem InvB.pubK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2) (p : PV)
    (hg : seq[j].1 = ⟨[], [], [kFact (Msg.cls T.sig.equations (.pub p : M))]⟩) :
    InvB T seq (j + 1) es pos stored (ks ++ [.pub p]) frs outs := by
  rw [h.state] at hstep
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs) (by rw [hg]; simp)
  refine h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact]) (by rw [hg]; simp) ?_ ?_ h.outs
  · rw [hS, hg]; exact Multiset.ofList_perm (stateList_addK stored ks frs outs _)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx
      obtain ⟨q, hq⟩ := pvOf_lit T.sig p
      rw [vl_pub, hq]; exact .lit q

/-- `[] --> [!K(%x)]`: numbers are known, as the public constants are. -/
theorem InvB.natK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2)
    (hnat : T.sig.nat = true) (m : M) (hm : m.IsNat)
    (hg : seq[j].1 = ⟨[], [], [kFact (m.cls T.sig.equations)]⟩) :
    InvB T seq (j + 1) es pos stored (ks ++ [m]) frs outs := by
  rw [h.state] at hstep
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs) (by rw [hg]; simp)
  refine h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact]) (by rw [hg]; simp) ?_ ?_ h.outs
  · rw [hS, hg]; exact Multiset.ofList_perm (stateList_addK stored ks frs outs _)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx
      obtain ⟨n, -, hn⟩ := isNat_iff.1 (isNat_vl (ν := semanticsRen seq) hnat hm)
      rw [hn]; exact .lit (natBytes n)

end Quiet

/-! ## Deduction steps with entries, and function symbols -/

section Deduce

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig) {seq : List (BStep T)} {j : Nat} {es : List Entry} {pos : Nat → Nat}
  {stored : List (Nat × GFact FV PV T.sig.equations)} {ks : List M} {frs : List FV} {outs : List M}
include hs

/-- A `!K` fact of the state is known. -/
theorem InvB.knows_of_mem (h : InvB T seq j es pos stored ks frs outs) {m : M}
    (hm : kFact (m.cls T.sig.equations) ∈ stateList T.sig stored ks frs outs) :
    KnowsL T.sig es (vl T.sig (semanticsRen seq) m) := by
  rcases mem_stateList hm with ⟨p, hp, hpe⟩ | ⟨m', hm', he⟩ | ⟨n, -, he⟩ | ⟨m', -, he⟩
  · exact absurd (by rw [hpe]; rfl) (h.st p hp).2.1
  · have hc : m.cls T.sig.equations = m'.cls T.sig.equations := by
      simp only [kFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he; exact he
    rw [hs.respects (semanticsRen_inj hs seq) hc]
    exact h.ks m' hm'
  · simp [kFact, frOf, frFact] at he
  · simp [kFact, outFact] at he

/-- `[!K(x1), …, !K(xn)] --> [!K(f(x1, …, xn))]`. -/
theorem InvB.appK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2)
    (fs : FunSym) (hfs : fs ∈ T.sig.funs) (hpriv : fs.priv = false)
    (hnd : T.sig.destructors.contains fs.name = false) (ms : List M) (hlen : ms.length = fs.arity)
    (hg : seq[j].1 = ⟨ms.map (fun m => kFact (m.cls T.sig.equations)), [], [kFact (Msg.cls T.sig.equations (.app fs.name ms : M))]⟩) :
    InvB T seq (j + 1) es pos stored (ks ++ [.app fs.name ms]) frs outs := by
  rw [h.state] at hstep
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs)
    (by rw [hg]; simp only [kFact]; rw [List.filter_eq_nil_iff.2 (by simp)]; simp)
  refine h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact, Function.comp_def])
    (by rw [hg]; simp [frOf, frFact, kFact]) ?_ ?_ h.outs
  · rw [hS, hg]; exact Multiset.ofList_perm (stateList_addK stored ks frs outs _)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx
      have hv : vl T.sig (semanticsRen seq) (.app fs.name ms) =
          Tamarin.app T.sig fs.name (ms.map (vl T.sig (semanticsRen seq))) := by
        refine vl_app hs.natsyms ?_
        simp only [Signature.hasSym, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨fs, hfs, rfl, hlen.symm⟩
      rw [hv]
      refine .app fs.name _ ?_ ?_
      · simp only [Signature.canApply, hnd, Bool.not_false, Bool.true_or, Bool.and_true]
        simp only [Signature.isPublic, List.length_map, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true']
        exact ⟨fs, hfs, ⟨rfl, hlen.symm⟩, hpriv⟩
      · intro b hb
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
        refine h.knows_of_mem hs (pers_mem hstep (f := kFact (m.cls T.sig.equations)) ?_ rfl)
        rw [hg]; exact List.mem_map_of_mem hm

/-- `[!K(p1), …, !K(pn)] --> [!K(r)]` for an equation `f(p1, …, pn) = r` of a public
    destructor `f` (D238): the DSL's attacker applies `f` to the values of the premises, as
    the equation rewrites them (`SigOK.destr_reduces`). -/
theorem InvB.destK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2)
    {e : Equation} (he : e ∈ T.sig.rules) {f : String} {ps : List EquationTerm} (hl : e.lhs = .app f ps)
    (hdf : T.sig.destructors.contains f = true) (hpub : T.sig.isPublic f ps.length = true)
    (θ : Nat → M)
    (hg : seq[j].1 = ⟨ps.map (fun p => kFact ((p.inst θ).cls T.sig.equations)), [],
      [kFact ((e.rhs.inst θ).cls T.sig.equations)]⟩) :
    InvB T seq (j + 1) es pos stored (ks ++ [e.rhs.inst θ]) frs outs := by
  rw [h.state] at hstep
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs)
    (by rw [hg]; simp only [kFact]; rw [List.filter_eq_nil_iff.2 (by simp)]; simp)
  refine h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact, Function.comp_def])
    (by rw [hg]; simp [frOf, frFact, kFact]) ?_ ?_ h.outs
  · rw [hS, hg]; exact Multiset.ofList_perm (stateList_addK stored ks frs outs _)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx
      -- the conclusion is `f` applied to the premises, modulo `E`
      have hc : (e.rhs.inst θ).cls T.sig.equations =
          (Msg.cls T.sig.equations (.app f (ps.map (fun p => p.inst θ)) : M)) := by
        have heq := hs.rule_eq he θ
        rw [hl, EquationTerm.inst_app] at heq
        exact (Quotient.sound heq).symm
      rw [hs.respects (semanticsRen_inj hs seq) hc]
      have hv : vl T.sig (semanticsRen seq) (.app f (ps.map (fun p => p.inst θ))) =
          Tamarin.app T.sig f (ps.map (fun p => vl T.sig (semanticsRen seq) (p.inst θ))) := by
        rw [vl_app hs.natsyms (by simpa using hasSym_of_isPublic hpub), List.map_map]; rfl
      rw [hv]
      refine .app f _ ?_ ?_
      · simp only [Signature.canApply, hdf, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          List.length_map]
        exact ⟨hpub, hs.destr_reduces (semanticsRen_inj hs seq) he hl hdf θ⟩
      · intro b hb
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
        refine h.knows_of_mem hs (pers_mem hstep (f := kFact ((p.inst θ).cls T.sig.equations)) ?_ rfl)
        rw [hg]; exact List.mem_map_of_mem hp

/-- `[!K(f(x, y))] --> [!K(x)]`, the rule that takes an element of a sum: the DSL's attacker
    takes the elements of the sum, and applies `f` to those of `x` if there are several
    (`ElemOK.knows`). -/
theorem InvB.elemK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2)
    {f : String} (hf : T.sig.hasElem f = true) (a b : M) (ha : a.Built T.sig) (hb : b.Built T.sig)
    (hg : seq[j].1 = ⟨[kFact (Msg.cls T.sig.equations (.app f [a, b] : M))], [],
      [kFact (a.cls T.sig.equations)]⟩) :
    InvB T seq (j + 1) es pos stored (ks ++ [a]) frs outs := by
  rw [h.state] at hstep
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs)
    (by rw [hg]; simp only [kFact]; rw [List.filter_eq_nil_iff.2 (by simp)]; simp)
  refine h.quiet hj (by rw [hg]) (by rw [hg]; simp [entLen, countFr, kFact])
    (by rw [hg]; simp [frOf, frFact, kFact]) ?_ ?_ h.outs
  · rw [hS, hg]; exact Multiset.ofList_perm (stateList_addK stored ks frs outs _)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.ks x hx
    · simp only [List.mem_singleton] at hx; subst hx
      have hk := h.knows_of_mem hs (pers_mem hstep
        (f := kFact (Msg.cls T.sig.equations (.app f [x, b] : M))) (by rw [hg]; simp) rfl)
      have hU := hs.elem hf
      refine hU.knows (semanticsRen_inj hs seq) ha hb (KnowsL T.sig es) ?_ ?_ hk
      · intro m args y hm hv hy
        simp only [Signature.hasElem, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          List.any_eq_true] at hf
        rcases hf with ⟨hms, rfl⟩ | ⟨s, hsac, rfl, hel⟩
        · exact .elem hms hm hv hy
        · exact .acElem hsac hel hm hv hy
      · intro y z hy hz
        refine .app f [y, z] ?_ ?_
        · simp only [Signature.canApply, List.length_cons, List.length_nil, hU.pub, hU.nodestr,
            Bool.not_false, Bool.true_or, Bool.and_self]
        · intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hy
          · exact hz

/-- No event among new entries keeps `LinearL`. -/
theorem linearL_quiet {es new : List Entry} (h : LinearL es)
    (hq : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? ≠ some (.ev ri)) : LinearL (es ++ new) := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  have old : ∀ (i : Nat) (r : RuleInstance DFact), (es ++ new)[i]? = some (.ev r) → es[i]? = some (.ev r) := by
    intro i r hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rwa [List.getElem?_append_left hl] at hi
    · rw [List.getElem?_append_right hl] at hi; exact absurd hi (hq _ r)
  exact h i₁ i₂ k₁ k₂ hh r₁ r₂ (old _ _ h1) (old _ _ h2) hk1 hk2

/-- `[Fr(~x)] --> [!K(~x)]`: the attacker's random value. -/
theorem InvB.freshK (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2) (k : FV)
    (hg : seq[j].1 = ⟨[frOf T.sig k], [], [kFact (Msg.cls T.sig.equations (.fresh k : M))]⟩) :
    ∃ frs', InvB T seq (j + 1) (es ++ [.rnd 32, .net (freshValue es.length 32)]) pos stored
      (ks ++ [.fresh k]) frs' outs := by
  rw [h.state] at hstep
  have hmem := lin_mem hstep (f := frOf T.sig k) (by rw [hg]; simp) rfl
  have hk : k ∈ frs := by
    rcases mem_stateList hmem with ⟨p, hp, hpe⟩ | ⟨m', -, he⟩ | ⟨n, hn, he⟩ | ⟨m', -, he⟩
    · exact absurd (by rw [hpe]; rfl) (h.st p hp).1
    · simp [kFact, frOf, frFact] at he
    · simp only [frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he
      rw [fresh_cls_inj hs he]; exact hn
    · simp [outFact, frOf, frFact] at he
  obtain ⟨rest, hrest⟩ := exists_perm_cons hk
  have hS := state_step hstep (A' := stateList T.sig stored ks rest outs)
    (by rw [hg]; simpa [frOf, frFact] using stateList_removeFr (stored := stored) (ks := ks) (outs := outs) hrest)
  have hnd : (k :: rest).Nodup := hrest.nodup_iff.1 h.frsNodup
  -- the renaming of `k`
  have hfirst : firstCons seq k = some j :=
    firstCons_eq hj (by rw [hg]; simp) (fun j' hj' => h.frsPending k hk j' hj' _)
  have hidx : frIdx seq j k = 0 := by
    simp [frIdx, List.getElem?_eq_getElem hj, hg, frOf, frFact]
  have hval : vl T.sig (semanticsRen seq) (.fresh k) = freshValue es.length 32 := by
    simp [vl, ren, Term.mapAtoms, mval_fresh, fv, semanticsRen, hfirst, hidx, h.len]
  let new : List Entry := [.rnd 32, .net (freshValue es.length 32)]
  have hq : Quiet new := by
    constructor <;> intro j x hj <;> match j with | 0 | 1 | _ + 2 => simp [new] at hj
  have hold : ∀ {i : Nat} {e : Entry}, es[i]? = some e → (es ++ new)[i]? = some e := fun hi => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
  refine ⟨rest, ⟨?_, .rand es 32 h.reach, linearL_quiet hs h.lin hq.1, ce_quiet h.ce hq, ?_, ?_, ?_, ?_, ?_,
    hnd.of_cons, ?_, ?_, ?_, ?_⟩⟩
  · rw [Lpos_succ seq hj, ← h.len, hg]; simp [entLen, countFr, kFact, frOf, frFact]
  · rw [stateAt_succ _ _ hj, hS, hg]
    exact Multiset.ofList_perm (stateList_addK stored ks rest outs _)
  · rw [liveHandles_quiet h.ce hq]; exact h.live
  · intro p hp
    obtain ⟨h1, h2, h3, d, hd, hr⟩ := h.st p hp
    exact ⟨h1, h2, h3, d, hold hd, hr⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact (h.ks x hx).mono new
    · simp only [List.mem_singleton] at hx; subst hx
      rw [hval]
      exact .sent (i := es.length + 1) (by simp)
  · intro x hx; exact (h.outs x hx).mono new
  · intro n hn
    obtain ⟨j', hj', e⟩ := h.frsFresh n (hrest.mem_iff.2 (List.mem_cons_of_mem _ hn))
    exact ⟨j', by omega, e⟩
  · intro n hn j' hj' hl
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact h.frsPending n (hrest.mem_iff.2 (List.mem_cons_of_mem _ hn)) j' hlt hl
    · obtain rfl : j' = j := by omega
      intro hin
      rw [hg] at hin
      simp only [List.mem_singleton, frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hin
      rw [fresh_cls_inj hs hin] at hn
      exact (List.nodup_cons.1 hnd).1 hn
  · intro n j' hj' hl hin
    rcases Nat.lt_or_ge j' j with hlt | hge
    · obtain ⟨j'', hj'', e⟩ := h.consumed n j' hlt hl hin; exact ⟨j'', by omega, e⟩
    · obtain rfl : j' = j := by omega
      rw [hg] at hin
      simp only [List.mem_singleton, frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at hin
      rw [fresh_cls_inj hs hin]
      obtain ⟨j'', hj'', e⟩ := h.frsFresh k hk
      exact ⟨j'', by omega, e⟩
  · have hc := h.corr.extend_quiet (new := new) (ext := [seq[j]]) hq.1 (by simp [hg])
    rw [← take_succ_eq seq hj] at hc
    exact hc

end Deduce

/-! ## `In`: the attacker sends a message -/

section Isend

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig) {seq : List (BStep T)} {j : Nat} {es : List Entry} {pos : Nat → Nat}
  {stored : List (Nat × GFact FV PV T.sig.equations)} {ks : List M} {frs : List FV} {outs : List M}

/-- New events without linear handles keep `LinearL`. -/
theorem linearL_nolin {es new : List Entry} (h : LinearL es)
    (hq : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) → ri.linear = []) :
    LinearL (es ++ new) := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  have old : ∀ (i : Nat) (r : RuleInstance DFact) (k : Nat), (es ++ new)[i]? = some (.ev r) → r.linear[k]? = some hh →
      es[i]? = some (.ev r) := by
    intro i r k hi hk
    rcases Nat.lt_or_ge i es.length with hl | hl
    · rwa [List.getElem?_append_left hl] at hi
    · rw [List.getElem?_append_right hl] at hi; rw [hq _ r hi] at hk; simp at hk
  exact h i₁ i₂ k₁ k₂ hh r₁ r₂ (old _ _ _ h1 hk1) (old _ _ _ h2 hk2) hk1 hk2

theorem ce_nolin {es new : List Entry} (h : ConsumesEarlier es)
    (hq : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) → ri.linear = []) :
    ConsumesEarlier (es ++ new) := by
  intro i ri hi hh hm
  rcases Nat.lt_or_ge i es.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi; exact h i ri hi hh hm
  · rw [List.getElem?_append_right hl] at hi; rw [hq _ ri hi] at hm; simp at hm

include hs

/-- `[!K(x)] --[K(x)]-> [In(x)]`: `isend`. -/
theorem InvB.isend (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2) (m : M)
    (hmb : m.Built T.sig)
    (hg : seq[j].1 = ⟨[kFact (m.cls T.sig.equations)], [⟨"K", false, [m.cls T.sig.equations]⟩],
      [⟨"In", false, [m.cls T.sig.equations]⟩]⟩) :
    ∃ pos', InvB T seq (j + 1)
      (es ++ [.ev (isendInst (vl T.sig (semanticsRen seq) m)), .st (.In (vl T.sig (semanticsRen seq) m))]) pos'
      (stored ++ [(es.length + 1, ⟨"In", false, [m.cls T.sig.equations]⟩)]) ks frs outs := by
  classical
  rw [h.state] at hstep
  have hk : KnowsL T.sig es (vl T.sig (semanticsRen seq) m) :=
    h.knows_of_mem hs (pers_mem hstep (f := kFact (m.cls T.sig.equations)) (by rw [hg]; simp) rfl)
  let b := vl T.sig (semanticsRen seq) m
  let new : List Entry := [.ev (isendInst b), .st (.In b)]
  have hS := state_step hstep (A' := stateList T.sig stored ks frs outs) (by rw [hg]; simp [kFact])
  have hnolin : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) → ri.linear = [] := by
    intro j ri hj
    match j with
    | 0 => simp [new] at hj; subst hj; rfl
    | 1 => simp [new] at hj
    | j + 2 => simp [new] at hj
  have hnc : ∀ hh, ¬ ConsumedBy new hh := by
    rintro hh ⟨j, ri, hj, hm⟩; rw [hnolin j ri hj] at hm; simp at hm
  have hlive : liveHandles (es ++ new) = liveHandles es ++ [es.length + 1] := by
    rw [liveHandles_append es new h.ce (fun hh hcb => absurd hcb (hnc hh))]
    have e1 : (liveHandles es).filter (fun hh => decide (¬ ConsumedBy new hh)) = liveHandles es :=
      List.filter_eq_self.2 (fun hh _ => by simp [hnc hh])
    have e2 : ((List.range new.length).filter (fun j => decide (∃ f, new[j]? = some (Entry.st f)))) = [1] := by
      simp [new, List.range_succ]
    rw [e1, e2]; rfl
  have hold : ∀ {i : Nat} {e : Entry}, es[i]? = some e → (es ++ new)[i]? = some e := fun hi => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
  have hc := h.corr.extend_event (new := new) (ext := [seq[j]]) 0 (isendInst b) (by simp [new])
    (by
      intro j ri hj hne
      match j with
      | 0 => exact absurd rfl hj
      | 1 => simp [new] at hne
      | j + 2 => simp [new] at hne)
    0 (by simp) (by intro k hk hne; simp at hk; omega)
    (by
      intro f
      simp only [List.getElem_cons_zero, hg, isendInst, List.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false, exists_eq_left, ActRel]
      constructor
      · rintro rfl; exact ⟨rfl, rfl, _, rfl, m, hmb, rfl, rfl⟩
      · rintro ⟨hname, hpers, c', hargs, hv⟩
        have : c' = m.cls T.sig.equations := VRel.unique_left hs (semanticsRen_inj hs seq) hv ⟨m, hmb, rfl, rfl⟩
        cases f; simp only at hname hpers hargs; subst hname hpers hargs this; rfl)
    (by
      intro a ha
      simp [isendInst] at ha; subst ha
      exact ⟨⟨"K", false, [m.cls T.sig.equations]⟩, rfl, rfl, _, rfl, m, hmb, rfl, rfl⟩)
    (by intro u hu; simp [isendInst] at hu)
  rw [← take_succ_eq seq hj] at hc
  refine ⟨_, ⟨?_, .isend es b hk h.reach, linearL_nolin h.lin hnolin, ce_nolin h.ce hnolin, ?_, ?_, ?_,
    ?_, ?_, h.frsNodup, ?_, ?_, ?_, hc⟩⟩
  · rw [Lpos_succ seq hj, ← h.len, hg]; simp [entLen, countFr, kFact, new]
  · rw [stateAt_succ _ _ hj, hS, hg]
    exact Multiset.ofList_perm (stateList_addStored stored ks frs outs [(es.length + 1, ⟨"In", false, [m.cls T.sig.equations]⟩)])
  · rw [hlive, List.map_append]; exact h.live.append_right _
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨h1, h2, h3, d, hd, hr⟩ := h.st p hp
      exact ⟨h1, h2, h3, d, hold hd, hr⟩
    · simp only [List.mem_singleton] at hp; subst hp
      refine ⟨by simp, by simp, by simp, .In b, by simp [b], rfl, rfl, _, rfl, m, hmb, rfl, rfl⟩
  · intro x hx; exact (h.ks x hx).mono new
  · intro x hx; exact (h.outs x hx).mono new
  · intro n hn; obtain ⟨j', hj', e⟩ := h.frsFresh n hn; exact ⟨j', by omega, e⟩
  · intro n hn j' hj' hl
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact h.frsPending n hn j' hlt hl
    · obtain rfl : j' = j := by omega
      rw [hg]; simp [frOf, frFact, kFact]
  · intro n j' hj' hl hin
    rcases Nat.lt_or_ge j' j with hlt | hge
    · obtain ⟨j'', hj'', e⟩ := h.consumed n j' hlt hl hin; exact ⟨j'', by omega, e⟩
    · obtain rfl : j' = j := by omega
      rw [hg] at hin; simp [frOf, frFact, kFact] at hin

end Isend

/-! ## Instances of the theory's rules: values -/

section RuleVals

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

variable {T : Theory} (hs : SigOK T.sig) {ru : Rule} (hok : RuleOK T.sig ru) {θ : GSubst FV PV}
  (hθs : θ.RespectsSorts T.sig)
  {ν : FV → FV} (hν : Inj ν) {env : Var → Bytes} (henv : ∀ v ∈ ru.allVarsS, env v = vl T.sig ν (θ v))
include hs hok hθs henv

/-- The value of a term of the rule is the value of its instance. -/
theorem val_env {f : Fact TheoryTerm} (hf : f ∈ ru.premises ∨ f ∈ ru.conclusions ∨ f ∈ ru.actions) {t : TheoryTerm}
    (ht : t ∈ f.args) : t.ev T.sig env = vl T.sig ν (t.inst θ) := by
  rw [Term.ev_congr _ (fun x => vl T.sig ν (θ x)) t (fun x hx => henv x (mem_allVars hf ht x hx)),
    Term.vl_inst hs.natsyms θ t (hok.declared hf ht) (fun x _ hsx => by simpa only [hsx, InDomain] using hθs x)]

/-- A premise of the DSL's step and the book's premise correspond. -/
theorem prem_rel (p : Fact TheoryTerm) (hp : p ∈ ru.premises) :
    FactRel T.sig ν (Fact.inst T.sig.equations θ p) (Rule.premE T.sig env p).fact := by
  have hv := fun (t : TheoryTerm) (ht : t ∈ p.args) => val_env hs hok hθs henv (.inl hp) ht
  simp only [Rule.premE]
  split
  · next hin =>
    obtain ⟨hpers, hlen⟩ := hok.inP p hp hin
    match ha : p.args, hlen with
    | [t], _ =>
      simp only [Prem.fact, FactRel, Fact.inst, ha, hin, hpers, List.map_cons, List.map_nil,
        List.headD_cons, true_and]
      exact ⟨_, rfl, t.inst θ, hok.inst_built hs.natsyms hθs (.inl hp) (by rw [ha]; simp), rfl,
        (hv t (by rw [ha]; simp)).symm⟩
  · next hin =>
    split <;>
    · simp only [Prem.fact, FactRel, Fact.inst, Rule.factE_map]
      refine ⟨hin, trivial, trivial, ListRel.of_get (by simp) ?_⟩
      intro i h1 h2
      simp only [List.getElem_map]
      exact ⟨_, hok.inst_built hs.natsyms hθs (.inl hp) (List.getElem_mem _), rfl, (hv _ (List.getElem_mem _)).symm⟩

/-- A stored conclusion of the DSL's step and the book's conclusion correspond. -/
theorem conc_rel (c : Fact TheoryTerm) (hc : c ∈ ru.conclusions) :
    FactRel T.sig ν (Fact.inst T.sig.equations θ c) (.user (Rule.factE T.sig env c)) := by
  have hv := fun (t : TheoryTerm) (ht : t ∈ c.args) => val_env hs hok hθs henv (.inr (.inl hc)) ht
  simp only [FactRel, Fact.inst, Rule.factE_map]
  refine ⟨(hok.concsRes c hc).1, trivial, trivial, ListRel.of_get (by simp) ?_⟩
  intro i h1 h2
  simp only [List.getElem_map]
  exact ⟨_, hok.inst_built hs.natsyms hθs (.inr (.inl hc)) (List.getElem_mem _), rfl, (hv _ (List.getElem_mem _)).symm⟩

include hs hν

/-- The actions of the DSL's step and of the book's instance correspond. -/
theorem acts_rel' (ps : List (Prem DFact)) (hs' : List Nat) :
    let inst := mkInstance ru.name (ru.actions.map (Rule.factE T.sig env)) ps hs'
    (∀ f, f ∈ (ru.inst T.sig.equations θ).actions ↔ ∃ a ∈ inst.actions, ActRel T.sig ν a f) ∧
    (∀ a ∈ inst.actions, ∃ f, ActRel T.sig ν a f) ∧
    (∀ (u : DFact), LAction.user u ∈ inst.actions → u.name ≠ "K") := by
  intro inst
  have hval := fun (a : Fact TheoryTerm) (ha : a ∈ ru.actions) (t : TheoryTerm) (ht : t ∈ a.args) =>
    val_env hs hok hθs henv (.inr (.inr ha)) ht
  have hrel : ∀ a₀ ∈ ru.actions, ActRel T.sig ν
      (.user (Rule.factE T.sig env a₀)) (Fact.inst T.sig.equations θ a₀) := by
    intro a₀ ha₀
    simp only [ActRel, Fact.inst, Rule.factE_map]
    refine ⟨trivial, trivial, ListRel.of_get (by simp) fun i h1 h2 => ?_⟩
    simp only [List.getElem_map]
    exact ⟨_, hok.inst_built hs.natsyms hθs (.inr (.inr ha₀)) (List.getElem_mem _), rfl,
      (hval a₀ ha₀ _ (List.getElem_mem _)).symm⟩
  have hacts : inst.actions = ru.actions.map (fun a => LAction.user (Rule.factE T.sig env a)) := by
    simp [inst, mkInstance]
  refine ⟨fun f => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hf
    simp only [Rule.inst, List.mem_map] at hf
    obtain ⟨a₀, ha₀, rfl⟩ := hf
    exact ⟨_, by rw [hacts]; exact List.mem_map_of_mem ha₀, hrel a₀ ha₀⟩
  · rintro ⟨a, ha, hr⟩
    rw [hacts] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    simp only [ActRel, Rule.factE_map] at hr
    obtain ⟨hname, hpers, hargs⟩ := hr
    have hf : f = Fact.inst T.sig.equations θ a₀ := by
      cases f with
      | mk name pers args =>
        simp only at hname hpers hargs
        simp only [Fact.inst, Fact.mk.injEq]
        refine ⟨hname, hpers, ?_⟩
        have hlen := hargs.length_eq
        simp only [List.length_map] at hlen
        apply List.ext_getElem (by simpa using hlen)
        intro i h1 h2
        obtain ⟨m, hmb, hcm, hm⟩ := hargs.get i h1 (by simpa using h2)
        simp only [List.getElem_map] at hm ⊢
        rw [hcm]
        apply (vl_eq_iff hs hν hmb (hok.inst_built hs.natsyms hθs (.inr (.inr ha₀)) (List.getElem_mem _))).1
        rw [hm, hval a₀ ha₀ _ (List.getElem_mem _)]
    rw [hf]
    simp only [Rule.inst]
    exact List.mem_map_of_mem ha₀
  · intro a ha
    rw [hacts] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
    exact ⟨_, hrel a₀ ha₀⟩
  · intro u hu
    rw [hacts] at hu
    obtain ⟨a₀, ha₀, he⟩ := List.mem_map.1 hu
    simp only [LAction.user.injEq] at he
    subst he
    exact hok.acts a₀ ha₀

end RuleVals

/-! ## Instances of the theory's rules: lists -/

section RuleLists

variable {α : Type}

open Classical in
theorem sub_of_sublist {L L' A : List α} (hs : L.Sublist L') (h : (Multiset.ofList L').Sub (Multiset.ofList A)) :
    (Multiset.ofList L).Sub (Multiset.ofList A) := by
  intro a
  have := h a
  simp only [Multiset.ofList_apply] at this ⊢
  exact Nat.le_trans (hs.count_le a) this

open Classical in
theorem sub_of_sub_append {L B C : List α} (h : (Multiset.ofList L).Sub (Multiset.ofList (B ++ C)))
    (hC : ∀ x ∈ L, x ∉ C) : (Multiset.ofList L).Sub (Multiset.ofList B) := by
  intro a
  have := h a
  simp only [Multiset.ofList_apply, List.count_append] at this ⊢
  by_cases ha : a ∈ L
  · rw [List.count_eq_zero.2 (hC a ha)] at this; omega
  · rw [List.count_eq_zero.2 ha]; omega

open Classical in
theorem ofList_le_one {B F C : List α} {x : α} (hB : x ∉ B) (hC : x ∉ C) (hF : F.Nodup) :
    Multiset.ofList (B ++ F ++ C) x ≤ 1 := by
  simp only [Multiset.ofList_apply, List.count_append, List.count_eq_zero.2 hB, List.count_eq_zero.2 hC,
    hF.count]
  split <;> omega

/-- A list without duplicates, split into a part without duplicates and the rest. -/
theorem perm_split' {H C : List α} (hH : H.Nodup) (hC : C.Nodup) (hsub : ∀ h ∈ C, h ∈ H) :
    ∃ R, H.Perm (C ++ R) ∧ ∀ x, x ∈ R ↔ x ∈ H ∧ x ∉ C := by
  classical
  refine ⟨H.filter (fun h => !C.contains h), ?_, fun x => by simp [List.mem_filter]⟩
  apply (List.perm_ext_iff_of_nodup hH ?_).2
  · intro h
    simp only [List.mem_append, List.mem_filter, List.contains_iff_mem, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · intro hh
      by_cases hc : h ∈ C
      · exact .inl hc
      · exact .inr ⟨hh, by simpa using hc⟩
    · rintro (hc | ⟨hh, -⟩)
      · exact hsub h hc
      · exact hh
  · refine List.nodup_append.2 ⟨hC, hH.filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp [List.mem_filter, ha] at hb

theorem length_filter_add (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  have := (List.filter_append_perm p l).length_eq
  simpa using this

/-- The handles of the linear premises, read off two ways. -/
theorem zip_filter_fst {β γ : Type} (f : β → γ) (p : γ → Bool) :
    ∀ (l : List β) (hs : List Nat),
      ((hs.zip (l.map f)).filter (fun q => p q.2)).map Prod.fst =
        ((l.zip hs).filter (fun q => p (f q.1))).map Prod.snd
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l, h :: hs => by
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    split <;> simp [zip_filter_fst f p l hs]

end RuleLists

/-! ## Instances of the theory's rules: facts and entries -/

section RuleFacts

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- The `Fr` premises of a rule: `Fr(v)` for its fresh variables, in order. -/
theorem frPrems_eq {sig : Signature} {ru : Rule} (hok : RuleOK sig ru) :
    ru.premises.filter (fun f => decide (f.name = "Fr")) =
      ru.frVars.map (fun v => (⟨"Fr", false, [.var v]⟩ : Fact TheoryTerm)) := by
  have hshape : ∀ l : List (Fact TheoryTerm), (∀ f ∈ l, f.name = "Fr" →
      f.persistent = false ∧ ∃ v, f.args = [.var v] ∧ v.sort ≠ .pub) →
      (l.filter (fun f => decide (f.name = "Fr"))) =
        (l.filterMap fun f => if f.name = "Fr" then (match f.args with | [.var v] => some v | _ => none)
          else none).map (fun v => (⟨"Fr", false, [.var v]⟩ : Fact TheoryTerm)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons f l ih =>
      have ih' := ih (fun g hg => hl g (by simp [hg]))
      by_cases hn : f.name = "Fr"
      · obtain ⟨hp, v, hv, -⟩ := hl f (by simp) hn
        simp only [List.filter_cons, hn, decide_true, ↓reduceIte, List.filterMap_cons, hv, ih',
          List.map_cons, List.cons.injEq, and_true]
        cases f; simp_all
      · simp [List.filter_cons, hn, ih']
  exact hshape ru.premises (fun f hf hn => by
    obtain ⟨h1, v, h2, h3, -⟩ := hok.fr f hf hn; exact ⟨h1, v, h2, h3⟩)

/-- The `Fr` facts of a rule's instance. -/
theorem frFacts_inst {T : Theory} {ru : Rule} (hok : RuleOK T.sig ru) (θ : GSubst FV PV) :
    (ru.inst T.sig.equations θ).premises.filter (fun f => f.name == "Fr") =
      ru.frVars.map (fun v => frFact ((θ v).cls T.sig.equations)) := by
  simp only [Rule.inst, List.filter_map]
  have : ru.premises.filter ((fun f => f.name == "Fr") ∘ Fact.inst T.sig.equations θ) =
      ru.premises.filter (fun f => decide (f.name = "Fr")) :=
    List.filter_congr (fun f _ => by by_cases hn : f.name = "Fr" <;> simp [Fact.inst, hn])
  rw [this, frPrems_eq hok, List.map_map]
  apply List.map_congr_left
  intro v _
  simp [Fact.inst, Term.inst_var, frFact]

/-- The `Out` conclusions of a rule's instance. -/
theorem outConcs_inst' {T : Theory} {ru : Rule} (hok : RuleOK T.sig ru) (θ : GSubst FV PV) :
    (ru.conclusions.filter (fun f => decide (f.name = "Out"))).map (Fact.inst T.sig.equations θ) =
      ((ru.conclusions.filter (fun f => decide (f.name = "Out"))).map
        (fun f => (f.args.headD (.pub "")).inst θ)).map (fun u => outFact (u.cls T.sig.equations)) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro f hf
  obtain ⟨hf, hn⟩ := List.mem_filter.1 hf
  have hn : f.name = "Out" := by simpa using hn
  obtain ⟨hp, hlen⟩ := hok.outC f hf hn
  simp only [Function.comp, Fact.inst, outFact, hn, hp]
  match ha : f.args, hlen with
  | [t], _ => simp

theorem stateList_removeFrs {sig : Signature} {stored : List (Nat × GFact FV PV sig.equations)} {ks : List M}
    {frs F rest : List FV} {outs : List M} (h : frs.Perm (F ++ rest)) :
    (stateList sig stored ks frs outs).Perm (F.map (frOf sig) ++ stateList sig stored ks rest outs) := by
  refine (stateList_congr (List.Perm.refl _) (List.Perm.refl _) h (List.Perm.refl _)).trans ?_
  have e : ∀ (X F Y : List (GFact FV PV sig.equations)), (X ++ F ++ Y).Perm (F ++ (X ++ Y)) := by
    intro X F Y
    exact (List.perm_append_comm (l₁ := X) (l₂ := F)).append_right Y |>.trans (by rw [List.append_assoc])
  have := e (List.map Prod.snd stored ++ List.map (fun m => kFact (m.cls sig.equations)) ks) (F.map (frOf sig))
    (rest.map (frOf sig) ++ outs.map (fun m => outFact (m.cls sig.equations)))
  simp only [stateList, List.map_append, List.append_assoc] at this ⊢
  exact this

theorem zip_filter_snd {β : Type} (p : β → Bool) : ∀ (hs : List Nat) (l : List β), hs.length = l.length →
    ((hs.zip l).filter (fun q => p q.2)).map Prod.snd = l.filter p
  | [], [], _ => rfl
  | h :: hs, a :: l, e => by
    simp only [List.zip_cons_cons, List.filter_cons]
    split <;> simp [zip_filter_snd p hs l (by simpa using e)]

/-- A new event whose linear handles are distinct and live keeps `LinearL`. -/
theorem linearL_event {es new : List Entry} (h : LinearL es) (j₀ : Nat) (ri₀ : RuleInstance DFact)
    (hev : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) → j = j₀ ∧ ri = ri₀)
    (hnd : ri₀.linear.Nodup) (hlive : ∀ hh ∈ ri₀.linear, ¬ Consumed es hh) : LinearL (es ++ new) := by
  intro i₁ i₂ k₁ k₂ hh r₁ r₂ h1 h2 hk1 hk2
  have cases : ∀ (i : Nat) (r : RuleInstance DFact), (es ++ new)[i]? = some (.ev r) →
      (i < es.length ∧ es[i]? = some (.ev r)) ∨ (i = es.length + j₀ ∧ r = ri₀) := by
    intro i r hi
    rcases Nat.lt_or_ge i es.length with hl | hl
    · exact .inl ⟨hl, by rwa [List.getElem?_append_left hl] at hi⟩
    · rw [List.getElem?_append_right hl] at hi
      obtain ⟨e1, e2⟩ := hev _ r hi
      exact .inr ⟨by omega, e2⟩
  rcases cases i₁ r₁ h1 with ⟨-, h1'⟩ | ⟨rfl, rfl⟩ <;> rcases cases i₂ r₂ h2 with ⟨-, h2'⟩ | ⟨rfl, rfl⟩
  · exact h i₁ i₂ k₁ k₂ hh r₁ r₂ h1' h2' hk1 hk2
  · exact absurd ⟨i₁, r₁, h1', List.mem_of_getElem? hk1⟩ (hlive hh (List.mem_of_getElem? hk2))
  · exact absurd ⟨i₂, r₂, h2', List.mem_of_getElem? hk2⟩ (hlive hh (List.mem_of_getElem? hk1))
  · refine ⟨rfl, ?_⟩
    obtain ⟨hk1', e1⟩ := List.getElem?_eq_some_iff.1 hk1
    obtain ⟨hk2', e2⟩ := List.getElem?_eq_some_iff.1 hk2
    exact (List.Nodup.getElem_inj hnd).1 (e1.trans e2.symm)

theorem ce_event {es new : List Entry} (h : ConsumesEarlier es) (j₀ : Nat) (ri₀ : RuleInstance DFact)
    (hev : ∀ (j : Nat) (ri : RuleInstance DFact), new[j]? = some (.ev ri) → j = j₀ ∧ ri = ri₀)
    (hold : ∀ hh ∈ ri₀.linear, hh < es.length) : ConsumesEarlier (es ++ new) := by
  intro i ri hi hh hm
  rcases Nat.lt_or_ge i es.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi; exact h i ri hi hh hm
  · rw [List.getElem?_append_right hl] at hi
    obtain ⟨-, rfl⟩ := hev _ ri hi
    have := hold hh hm; omega

theorem okEntries_net_mem {k : Nat} {inst : RuleInstance DFact} {concs : List DFact} {outs : List Bytes}
    {b : Bytes} (hb : b ∈ outs) : ∃ j : Nat, (okEntries k inst concs outs)[j]? = some (.net b) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  refine ⟨k + 1 + concs.length + i, ?_⟩
  rw [okEntries_getElem?, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp [show k + 1 + concs.length + i - (k + 1 + concs.length) = i by omega, List.getElem?_eq_getElem hi]

end RuleFacts

/-! ## Instances of the theory's rules: the step -/

section RuleStep

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig) {seq : List (BStep T)} {j : Nat} {es : List Entry} {pos : Nat → Nat}
  {stored : List (Nat × GFact FV PV T.sig.equations)} {ks : List M} {frs : List FV} {outs : List M}
include hs

/-- **An instance of a rule of the theory**: the DSL's rule step, with the handles of the
    consumed facts. -/
theorem InvB.rule (h : InvB T seq j es pos stored ks frs outs) (hj : j < seq.length)
    (hstep : Steps T.sig T.protocolAndDeductionRules (stateAt Multiset.empty seq j) seq[j].1 seq[j].2)
    {ru : Rule} (hru : ru ∈ T.rules) (hok : RuleOK T.sig ru)
    {θ : GSubst FV PV} (hsort : θ.RespectsSorts T.sig)
    (hg : seq[j].1 = ru.inst T.sig.equations θ) :
    ∃ es' pos' stored' frs' outs', InvB T seq (j + 1) es' pos' stored' ks frs' outs' := by
  classical
  rw [h.state] at hstep
  have hstepg := hstep
  rw [hg] at hstepg
  let ν := semanticsRen seq
  have hν : Inj ν := semanticsRen_inj hs seq
  let n := es.length
  let k := ru.frVars.length
  let g := ru.inst T.sig.equations θ
  let A := stateList T.sig stored ks frs outs
  -- (1) the `Fr` premises are fresh values that wait for this step
  have hFr : ∀ v ∈ ru.frVars, ∃ nn ∈ frs, (θ v).cls T.sig.equations = Msg.cls T.sig.equations (.fresh nn : M) := by
    intro v hv
    have hmem : frFact ((θ v).cls T.sig.equations) ∈ g.premises := by
      have : frFact ((θ v).cls T.sig.equations) ∈ g.premises.filter (fun f => f.name == "Fr") := by
        rw [frFacts_inst hok]; exact List.mem_map_of_mem hv
      exact (List.mem_filter.1 this).1
    have hA := lin_mem hstepg hmem rfl
    rcases mem_stateList hA with ⟨p, hp, hpe⟩ | ⟨m', -, he⟩ | ⟨nn, hnn, he⟩ | ⟨m', -, he⟩
    · exact absurd (by rw [hpe]; rfl) (h.st p hp).1
    · simp [kFact, frFact] at he
    · refine ⟨nn, hnn, ?_⟩
      simp only [frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he; exact he
    · simp [outFact, frFact] at he
  let nm : Var → FV := fun v => if hv : v ∈ ru.frVars then (hFr v hv).choose else 0
  have hnm : ∀ v ∈ ru.frVars, nm v ∈ frs ∧ (θ v).cls T.sig.equations = Msg.cls T.sig.equations (.fresh (nm v) : M) := by
    intro v hv; simp only [nm, dif_pos hv]; exact (hFr v hv).choose_spec
  have hfrl : g.premises.filter (fun f => f.name == "Fr") = (ru.frVars.map nm).map (frOf T.sig) := by
    rw [frFacts_inst hok, List.map_map]
    apply List.map_congr_left
    intro v hv
    simp [frOf, frFact, (hnm v hv).2]
  -- (2) they are distinct
  have hfrpers : ∀ f ∈ g.premises, f.name = "Fr" → f.persistent = false := by
    intro f hf hn
    have : f ∈ g.premises.filter (fun f => f.name == "Fr") := List.mem_filter.2 ⟨hf, by simp [hn]⟩
    rw [hfrl] at this
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 this
    rfl
  have hfrsub : (g.premises.filter (fun f => f.name == "Fr")).Sublist (g.premises.filter (fun f => !f.persistent)) := by
    have e : g.premises.filter (fun f => f.name == "Fr") = (g.premises.filter (fun f => !f.persistent)).filter (fun f => f.name == "Fr") := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro f hf
      by_cases hn : f.name = "Fr"
      · simp [hn, hfrpers f hf hn]
      · simp [hn]
    rw [e]; exact List.filter_sublist
  have hfrnd : ((ru.frVars.map nm).map (frOf T.sig)).Nodup := by
    rw [← hfrl]
    apply nodup_of_sub (A := A) (sub_of_sublist hfrsub hstepg.2.2.1)
    intro x hx
    rw [hfrl] at hx
    obtain ⟨nn, -, rfl⟩ := List.mem_map.1 hx
    have hb : frOf T.sig nn ∉ List.map Prod.snd stored ++ List.map (fun m => kFact (m.cls T.sig.equations)) ks := by
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hm
        exact (h.st p hp).1 (by rw [hpe]; rfl)
      · obtain ⟨m', -, he⟩ := List.mem_map.1 hm; simp [kFact, frOf, frFact] at he
    have hc : frOf T.sig nn ∉ List.map (fun m => outFact (m.cls T.sig.equations)) outs := by
      intro hm; obtain ⟨m', -, he⟩ := List.mem_map.1 hm; simp [outFact, frOf, frFact] at he
    have hF : (frs.map (frOf T.sig)).Nodup := by
      refine List.Pairwise.map _ (fun a b hab e => hab ?_) h.frsNodup
      simp only [frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at e
      exact fresh_cls_inj hs e
    exact ofList_le_one hb hc hF
  have hnmnd : (ru.frVars.map nm).Nodup :=
    List.Pairwise.of_map (frOf T.sig) (fun a b hab e => hab (by rw [e])) hfrnd
  have hfvnd : ru.frVars.Nodup :=
    List.Pairwise.of_map nm (fun a b hab e => hab (by rw [e])) hnmnd
  -- (3) the renaming of the fresh values of this step
  have hren : ∀ (i : Nat) (hi : i < k), ν (nm ru.frVars[i]) = freshName (n + i) 32 := by
    intro i hi
    have hv : ru.frVars[i] ∈ ru.frVars := List.getElem_mem hi
    have hin : frOf T.sig (nm ru.frVars[i]) ∈ seq[j].1.premises := by
      have : frOf T.sig (nm ru.frVars[i]) ∈ g.premises.filter (fun f => f.name == "Fr") := by
        rw [hfrl]; exact List.mem_map_of_mem (List.mem_map_of_mem hv)
      rw [hg]; exact (List.mem_filter.1 this).1
    have hfirst : firstCons seq (nm ru.frVars[i]) = some j :=
      firstCons_eq hj hin (fun j' hj' => h.frsPending _ (hnm _ hv).1 j' hj' _)
    have hidx : frIdx seq j (nm ru.frVars[i]) = i := by
      simp only [frIdx, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      have e : seq[j].1.premises.filter (fun f => f.name == "Fr") = (ru.frVars.map nm).map (frOf T.sig) := by
        rw [hg]; exact hfrl
      rw [e]
      have := List.Nodup.idxOf_getElem hfrnd i (by simpa using hi)
      simpa using this
    simp only [ν, semanticsRen, hfirst, hidx]
    rw [← h.len]
  -- (4) the DSL's values of the rule's variables
  let σ : Var → Bytes := fun v => vl T.sig ν (θ v)
  let env := ru.env σ (freshVec n k)
  have henv : ∀ v ∈ ru.allVarsS, env v = vl T.sig ν (θ v) := by
    intro v _
    cases hi : ru.frVars.idxOf? v with
    | some i =>
      obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.1 hi
      simp only [env, Rule.env, hi, dif_pos hlt]
      rw [freshVec_get]
      have hv : v ∈ ru.frVars := by rw [← heq]; exact List.getElem_mem hlt
      rw [hs.respects hν (hnm v hv).2]
      have := hren i hlt
      rw [heq] at this
      simp [vl, ren, Term.mapAtoms, mval_fresh, fv, this]
    | none =>
      simp only [env, Rule.env, hi]
      rfl
  have hwf : ru.wf T.sig σ := by
    refine ⟨hfvnd, fun v hv => ?_⟩
    cases hsv : v.sort with
    | nat =>
      show isNat (vl T.sig ν (θ v)) = true
      exact isNat_vl (hok.var_nat (List.mem_filter.1 hv).1 hsv) (by simpa only [hsv, InDomain] using hsort v)
    | pub =>
      obtain ⟨p, hp⟩ := (show InDomain T.sig .pub (θ v) from hsv ▸ hsort v)
      show isPubOf T.sig (vl T.sig ν (θ v)) = true
      rw [hp, vl_pub]; exact isPubOf_pvOf T.sig p
    | fresh =>
      obtain ⟨f, hf⟩ := (show InDomain T.sig .fresh (θ v) from hsv ▸ hsort v)
      simp [σ, hf, vl, ren, Term.mapAtoms, mval_fresh, fv, isFresh, freshValue, BytesView.view?_pack]
    | msg => exact isNormal_mval hs.natsyms ((hsort v).built (by simp [hsv])).ren
  -- (5) the handles of the other premises
  let PI := (nonFr ru).map (Fact.inst T.sig.equations θ)
  let lin : GFact FV PV T.sig.equations → Bool := fun f => !f.persistent
  have hPIsub : (PI.filter lin).Sublist (g.premises.filter lin) := by
    simp only [PI, g, Rule.inst, nonFr]
    exact ((List.filter_sublist).map _).filter _
  have hPInames : ∀ x ∈ PI, x.name ≠ "Fr" ∧ x.name ≠ "K" ∧ x.name ≠ "Out" := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hp, hn⟩ := List.mem_filter.1 hp
    have hn : p.name ≠ "Fr" := by simpa using hn
    exact ⟨hn, (hok.premsRes p hp).2, (hok.premsRes p hp).1⟩
  have eA : stateList T.sig stored ks frs outs = stored.map Prod.snd ++
      (ks.map (fun m => kFact (m.cls T.sig.equations)) ++ frs.map (frOf T.sig) ++
        outs.map (fun m => outFact (m.cls T.sig.equations))) := by
    simp [stateList, List.append_assoc]
  have hsub : (Multiset.ofList (PI.filter lin)).Sub (Multiset.ofList (stored.map Prod.snd)) := by
    have h1 := sub_of_sublist hPIsub hstepg.2.2.1
    rw [eA] at h1
    refine sub_of_sub_append h1 ?_
    intro x hx hC
    obtain ⟨hn1, hn2, hn3⟩ := hPInames x (List.mem_filter.1 hx).1
    simp only [List.mem_append, List.mem_map] at hC
    rcases hC with (⟨m', -, rfl⟩ | ⟨nn, -, rfl⟩) | ⟨m', -, rfl⟩
    · exact hn2 rfl
    · exact hn1 rfl
    · exact hn3 rfl
  have hPIl : ∀ y ∈ PI, y ∈ g.premises := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact List.mem_map_of_mem (List.mem_filter.1 hp).1
  have hpers : ∀ y ∈ PI, lin y = false → y ∈ stored.map Prod.snd := by
    intro y hy hly
    have hA := pers_mem hstepg (hPIl y hy) (by simpa [lin] using hly)
    obtain ⟨hn1, hn2, hn3⟩ := hPInames y hy
    rcases mem_stateList hA with ⟨p, hp, hpe⟩ | ⟨m', -, rfl⟩ | ⟨nn, -, rfl⟩ | ⟨m', -, rfl⟩
    · exact List.mem_map.2 ⟨p, hp, hpe⟩
    · exact absurd rfl hn2
    · exact absurd rfl hn1
    · exact absurd rfl hn3
  obtain ⟨hs', R, hlen', hmem', hperm'⟩ := choose_handles lin PI stored hsub hpers
  let Q := (hs'.zip PI).filter (fun q => lin q.2)
  -- (6) the premises check
  have hPIlen : PI.length = (nonFr ru).length := by simp [PI]
  have hlenPs : hs'.length = (stepPs T.sig ru σ n).length := by simp [stepPs, hlen', PI]
  have hchk : checkOK (es ++ List.replicate k (Entry.rnd 32)) ((stepPs T.sig ru σ n).zip hs') = true := by
    simp only [checkOK, List.all_eq_true]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.length_zip, Nat.lt_min] at hi
    simp only [List.getElem_zip, beq_iff_eq]
    have hiPI : i < PI.length := by rw [hPIlen]; simpa [stepPs] using hi.1
    obtain ⟨-, -, -, d, hd, hrel⟩ := h.st _ (hmem' i hi.2 hiPI)
    have hlt : hs'[i] < es.length := (List.getElem?_eq_some_iff.1 hd).1
    rw [List.getElem?_append_left hlt, hd]
    simp only [Option.bind_some, Entry.st?, Option.some.injEq]
    have hi' : i < (nonFr ru).length := by omega
    have hp : (nonFr ru)[i] ∈ ru.premises := (List.mem_filter.1 (List.getElem_mem hi')).1
    have h2 := prem_rel hs hok hsort henv _ hp
    have hPIi : PI[i] = Fact.inst T.sig.equations θ ((nonFr ru)[i]) := by simp [PI]
    rw [hPIi] at hrel
    have e : (stepPs T.sig ru σ n)[i] = Rule.premE T.sig env ((nonFr ru)[i]) := by simp [stepPs, env]; rfl
    rw [e]
    exact FactRel.unique hs hν hrel h2
  -- (7) the DSL's step
  have hreach : ReachableL T (es ++ stepEntries (ru.model T.sig) σ hs' es) := .rule es ru hru σ hs' hwf h.reach
  rw [stepEntries_model, if_pos ⟨hlenPs, hchk⟩] at hreach
  let inst := stepInst T.sig ru σ n hs'
  let concsD := stepConcs T.sig ru σ n
  let outsD := stepOuts T.sig ru σ n
  let new := okEntries k inst concsD outsD
  have hinstlin : inst.linear = Q.map Prod.fst := by
    rw [stepInst_linear hs hok hwf es hs', zip_filter_fst (Fact.inst T.sig.equations θ) lin (nonFr ru) hs']
    congr 1
    apply List.filter_congr
    intro q hq
    have hq1 : q.1 ∈ ru.premises := (List.mem_filter.1 (List.of_mem_zip hq).1).1
    rw [prem_isLinear hs hok hwf n q.1 hq1]
    simp [lin, Fact.inst]
  -- (8) the consumed handles
  have hstnd : (stored.map Prod.fst).Nodup := h.live.nodup_iff.2 (nodup_liveHandles es)
  have hQR : (Q.map Prod.fst ++ R.map Prod.fst).Nodup := by
    rw [← List.map_append]; exact (hperm'.map Prod.fst).nodup_iff.1 hstnd
  have hQnd : (Q.map Prod.fst).Nodup := (List.nodup_append.1 hQR).1
  have hQdisj : ∀ a ∈ Q.map Prod.fst, a ∉ R.map Prod.fst := fun a ha hb =>
    (List.nodup_append.1 hQR).2.2 a ha a hb rfl
  have hQdisj' : ∀ a ∈ R.map Prod.fst, a ∉ Q.map Prod.fst := fun a ha hb => hQdisj a hb ha
  have hQlive : ∀ hh ∈ Q.map Prod.fst, hh ∈ liveHandles es := by
    intro hh hm
    have : hh ∈ stored.map Prod.fst := (hperm'.map Prod.fst).mem_iff.2 (by rw [List.map_append]; exact List.mem_append_left _ hm)
    exact h.live.mem_iff.1 this
  have hQold : ∀ hh ∈ Q.map Prod.fst, hh < n := by
    intro hh hm
    obtain ⟨f, hf⟩ := (mem_liveHandles.1 (hQlive hh hm)).1
    exact (List.getElem?_eq_some_iff.1 hf).1
  have hQsnd : Q.map Prod.snd = PI.filter lin := zip_filter_snd lin hs' PI hlen'
  have hev : ∀ (j' : Nat) (ri : RuleInstance DFact), new[j']? = some (.ev ri) → j' = k ∧ ri = inst :=
    fun j' ri hj' => (okEntries_ev j' ri).1 hj'
  -- (9) the fresh values that remain
  let frNames := ru.frVars.map nm
  obtain ⟨frsRest, hfrperm, hfrmem⟩ := perm_split' h.frsNodup hnmnd (by
    intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact (hnm v hv).1)
  have hfrRestnd : frsRest.Nodup := (List.nodup_append.1 (hfrperm.nodup_iff.1 h.frsNodup)).2.1
  have hgFr : ∀ nn, frOf T.sig nn ∈ g.premises → nn ∈ frNames := by
    intro nn hin
    have : frOf T.sig nn ∈ g.premises.filter (fun f => f.name == "Fr") := List.mem_filter.2 ⟨hin, by simp [frOf, frFact]⟩
    rw [hfrl] at this
    obtain ⟨nn', hnn', he⟩ := List.mem_map.1 this
    simp only [frOf, frFact, Fact.mk.injEq, List.cons.injEq, and_true, true_and] at he
    rw [← fresh_cls_inj hs he]; exact hnn'
  -- (10) the state after the step
  have hglin : (g.premises.filter lin).Perm (frNames.map (frOf T.sig) ++ PI.filter lin) := by
    refine (List.filter_append_perm (fun f => f.name == "Fr") (g.premises.filter lin)).symm.trans (List.Perm.of_eq ?_)
    congr 1
    · rw [← hfrl, List.filter_filter]
      apply List.filter_congr
      intro f hf
      by_cases hn : f.name = "Fr"
      · simp [hn, lin, hfrpers f hf hn]
      · simp [hn]
    · simp only [g, PI, Rule.inst, nonFr, List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro f _
      simp only [Function.comp, lin, Fact.inst]
      by_cases hn : f.name = "Fr" <;> simp [hn, Bool.and_comm]
  let A' := stateList T.sig R ks frsRest outs
  have hA : A.Perm (g.premises.filter lin ++ A') := by
    refine (stateList_removeStored hperm').trans ?_
    refine (List.Perm.append_left _ (stateList_removeFrs hfrperm)).trans ?_
    rw [hQsnd, ← List.append_assoc]
    exact (List.perm_append_comm.append_right _).trans (hglin.symm.append_right _)
  have hS0 := state_step hstepg hA
  let nonOutI := (ru.conclusions.filter (fun f => decide (f.name ≠ "Out"))).map (Fact.inst T.sig.equations θ)
  let outMsgs := (ru.conclusions.filter (fun f => decide (f.name = "Out"))).map
    (fun f => (f.args.headD (.pub "")).inst θ)
  let newPairs := (nonOutI.zipIdx (n + k + 1)).map Prod.swap
  have hnewsnd : newPairs.map Prod.snd = nonOutI := by
    simp only [newPairs, List.map_map]
    exact List.zipIdx_map_fst _ _
  have hgr : g.conclusions.Perm (nonOutI ++ outMsgs.map (fun u => outFact (u.cls T.sig.equations))) := by
    rw [← outConcs_inst' hok θ]
    simp only [g, Rule.inst, nonOutI]
    rw [← List.map_append]
    apply List.Perm.map
    refine (List.filter_append_perm (fun f => decide (f.name ≠ "Out")) ru.conclusions).symm.trans
      (List.Perm.of_eq ?_)
    congr 1
    apply List.filter_congr
    intro f _
    simp
  have hS : seq[j].2 = Multiset.ofList (stateList T.sig (R ++ newPairs) ks frsRest (outs ++ outMsgs)) := by
    rw [hS0]
    apply Multiset.ofList_perm
    refine (List.Perm.append_left _ hgr).trans ?_
    rw [← hnewsnd, ← List.append_assoc, ← stateList_addOuts]
    exact (stateList_addStored R ks frsRest outs newPairs).append_right _
  -- (11) the live handles after the step
  have hconcsLen : concsD.length = nonOutI.length := by simp [concsD, stepConcs, nonOutI]
  have hnewH : (newPairs.map Prod.fst).Perm
      (((List.range new.length).filter (fun j => decide (∃ f, new[j]? = some (Entry.st f)))).map (n + ·)) := by
    have e1 : newPairs.map Prod.fst = List.range' (n + k + 1) nonOutI.length := by
      simp only [newPairs, List.map_map]
      exact List.zipIdx_map_snd _ _
    rw [e1]
    apply (List.perm_ext_iff_of_nodup (List.nodup_range' (step := 1) (by omega)) ?_).2
    · intro x
      simp only [List.mem_range', List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hi' : i < concsD.length := by rw [hconcsLen]; exact hi
        refine ⟨k + 1 + i, ⟨?_, ⟨.user (concsD[i]'hi'), okEntries_st i hi'⟩⟩, by omega⟩
        simp only [new, okEntries_length]; omega
      · rintro ⟨j', ⟨hj', f, hf⟩, rfl⟩
        rw [okEntries_getElem?] at hf
        split at hf
        · simp at hf
        · split at hf
          · simp at hf
          · split at hf
            · exact ⟨j' - (k + 1), by omega, by omega⟩
            · cases hc : outsD[j' - (k + 1 + concsD.length)]? <;> simp [hc] at hf
    · exact (List.Pairwise.filter _ List.nodup_range).map _ (fun a b hab e => hab (by omega))
  have hlive : ((R ++ newPairs).map Prod.fst).Perm (liveHandles (es ++ new)) := by
    have hcb : ∀ hh, ConsumedBy new hh ↔ hh ∈ inst.linear := consumedBy_ok
    rw [liveHandles_append es new h.ce (fun hh hc => hQold hh (by rw [← hinstlin]; exact (hcb hh).1 hc)),
      List.map_append]
    refine List.Perm.append ?_ hnewH
    have h1 : (liveHandles es).Perm (Q.map Prod.fst ++ R.map Prod.fst) := by
      rw [← List.map_append]; exact h.live.symm.trans (hperm'.map Prod.fst)
    refine List.Perm.trans ?_ (h1.filter _).symm
    rw [List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2]
    · simp
    · intro a ha
      simp only [decide_eq_true_eq, hcb, hinstlin]
      exact hQdisj' a ha
    · intro a ha
      simp only [decide_eq_true_eq, hcb, hinstlin, Classical.not_not]
      exact ha
  -- (12) the stored facts after the step
  have hold : ∀ {i : Nat} {e : Entry}, es[i]? = some e → (es ++ new)[i]? = some e := fun hi => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]; exact hi
  have hst : ∀ p ∈ R ++ newPairs, p.2.name ≠ "Fr" ∧ p.2.name ≠ "K" ∧ p.2.name ≠ "Out" ∧
      ∃ d, (es ++ new)[p.1]? = some (.st d) ∧ FactRel T.sig ν p.2 d := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨h1, h2, h3, d, hd, hr⟩ := h.st p (hperm'.mem_iff.2 (List.mem_append_right _ hp))
      exact ⟨h1, h2, h3, d, hold hd, hr⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hlo, hhi, hq2⟩ := List.mem_zipIdx hq
      let i := q.2 - (n + k + 1)
      have hi : i < nonOutI.length := by omega
      have hic : i < (ru.conclusions.filter (fun f => decide (f.name ≠ "Out"))).length := by simpa [nonOutI] using hi
      let c := (ru.conclusions.filter (fun f => decide (f.name ≠ "Out")))[i]
      have hc : c ∈ ru.conclusions := (List.mem_filter.1 (List.getElem_mem hic)).1
      have hcn : c.name ≠ "Out" := by
        have := (List.mem_filter.1 (List.getElem_mem hic)).2
        simpa [c] using this
      have hq2' : q.1 = Fact.inst T.sig.equations θ c := by rw [hq2]; simp [nonOutI, c, i]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [hq2']
      refine ⟨hok.concsFr c hc, (hok.concsRes c hc).2, hcn, .user (Rule.factE T.sig env c), ?_, conc_rel hs hok hsort henv c hc⟩
      have hi' : i < concsD.length := by rw [hconcsLen]; exact hi
      rw [List.getElem?_append_right (by omega), show q.2 - es.length = k + 1 + i by simp only [i, n]; omega,
        okEntries_st i hi']
      simp [concsD, stepConcs, c, env]
      rfl
  -- (13) the outputs are sent
  have houts : ∀ m ∈ outs ++ outMsgs, KnowsL T.sig (es ++ new) (vl T.sig ν m) := by
    intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact (h.outs m hm).mono new
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hm
      obtain ⟨hf, hn⟩ := List.mem_filter.1 hf
      have hn : f.name = "Out" := by simpa using hn
      obtain ⟨-, hl1⟩ := hok.outC f hf hn
      have hval : (f.args.headD (.pub "")).ev T.sig env = vl T.sig ν ((f.args.headD (.pub "")).inst θ) := by
        match ha : f.args, hl1 with
        | [t], _ =>
          simp only [List.headD_cons]
          exact val_env hs hok hsort henv (.inr (.inl hf)) (by rw [ha]; simp)
      have hmem : vl T.sig ν ((f.args.headD (.pub "")).inst θ) ∈ outsD := by
        rw [← hval]
        simp only [outsD, stepOuts]
        exact List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hf, by simp [hn]⟩, rfl⟩
      obtain ⟨j', hj'⟩ := okEntries_net_mem (k := k) (inst := inst) (concs := concsD) hmem
      exact .sent (i := es.length + j') (by rw [List.getElem?_append_right (by omega)]; simpa using hj')
  -- (14) the lengths
  have hlen : (es ++ new).length = Lpos seq (j + 1) := by
    rw [Lpos_succ seq hj, ← h.len, hg]
    have hr1 : (g.conclusions.any fun f => f.name == "Fr") = false := by
      simp only [g, Rule.inst, List.any_map, List.any_eq_false, Function.comp, Fact.inst]
      intro f hf; simp [hok.concsFr f hf]
    have hr2 : (g.conclusions.any fun f => f.name == "K") = false := by
      simp only [g, Rule.inst, List.any_map, List.any_eq_false, Function.comp, Fact.inst]
      intro f hf; simp [(hok.concsRes f hf).2]
    have ha2 : (g.actions.any fun f => f.name == "K") = false := by
      simp only [g, Rule.inst, List.any_map, List.any_eq_false, Function.comp, Fact.inst]
      intro f hf; simp [hok.acts f hf]
    have hcf : countFr g.premises = k := by
      simp only [countFr, List.countP_eq_length_filter, hfrl, List.length_map, k]
    have hsplit := length_filter_add (fun f => decide (f.name ≠ "Out")) ru.conclusions
    have e2 : (ru.conclusions.filter (fun x => !decide (x.name ≠ "Out"))) = ru.conclusions.filter (fun f => decide (f.name = "Out")) :=
      List.filter_congr (fun f _ => by simp)
    rw [e2] at hsplit
    have hent : entLen g = k + 1 + ru.conclusions.length := by
      simp only [entLen, hr1, hr2, ha2, hcf, Bool.false_eq_true, ↓reduceIte]
      simp [g, Rule.inst]
    rw [show entLen (Rule.inst T.sig.equations θ ru) = entLen g from rfl, hent]
    simp only [List.length_append, new, okEntries_length, concsD, outsD, stepConcs, stepOuts, List.length_map]
    omega
  -- (15) the trace
  have hr := acts_rel' hs hok hsort hν henv (stepPs T.sig ru σ n) hs'
  have hc := h.corr.extend_event (new := new) (ext := [seq[j]]) k inst ((okEntries_ev k inst).2 ⟨rfl, rfl⟩)
    (fun j' ri hj' hne => hj' ((okEntries_ev j' ri).1 hne).1) 0 (by simp)
    (by intro k' hk' hne; simp at hk'; omega)
    (by intro f; simp only [List.getElem_cons_zero, hg]; exact hr.1 f) hr.2.1 hr.2.2
  rw [← take_succ_eq seq hj] at hc
  refine ⟨es ++ new, _, R ++ newPairs, frsRest, outs ++ outMsgs, ⟨hlen, hreach,
    linearL_event h.lin k inst hev (by rw [hinstlin]; exact hQnd)
      (fun hh hm => (mem_liveHandles.1 (hQlive hh (by rw [← hinstlin]; exact hm))).2),
    ce_event h.ce k inst hev (fun hh hm => hQold hh (by rw [← hinstlin]; exact hm)),
    by rw [stateAt_succ _ _ hj, hS], hlive, hst, fun m hm => (h.ks m hm).mono new, houts, hfrRestnd,
    ?_, ?_, ?_, hc⟩⟩
  · intro nn hnn
    obtain ⟨j', hj', e⟩ := h.frsFresh nn ((hfrmem nn).1 hnn).1
    exact ⟨j', by omega, e⟩
  · intro nn hnn j' hj' hl
    rcases Nat.lt_or_ge j' j with hlt | hge
    · exact h.frsPending nn ((hfrmem nn).1 hnn).1 j' hlt hl
    · obtain rfl : j' = j := by omega
      intro hin
      rw [hg] at hin
      exact ((hfrmem nn).1 hnn).2 (hgFr nn hin)
  · intro nn j' hj' hl hin
    rcases Nat.lt_or_ge j' j with hlt | hge
    · obtain ⟨j'', hj'', e⟩ := h.consumed nn j' hlt hl hin; exact ⟨j'', by omega, e⟩
    · obtain rfl : j' = j := by omega
      rw [hg] at hin
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (hgFr nn hin)
      obtain ⟨j'', hj'', e⟩ := h.frsFresh _ (hnm v hv).1
      exact ⟨j'', by omega, e⟩

end RuleStep

/-! ## The simulation -/

section Sim

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {T : Theory} (hs : SigOK T.sig)
include hs

/-- **The invariant along a semantics execution.** -/
theorem InvB.of_chain (hrules : ∀ ru ∈ T.rules, RuleOK T.sig ru)
    {seq : List (BStep T)}
    (hchain : followsSteps T.sig T.protocolAndDeductionRules Multiset.empty seq) (hE3 : freshValuesUnique seq) :
    ∀ j, j ≤ seq.length → ∃ es pos stored ks frs outs, InvB T seq j es pos stored ks frs outs := by
  intro j
  induction j with
  | zero => intro _; exact ⟨_, _, _, _, _, _, InvB.nil T seq⟩
  | succ j ih =>
    intro hj
    obtain ⟨es, pos, stored, ks, frs, outs, h⟩ := ih (by omega)
    have hj' : j < seq.length := by omega
    have hstep := chain_at hchain j hj'
    rcases isGroundInstance_cases hstep.1 with ⟨k, hg⟩ | ⟨m, hg⟩ | ⟨m, hmb, hg⟩ | ⟨k, hg⟩ | ⟨p, hg⟩ |
        ⟨fs, hfs, hpriv, hnd, ms, hlen, hg⟩ | ⟨e, he, f, ps, hl, hdf, hpub, θ, hg⟩ |
        ⟨f, hf, a, b, ha, hb, hg⟩ | ⟨hnat, m, hm, hg⟩ | ⟨ru, hru, θ, hsort, hg⟩
    · exact ⟨_, _, _, _, _, _, h.fresh hj' hE3 hstep k hg⟩
    · obtain ⟨ks', outs', h'⟩ := h.out hj' hstep m hg
      exact ⟨_, _, _, _, _, _, h'⟩
    · obtain ⟨pos', h'⟩ := h.isend hs hj' hstep m hmb hg
      exact ⟨_, _, _, _, _, _, h'⟩
    · obtain ⟨frs', h'⟩ := h.freshK hs hj' hstep k hg
      exact ⟨_, _, _, _, _, _, h'⟩
    · exact ⟨_, _, _, _, _, _, h.pubK hj' hstep p hg⟩
    · exact ⟨_, _, _, _, _, _, h.appK hs hj' hstep fs hfs hpriv hnd ms hlen hg⟩
    · exact ⟨_, _, _, _, _, _, h.destK hs hj' hstep he hl hdf hpub θ hg⟩
    · exact ⟨_, _, _, _, _, _, h.elemK hs hj' hstep hf a b ha hb hg⟩
    · exact ⟨_, _, _, _, _, _, h.natK hj' hstep hnat m hm hg⟩
    · obtain ⟨es', pos', stored', frs', outs', h'⟩ :=
        h.rule hs hj' hstep hru (hrules ru hru) hsort hg
      exact ⟨_, _, _, _, _, _, h'⟩

/-- **From semantics traces to the DSL's traces** (design document §15.5, item 4): every trace
    of the semantics corresponds, under an injective renaming of fresh values, to a list of
    entries of the DSL's model with `Linear`. -/
theorem fromSemantics (hrules : ∀ ru ∈ T.rules, RuleOK T.sig ru)
    {tr : Trace FV PV T.sig.equations} (htr : IsTrace T.sig T.protocolAndDeductionRules tr) :
    ∃ (es : List Entry) (pos : Nat → Nat) (ν : FV → FV), Inj ν ∧ ReachableL T es ∧ LinearL es ∧
      CorrAt T.sig ν es tr pos := by
  obtain ⟨ex, ⟨hinit, hchain, hE3⟩, rfl⟩ := htr
  change ex.init = Multiset.empty at hinit
  rw [hinit] at hchain
  obtain ⟨es, pos, stored, ks, frs, outs, h⟩ := InvB.of_chain hs hrules hchain hE3 ex.seq.length (Nat.le_refl _)
  refine ⟨es, pos, semanticsRen ex.seq, semanticsRen_inj hs ex.seq, h.reach, h.lin, ?_⟩
  have hc := h.corr
  rw [List.take_length] at hc
  exact hc

end Sim

end TamarinDyLean
