import TamarinShared.ProtocolProofs.FiniteRows

namespace Tamarin.Semantics.FiniteRows

structure Fixture where
  tag : String
  initial : List Row
  rows : List Row
  deriving DecidableEq

variable {F P : Type} [PubConst P] {E : List Equation}

def Row.atRun (r : Row) (run : C F P E) : GFact F P E :=
  ⟨r.name, r.persistent, run :: r.args.map lit⟩

def Fixture.Realized (c : Fixture) (tr : Trace F P E) (run : C F P E) : Prop :=
  ∀ row ∈ c.initial, ∃ t, tr.actionOccursAt (Row.atRun row run) t

def uniform (v : Var) (fs : List (Fact TheoryTerm)) : Bool :=
  fs.all fun p => p.args.head? == some (.var v)

def passive (tracked : List String) (r : Rule) : Bool :=
  (r.conclusions ++ r.actions).all fun p => !tracked.contains p.name

def initializes (v : Var) (r : Rule) (c : Fixture) : Bool :=
  uniform v (r.conclusions ++ r.actions) &&
    c.initial == r.actions.filterMap (output · []) &&
    (r.conclusions ++ r.actions).all (goodOutput c.rows [])

def ordinary (tracked : List String) (v : Var) (r : Rule) : Bool :=
  !r.premises.isEmpty &&
    uniform v (r.premises ++ (r.conclusions ++ r.actions)) &&
    r.premises.all (fun p => tracked.contains p.name && p.args.tail.all flat)

def Covered (fixtures : List Fixture) (tr : Trace F P E) (run : C F P E) (f : GFact F P E) : Prop :=
  ∃ c ∈ fixtures, c.Realized tr run ∧ Represented c.rows run f

theorem uniform_head (θ : GSubst F P) {v fs} (h : uniform v fs = true)
    {p} (hp : p ∈ fs) : (p.inst E θ).args.head? = some ((θ v).cls E) := by
  have raw := eq_of_beq (List.all_eq_true.mp h p hp)
  change (p.args.map _).head? = _
  rw [List.head?_map, raw]
  rfl

theorem initialize_coverage (θ : GSubst F P) (fixtures : List Fixture) {c : Fixture}
    (member : c ∈ fixtures) (v : Var) {r : Rule} (checked : initializes v r c = true)
    {tr : Trace F P E} (seen : ∀ a ∈ (r.inst E θ).actions, ∃ t, tr.actionOccursAt a t)
    {p} (pIn : p ∈ r.conclusions ++ r.actions) {run : C F P E}
    (head : (p.inst E θ).args.head? = some run) : Covered fixtures tr run (p.inst E θ) := by
  simp only [initializes, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨heads, initial⟩, checked⟩ := checked
  obtain rfl := Option.some.inj ((uniform_head θ heads pIn).symm.trans head)
  have empty : Agrees θ E [] := by simp [Agrees]
  refine ⟨c, member, ?_, ?_⟩
  · intro row hs
    rw [initial] at hs
    obtain ⟨a, ha, out⟩ := List.mem_filterMap.mp hs
    have same := output_sound empty out (uniform_head θ heads (List.mem_append_right _ ha))
    rw [show Row.atRun row _ = _ from same.symm]
    exact seen _ (List.mem_map_of_mem ha)
  · have good := List.all_eq_true.mp checked p pIn
    cases out : output p [] with
    | none => simp [goodOutput, out] at good
    | some row => exact ⟨row, by simpa [goodOutput, out] using good,
        output_sound empty out (uniform_head θ heads pIn)⟩

theorem ordinary_coverage (θ : GSubst F P) (fixtures : List Fixture)
    (inj : ∀ a b, lit (F := F) (P := P) (E := E) a = lit b → a = b)
    {tracked : List String} {v : Var} {r : Rule} (normal : ordinary tracked v r = true)
    (closure : ∀ c ∈ fixtures, closed c.rows r = true) {tr : Trace F P E}
    (unique : ∀ run, ∀ c ∈ fixtures, ∀ d ∈ fixtures, c.Realized tr run → d.Realized tr run → c = d)
    (pre : ∀ p ∈ r.premises, p.name ∈ tracked → ∀ run, (p.inst E θ).args.head? = some run →
      Covered fixtures tr run (p.inst E θ))
    {p} (pIn : p ∈ r.conclusions ++ r.actions) {run : C F P E}
    (head : (p.inst E θ).args.head? = some run) : Covered fixtures tr run (p.inst E θ) := by
  simp only [ordinary, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at normal
  obtain ⟨⟨nonempty, heads⟩, checks⟩ := normal
  obtain rfl := Option.some.inj ((uniform_head θ heads (List.mem_append_right _ pIn)).symm.trans head)
  have inputs : ∀ t ∈ r.premises, Covered fixtures tr ((θ v).cls E) (t.inst E θ) := by
    intro t ht
    apply pre t ht (List.contains_iff_mem.mp (checks t ht).1)
    exact uniform_head θ heads (List.mem_append_left _ ht)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp nonempty)
  obtain ⟨c, member, init, _⟩ := inputs a ha
  refine ⟨c, member, init, closed_sound inj θ (closure c member) (fun t ht => List.all_eq_true.mpr (checks t ht).2) ?_ p pIn head⟩
  intro t ht
  obtain ⟨d, dmember, dinit, row⟩ := inputs t ht
  obtain rfl := unique _ c member d dmember init dinit
  exact row

/-- All observed rows in a run belong to the same realized fixture. Other runs
and message-deduction steps may be arbitrarily interleaved. -/
theorem coverage {T : Theory} (fixtures : List Fixture) (tracked : List String) (initVar runVar : Var)
    (inj : ∀ a b, lit (F := F) (P := P) (E := T.sig.equations) a = lit b → a = b)
    (classify : (T.protocolAndDeductionRules ++ [freshRule]).all (fun r =>
      passive tracked r || fixtures.any (initializes initVar r) || ordinary tracked runVar r) = true)
    (closure : ∀ c ∈ fixtures, ∀ r ∈ T.protocolAndDeductionRules ++ [freshRule],
      ordinary tracked runVar r = true → closed c.rows r = true)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (unique : ∀ run, ∀ c ∈ fixtures, ∀ d ∈ fixtures, c.Realized tr run → d.Realized tr run → c = d)
    {f : GFact F P T.sig.equations} {time : Rat} (seen : tr.actionOccursAt f time)
    (trackedFact : f.name ∈ tracked) {run : C F P T.sig.equations} (head : f.args.head? = some run) :
    Covered fixtures tr run f := by
  let I := fun g : GFact F P T.sig.equations =>
    g.name ∈ tracked → ∀ x, g.args.head? = some x → Covered fixtures tr x g
  apply Theory.action_invariant valid I I _ seen trackedFact run head
  rintro _ ⟨r, hr, θ, _, rfl⟩ observed pre
  have outputs : ∀ p ∈ r.conclusions ++ r.actions, I (p.inst _ θ) := by
    intro p hp name x first
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp classify r hr) with base | dyn
    · rcases Bool.or_eq_true_iff.mp base with quiet | init
      · have := List.all_eq_true.mp quiet p hp
        exact (show ¬ p.name ∈ tracked by simpa using this) name |>.elim
      · obtain ⟨c, hc, hinit⟩ := List.any_eq_true.mp init
        exact initialize_coverage θ fixtures hc initVar hinit observed hp first
    · exact ordinary_coverage θ fixtures inj dyn (fun c hc => closure c hc r hr dyn) unique
        (fun a ha => pre _ (List.mem_map_of_mem ha)) hp first
  constructor
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact outputs p (List.mem_append_left _ hp)
  · intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact outputs p (List.mem_append_right _ hp)

end Tamarin.Semantics.FiniteRows
