import TamarinShared.ProtocolProofs.ExposureTerms
import TamarinShared.ProtocolProofs.FiringInduction
import TamarinShared.ProtocolProofs.FiringFresh

namespace Tamarin.Semantics.Exposure

abbrev Columns := List (String × List Nat)

def select {α : Type} (cols : Columns) (f : Fact α) : List α :=
  ((cols.lookup f.name).getD []).filterMap (fun i => f.args[i]?)

theorem select_inst {F P : Type} [PubConst P] {E : List Equation} (cols : Columns) (p : Fact TheoryTerm) (σ : GSubst F P) :
    select cols (p.inst E σ) = (select cols p).map (fun x => (x.inst σ).cls E) := by
  simp [select,Fact.inst,List.map_filterMap,List.getElem?_map,Function.comp_def]

def Safe {tag : Nat} {E : List Equation} (ok : (model tag).Respects E) (cols : Columns) (f : GFact FV PV E) : Prop :=
  ∀ x ∈ select cols f, (model tag).onClass ok x = clear

def inputs (cols : Columns) (r : Rule) : List Var :=
  (r.premises.flatMap (select cols)).flatMap (fun t => (encode t).recoverable)

def independent (src : String) (r : Rule) (v : Var) : Bool :=
  v.sort == .fresh && r.premises.contains ⟨"Fr",false,[.var v]⟩ && r.actions.all (·.name != src)

def checkedUsing (cols : Columns) (extra : Rule → Var → Bool) (r : Rule) : Bool :=
  let allowed := fun v : Var =>
    v.sort == .pub || v.sort == .nat || (inputs cols r).contains v || extra r v
  (r.conclusions ++ r.actions).all (fun p => (select cols p).all (fun t => (encode t).needs.all allowed))

abbrev checked (cols : Columns) (src : String) := checkedUsing cols (independent src)

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem independent_clear_at {t r σ} (fire : FiringAt T tr t r σ) {tag : Nat}
    {f : GFact FV PV T.sig.equations} {u : Rat}
    (locate : ⟨"Fr",false,[Msg.cls T.sig.equations (.fresh tag)]⟩ ∈ (r.inst T.sig.equations σ).premises → u = t)
    (seen : tr.actionOccursAt f u) {v : Var} (eligible : independent f.name r v = true) :
    env tag σ v = clear := by
  simp only [independent,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at eligible
  obtain ⟨⟨sort,has⟩,absent⟩ := eligible
  have domain := fire.sorted v
  rw [sort] at domain
  obtain ⟨n,value⟩ := domain
  have different : n ≠ tag := by
    rintro rfl
    have prem : (⟨"Fr",false,[Msg.cls _ (.fresh n)]⟩ : GFact FV PV T.sig.equations) ∈ (r.inst _ σ).premises := by
      have actual := List.mem_map_of_mem (f := Fact.inst T.sig.equations σ) has
      simpa only [Rule.inst,Fact.inst,List.map_cons,List.map_nil,Term.inst_var,value] using actual
    have same := locate prem
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp (fire.actionsAt (same ▸ seen))
    exact bne_iff_ne.mp (List.all_eq_true.mp absent p hp) (congrArg Fact.name equal)
  unfold env
  rw [value]
  funext path
  exact decide_eq_false different

theorem independent_clear_of_consumption {t r σ} (fire : FiringAt T tr t r σ) {tag : Nat}
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {f : GFact FV PV T.sig.equations}
    (consumes : ∀ {g}, IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g →
      f ∈ g.actions → ⟨"Fr",false,[Msg.cls _ (.fresh tag)]⟩ ∈ g.premises)
    {u : Rat} (seen : tr.actionOccursAt f u) {v : Var} (eligible : independent f.name r v = true) :
    env tag σ v = clear :=
  independent_clear_at fire (fun prem => fire.timeOfObservedConsumption clean prem consumes seen) seen eligible

theorem independent_clear {t r σ} (fire : FiringAt T tr t r σ) {tag : Nat}
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    {f : GFact FV PV T.sig.equations} {k : Nat}
    (alloc : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument f.name k) = true)
    (key : f.args[k]? = some (Msg.cls _ (.fresh tag)))
    {u : Rat} (seen : tr.actionOccursAt f u) {v : Var} (eligible : independent f.name r v = true) :
    env tag σ v = clear :=
  independent_clear_of_consumption fire clean
    (fun inst act => consumes_fresh_argument inst act k alloc key) seen eligible

variable {tag : Nat}

theorem clear_of_input {t r σ} (fire : FiringAt T tr t r σ)
    (ok : (model tag).Respects T.sig.equations) (cols : Columns)
    (pre : ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ)) {v} (h : v ∈ inputs cols r) :
    env tag σ v = clear := by
  obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
  have good := pre p hp
  have mem := List.mem_map_of_mem (f := fun x : TheoryTerm => (x.inst σ).cls T.sig.equations) ha
  rw [← select_inst] at mem
  have eq := good _ mem
  exact (encode a).clear_recoverable _ ((encode_sound tag σ a).trans eq) _ hv

private theorem nat_clear (tag : Nat) {m : Msg FV PV} (nat : m.IsNat) : (model tag).eval m = clear := by
  cases nat <;> rfl

theorem preservesUsing {t r σ} (fire : FiringAt T tr t r σ) (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (extra : Rule → Var → Bool) (check : checkedUsing cols extra r = true)
    (fresh : ∀ v, extra r v = true → env tag σ v = clear)
    (pre : ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Safe ok cols (p.inst _ σ) := by
  intro x hx
  rw [select_inst] at hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  change (model tag).eval (a.inst σ) = clear
  rw [← encode_sound]
  apply Expr.clear_of_needs
  intro v hv
  have localCheck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check p hp) a ha) v hv
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at localCheck
  rcases localCheck with ((pub | nat) | held) | new
  · have dom := fire.sorted v
    rw [pub] at dom
    obtain ⟨_,eq⟩ := dom
    unfold env
    rw [eq]
    rfl
  · have dom := fire.sorted v
    rw [nat] at dom
    exact nat_clear _ dom
  · exact clear_of_input fire ok cols pre held
  · exact fresh _ new

theorem preserves {t r σ} (fire : FiringAt T tr t r σ) (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (src : String) (check : checked cols src r = true)
    (fresh : ∀ v, independent src r v = true → env tag σ v = clear)
    (pre : ∀ p ∈ r.premises, Safe ok cols (p.inst _ σ))
    (p : Fact TheoryTerm) (hp : p ∈ r.conclusions ++ r.actions) : Safe ok cols (p.inst _ σ) :=
  preservesUsing fire ok cols (independent src) check fresh pre p hp

theorem clear_of_separate_fresh {t r σ} (fire : FiringAt T tr t r σ) (v : Var)
    (sort : v.sort = .fresh) (tag : Nat)
    (separate : Msg.cls T.sig.equations (σ v) ≠ Msg.cls T.sig.equations (.fresh tag)) : env tag σ v = clear := by
  have domain := fire.sorted v
  rw [sort] at domain
  obtain ⟨n,value⟩ := domain
  have ne : n ≠ tag := fun h => separate (by rw [value,h])
  unfold env
  rw [value]
  funext path
  exact decide_eq_false ne

/-- Inspect the knowledge or local state required by a firing, including
deduction rules whose inputs have no corresponding action in the trace. -/
theorem safePremiseUsing {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (extra : Rule → Var → Bool)
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    (extraClear : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ v, extra r v = true → env tag σ v = clear)
    {t r σ} (fire : FiringAt T tr t r σ) (p : Fact TheoryTerm) (hp : p ∈ r.premises) :
    Safe ok cols (p.inst _ σ) := by
  obtain ⟨_,_,safe⟩ := fire.premise_invariant (fun _ => Safe ok cols) (by
    intro t r ρ fired hr ih c hc
    exact preservesUsing fired ok cols _ (List.all_eq_true.mp allRules _ hr)
      (extraClear fired hr)
      (fun p hp => (ih p hp).choose_spec.2) c (List.mem_append_left _ hc)) p hp
  exact safe

/-- A trace action cannot expose the fresh name of the source event through
any column whose local rule preservation check succeeds. -/
theorem safeActionUsing {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    (extra : Rule → Var → Bool) {observed : GFact FV PV T.sig.equations} {t : Rat}
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    (extraClear : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ v, extra r v = true → env tag σ v = clear)
    (seen : tr.actionOccursAt observed t) : Safe ok cols observed := by
  obtain ⟨ep,he,σ,fire,rfl⟩ := T.firing_of_action valid seen
  have member : ep.1 ∈ T.protocolAndDeductionRules ++ [freshRule] ∧ ep.2 ∈ ep.1.actions := by
    obtain ⟨r,hr,pairMem⟩ := List.mem_flatMap.mp he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp pairMem
    exact ⟨hr,(List.mem_filter.mp hp).1⟩
  apply preservesUsing fire ok cols _ (List.all_eq_true.mp allRules _ member.1)
    (extraClear fire member.1) _ ep.2 (List.mem_append_right _ member.2)
  exact safePremiseUsing ok cols extra allRules extraClear fire

/-- A trace action cannot expose the fresh name of the source event through
any column whose local rule preservation check succeeds. -/
theorem safeAction {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {source observed : GFact FV PV T.sig.equations} {k : Nat} {u t : Rat}
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (checked cols source.name) = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (alloc : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument source.name k) = true)
    (key : source.args[k]? = some (Msg.cls _ (.fresh tag)))
    (src : tr.actionOccursAt source u) (seen : tr.actionOccursAt observed t) : Safe ok cols observed :=
  safeActionUsing ok cols valid (independent source.name) allRules
    (fun fire _ _ h => independent_clear fire clean alloc key src h) seen

theorem notKnownUsing {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (valid : IsTrace T.sig T.protocolAndDeductionRules tr) (extra : Rule → Var → Bool)
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true)
    (extraClear : ∀ {t r σ}, FiringAt T tr t r σ → r ∈ T.protocolAndDeductionRules ++ [freshRule] →
      ∀ v, extra r v = true → env tag σ v = clear)
    (knows : cols.lookup "K" = some [0]) {t : Rat} :
    ¬ tr.actionOccursAt ⟨"K",false,[Msg.cls _ (.fresh tag)]⟩ t := by
  intro seen
  have good := safeActionUsing ok cols valid extra allRules extraClear seen
  have safe := good (Msg.cls _ (.fresh tag)) (by simp [select,knows])
  have bit := congrFun safe []
  change decide (tag = tag) = false at bit
  simp at bit

theorem notKnown {tag : Nat} (ok : (model tag).Respects T.sig.equations)
    (cols : Columns) (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {source : GFact FV PV T.sig.equations} {k : Nat} {u : Rat}
    (allRules : (T.protocolAndDeductionRules ++ [freshRule]).all (checked cols source.name) = true)
    (clean : T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true)
    (alloc : (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument source.name k) = true)
    (key : source.args[k]? = some (Msg.cls _ (.fresh tag)))
    (knows : cols.lookup "K" = some [0])
    (src : tr.actionOccursAt source u) {t : Rat} :
    ¬ tr.actionOccursAt ⟨"K",false,[Msg.cls _ (.fresh tag)]⟩ t :=
  notKnownUsing ok cols valid (independent source.name) allRules
    (fun fire _ _ h => independent_clear fire clean alloc key src h) knows

end Tamarin.Semantics.Exposure
