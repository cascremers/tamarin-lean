import TamarinShared.ProtocolProofs.ProjectedRoute
import TamarinShared.ProtocolProofs.RuleOccurrence

/-! Check rule-local causal obligations by comparing projections of fact arguments.
The check uses syntactic identity on rule terms. The soundness theorem transports
each successful comparison through the actual substitution and equational quotient. -/

namespace Tamarin.Semantics.CausalPredecessor

structure Projection where
  name : String
  persistent : Bool := false
  positions : Option (List Nat) := none
  deriving Repr

variable {α : Type}

def Projection.key (p : Projection) (f : Fact α) : Option (List α) :=
  if f.name = p.name ∧ f.persistent = p.persistent then
    some (match p.positions with
      | none => f.args
      | some is => is.filterMap (fun i => f.args[i]?))
  else none

def Matches (ps : List Projection) (key : List α) (f : Fact α) : Prop :=
  ∃ p ∈ ps, p.key f = some key

theorem matches_full {name : String} {pers : Bool} {args : List α} {f : Fact α} :
    Matches [⟨name, pers, none⟩] args f ↔ f = ⟨name, pers, args⟩ := by
  obtain ⟨fn, fp, fa⟩ := f
  by_cases hn : fn = name <;> by_cases hp : fp = pers <;> simp [Matches, Projection.key, hn, hp]

private theorem key_inst (p : Projection) (f : Fact TheoryTerm) (E : List Equation)
    {F P : Type} [PubConst P] (θ : GSubst F P) :
    p.key (f.inst E θ) = (p.key f).map (List.map (fun x => (x.inst θ).cls E)) := by
  by_cases hit : f.name = p.name ∧ f.persistent = p.persistent
  · simp only [Projection.key, Fact.inst, hit, ite_true, Option.map_some, Option.some.injEq]
    cases p.positions with
    | none => rfl
    | some is =>
      induction is with
      | nil => rfl
      | cons i is ih =>
        simp only [List.filterMap_cons, List.getElem?_map]
        cases f.args[i]? <;> simp_all
  · simp [Projection.key, Fact.inst, hit]

abbrev Route := ProjectedRoute Projection

def Route.check (p : Route) (r : Rule) : Bool := ProjectedRoute.check Projection.key p r

variable {F P : Type} [PubConst P] {E : List Equation}

theorem Route.sound (p : Route) {sig : Signature} {rules : List Rule}
    (checked : (rules ++ [freshRule]).all (Route.check p) = true)
    (k : List (MsgE F P E)) {tr : Trace F P E} (ht : IsTrace sig rules tr)
    {f : GFact F P E} {t : Rat} (occ : tr.actionOccursAt f t) (target : Matches p.targets k f) :
    ∃ (q : Rat) (s : GFact F P E), tr.actionOccursAt s q ∧ Matches p.sources k s ∧ q < t :=
  ProjectedRoute.sound Projection.key Projection.key (fun p f θ => key_inst p f E θ)
    p checked k ht occ target

theorem Route.soundExcept (p : Route) {sig : Signature} {rules : List Rule}
    (ignore : List TheoryTerm → Bool)
    (checked : (rules ++ [freshRule]).all (ProjectedRoute.checkExcept Projection.key p ignore) = true)
    (k : List (MsgE F P E))
    (outside : ∀ raw (θ : GSubst F P), ignore raw = true →
      k ≠ raw.map (fun x => (x.inst θ).cls E))
    {tr : Trace F P E} (ht : IsTrace sig rules tr)
    {f : GFact F P E} {t : Rat} (occ : tr.actionOccursAt f t) (target : Matches p.targets k f) :
    ∃ (q : Rat) (s : GFact F P E), tr.actionOccursAt s q ∧ Matches p.sources k s ∧ q < t :=
  ProjectedRoute.soundExcept Projection.key Projection.key (fun p f θ => key_inst p f E θ)
    p ignore checked k outside ht occ target

/-- The two actions carry the same arguments; carriers can project or reorder theirs. -/
theorem fullPredecessor (T : Theory) (source target : String) (carriers : List Projection)
    (checked : (T.protocolAndDeductionRules ++ [freshRule]).all
      (Route.check ⟨[⟨source, false, none⟩], carriers, [⟨target, false, none⟩]⟩) = true)
    {tr : Trace F P T.sig.equations} (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {args : List (MsgE F P T.sig.equations)} {t : Rat}
    (occ : tr.actionOccursAt ⟨target, false, args⟩ t) :
    ∃ q, tr.actionOccursAt ⟨source, false, args⟩ q ∧ q < t := by
  obtain ⟨q, s, he, hm, hlt⟩ :=
    Route.sound _ checked args ht occ (matches_full.mpr rfl)
  obtain rfl := matches_full.mp hm
  exact ⟨q, he, hlt⟩

/-- A target action either accompanies the source with the same arguments or inherits
    those arguments from a marked premise. A source at the target time is ruled out
    by the caller when a strictly earlier occurrence is needed. -/
theorem fullPredecessorUnlessSame (T : Theory) (source target : String) (carriers : List Projection)
    (propagation : (T.protocolAndDeductionRules ++ [freshRule]).all
      (Route.check ⟨[⟨source, false, none⟩], carriers, []⟩) = true)
    (emitters : (T.emitters target).all (fun (r, a) =>
      r.actions.contains ⟨source, false, a.args⟩ ||
      r.premises.any (fun p => carriers.any (fun c => c.key p == some a.args))) = true)
    {tr : Trace F P T.sig.equations} (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {args : List (MsgE F P T.sig.equations)} {t : Rat}
    (seen : tr.actionOccursAt ⟨target, false, args⟩ t)
    (absent : ¬ tr.actionOccursAt ⟨source, false, args⟩ t) :
    ∃ q, tr.actionOccursAt ⟨source, false, args⟩ q ∧ q < t := by
  obtain ⟨⟨r, a⟩, mem, σ, fire, hit⟩ := T.emitter_of_occurs valid seen
  have eq := congrArg Fact.args hit
  change a.args.map (fun x => (x.inst σ).cls T.sig.equations) = args at eq
  subst args
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp emitters (r, a) mem) with same | prior
  · exact (absent (fire.together ⟨source, false, a.args⟩ (List.mem_of_elem_eq_true same))).elim
  · obtain ⟨p, hp, dest⟩ := List.any_eq_true.mp prior
    obtain ⟨c, hc, keyMatch⟩ := List.any_eq_true.mp dest
    let route : Route := ⟨[⟨source, false, none⟩], carriers, []⟩
    have progress := ProjectedRoute.propagates Projection.key Projection.key
      (fun p f θ => key_inst p f T.sig.equations θ) route (sig := T.sig) propagation
      (a.args.map (fun x => (x.inst σ).cls _))
    obtain ⟨q, event, hq, matchSource, lt⟩ := fire.before _ _ progress
      ⟨_, List.mem_map_of_mem hp, c, hc, by rw [key_inst, eq_of_beq keyMatch]; rfl⟩
    obtain rfl := matches_full.mp matchSource
    exact ⟨q, hq, lt⟩

end Tamarin.Semantics.CausalPredecessor
