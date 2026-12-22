import TamarinShared.ProtocolProofs.CausalPredecessor

namespace Tamarin.Semantics.CausalPredecessor

/-- A causal route tracks one key through the state between two action labels.
A projection can return no key for fact names or shapes it does not track. -/
structure ProjectedRoute (View : Type) where
  sources : List View
  carriers : List View
  targets : List View

namespace ProjectedRoute

variable {V : Type} (rawKey : V → Fact TheoryTerm → Option (List TheoryTerm))

private def provides (vs : List V) (fs : List (Fact TheoryTerm)) (k : List TheoryTerm) :=
  fs.any fun f => vs.any fun v => rawKey v f == some k

private def requires (vs : List V) (fs : List (Fact TheoryTerm)) (ok : List TheoryTerm → Bool) :=
  fs.all fun f => vs.all fun v => (rawKey v f).all ok

def check (p : ProjectedRoute V) (r : Rule) : Bool :=
  let prem := provides rawKey p.carriers r.premises
  requires rawKey p.targets r.actions prem &&
    requires rawKey p.carriers r.conclusions (fun k => provides rawKey p.sources r.actions k || prem k)

variable {F P : Type} [PubConst P] {E : List Equation}
variable (groundKey : V → GFact F P E → Option (List (MsgE F P E)))

def Matches (vs : List V) (k : List (MsgE F P E)) (f : GFact F P E) : Prop :=
  ∃ v ∈ vs, groundKey v f = some k

variable (natural : ∀ (v : V) f (θ : GSubst F P), groundKey v (f.inst E θ) =
  (rawKey v f).map (List.map (fun x => (x.inst θ).cls E)))

include natural in
private theorem provides_sound (θ : GSubst F P) {vs fs k} (h : provides rawKey vs fs k = true) :
    Has (Matches groundKey vs (k.map (fun t => (t.inst θ).cls E))) (fs.map (Fact.inst E θ)) := by
  obtain ⟨f, hf, hp⟩ := List.any_eq_true.mp h
  obtain ⟨p, hp, hk⟩ := List.any_eq_true.mp hp
  exact ⟨_, List.mem_map_of_mem hf, p, hp, by rw [natural, eq_of_beq hk]; rfl⟩

include natural in
private theorem requires_sound (θ : GSubst F P) {vs fs ok k} (h : requires rawKey vs fs ok = true)
    (held : Has (Matches groundKey vs k) (fs.map (Fact.inst E θ))) :
    ∃ raw, k = raw.map (fun t => (t.inst θ).cls E) ∧ ok raw = true := by
  obtain ⟨f, hf, p, hp, he⟩ := held
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
  rw [natural, Option.map_eq_some_iff] at he
  obtain ⟨raw, he, rfl⟩ := he
  have hc := List.all_eq_true.mp (List.all_eq_true.mp h a ha) p hp
  exact ⟨raw, rfl, by simpa [he] using hc⟩

include natural in
/-- Use a route whose starting premise is already known from its firing rule. -/
theorem propagates (p : ProjectedRoute V) {sig : Signature} {rules : List Rule}
    (checked : (rules ++ [freshRule]).all (check rawKey p) = true) (k : List (MsgE F P E)) :
    ∀ g, IsGroundInstance sig (rules ++ [freshRule]) g →
      Has (Matches groundKey p.carriers k) g.conclusions →
      Has (Matches groundKey p.sources k) g.actions ∨ Has (Matches groundKey p.carriers k) g.premises := by
  rintro _ ⟨r, hr, θ, _, rfl⟩ h
  have mark := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)).2
  obtain ⟨raw, rfl, hp⟩ := requires_sound _ _ natural θ mark h
  rcases Bool.or_eq_true_iff.mp hp with he | hp
  · exact .inl (provides_sound _ _ natural θ he)
  · exact .inr (provides_sound _ _ natural θ hp)

include natural in
theorem sound (p : ProjectedRoute V) {sig : Signature} {rules : List Rule}
    (checked : (rules ++ [freshRule]).all (check rawKey p) = true)
    (k : List (MsgE F P E)) {tr : Trace F P E} (ht : IsTrace sig rules tr)
    {f : GFact F P E} {t : Rat} (occ : tr.actionOccursAt f t)
    (target : Matches groundKey p.targets k f) :
    ∃ (q : Rat) (s : GFact F P E), tr.actionOccursAt s q ∧ Matches groundKey p.sources k s ∧ q < t := by
  apply precedes _ (Matches groundKey p.carriers k) _ ht _ occ target
  rintro _ ⟨r, hr, θ, _, rfl⟩
  have ⟨targets, marked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)
  constructor
  · intro h
    obtain ⟨raw, rfl, hp⟩ := requires_sound _ _ natural θ targets h
    exact provides_sound _ _ natural θ hp
  · intro h
    obtain ⟨raw, rfl, hp⟩ := requires_sound _ _ natural θ marked h
    rcases Bool.or_eq_true_iff.mp hp with he | hp
    · exact .inl (provides_sound _ _ natural θ he)
    · exact .inr (provides_sound _ _ natural θ hp)

/-- Some rules reset a projected field to a fixed value. Such rows may be
excluded when that value cannot instantiate to the key in the query. -/
def checkExcept (p : ProjectedRoute V) (ignore : List TheoryTerm → Bool) (r : Rule) : Bool :=
  let prem := provides rawKey p.carriers r.premises
  requires rawKey p.targets r.actions (fun k => ignore k || prem k) &&
    requires rawKey p.carriers r.conclusions
      (fun k => ignore k || (provides rawKey p.sources r.actions k || prem k))

include natural in
theorem soundExcept (p : ProjectedRoute V) {sig : Signature} {rules : List Rule}
    (ignore : List TheoryTerm → Bool)
    (checked : (rules ++ [freshRule]).all (checkExcept rawKey p ignore) = true)
    (k : List (MsgE F P E))
    (outside : ∀ raw (θ : GSubst F P), ignore raw = true →
      k ≠ raw.map (fun x => (x.inst θ).cls E))
    {tr : Trace F P E} (ht : IsTrace sig rules tr)
    {f : GFact F P E} {t : Rat} (occ : tr.actionOccursAt f t)
    (target : Matches groundKey p.targets k f) :
    ∃ (q : Rat) (s : GFact F P E), tr.actionOccursAt s q ∧ Matches groundKey p.sources k s ∧ q < t := by
  apply precedes _ (Matches groundKey p.carriers k) _ ht _ occ target
  rintro _ ⟨r, hr, θ, _, rfl⟩
  have ⟨targets, marked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked r hr)
  constructor
  · intro h
    obtain ⟨raw, eq, hp⟩ := requires_sound _ _ natural θ targets h
    rcases Bool.or_eq_true_iff.mp hp with skip | good
    · exact False.elim (outside raw θ skip eq)
    · exact eq ▸ provides_sound _ _ natural θ good
  · intro h
    obtain ⟨raw, eq, hp⟩ := requires_sound _ _ natural θ marked h
    rcases Bool.or_eq_true_iff.mp hp with skip | good
    · exact False.elim (outside raw θ skip eq)
    · rcases Bool.or_eq_true_iff.mp good with source | prem
      · exact .inl (eq ▸ provides_sound _ _ natural θ source)
      · exact .inr (eq ▸ provides_sound _ _ natural θ prem)

end ProjectedRoute
end Tamarin.Semantics.CausalPredecessor
