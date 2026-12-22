import TamarinShared.ProtocolProofs.ConstructorLayers

namespace Tamarin.Semantics.ConstructorOccurrence
open Exposure

/-- An executable argument check together with its interpretation on a valid
execution. An enclosing constructor can use this check on its input term. -/
structure Layer (T : Theory) (ex : Execution FV PV T.sig.equations) where
  symbol : Pattern
  guard : Guard T.sig.equations
  laws : (model symbol guard).Respects T.sig.equations
  columns : Columns
  protectedPremises : Protected ex symbol guard laws columns
  check : Rule → TheoryTerm → Bool
  sound : ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ t, check r t = true → ((model symbol guard).eval (t.inst σ)).2 = clear

def baseLayer {T : Theory} {ex : Execution FV PV T.sig.equations} {s g ok cols} (p : Protected ex s g ok cols) : Layer T ex :=
  ⟨s,g,ok,cols,p,fromPremises s cols,fun f => clearArgument p f⟩

def checkedInputs (check : Rule → TheoryTerm → Bool) (arg : Nat) (r : Rule) : Site → Bool
  | .variable _ => false
  | .application xs => xs[arg]?.all (check r)

theorem Layer.clearSite {T ex} (L : Layer T ex) {i r σ} (fire : Execution.Fired T ex i r σ)
    (next : Pattern) (arg : Nat) (path : List Bool) (s : Site)
    (good : checkedInputs L.check arg r s = true) :
    value next (guardedBy L.symbol L.guard L.laws arg path) σ s = clear := by
  cases s with
  | «variable» => contradiction
  | application xs =>
    funext p
    change ((xs.map (fun x => (x.inst σ).cls _))[arg]?.any _) = false
    rw [List.getElem?_map]
    cases h : xs[arg]? with
    | none => rfl
    | some t =>
      exact congrFun (L.sound fire t (by simpa [checkedInputs,h] using good)) path

def nestedCheck (s : Pattern) (cols : Columns) (extra : Rule → Site → Bool) (r : Rule) (t : TheoryTerm) :=
  (encode s t).needs.all fun site => !site.relevant || (inputs s cols r).contains site || extra r site

theorem nestedSound {T : Theory} {ex : Execution FV PV T.sig.equations} {s g ok cols extra}
    (prev : Protected ex s g ok cols)
    (soundExtra : ∀ {i r σ}, Execution.Fired T ex i r σ → ∀ site, extra r site = true → value s g σ site = clear)
    {i r σ} (fire : Execution.Fired T ex i r σ) (t : TheoryTerm) (safe : nestedCheck s cols extra r t = true) :
    ((model s g).eval (t.inst σ)).2 = clear := by
  rw [← sound]
  apply Expr.clear_of_needs
  intro site hs
  have allow := List.all_eq_true.mp safe site hs
  simp only [Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem] at allow
  rcases allow with (no | input) | checked
  · cases site with
    | application => contradiction
    | «variable» v =>
      have dom := fire.sorted v
      cases eq : v.sort <;> rw [eq] at dom
      all_goals first
        | obtain ⟨_,same⟩ := dom; change ((model s g).eval (σ v)).2 = clear; rw [same]; rfl
        | simp [Site.relevant,eq] at no
  · exact protectedInput prev fire _ input
  · exact soundExtra fire _ checked

/-- Protect a new layer by checking every source of its constructor against
the preceding layer, including constructor applications written inside rules. -/
noncomputable def Layer.derive {T ex} (L : Layer T ex) (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (next : Pattern) (cols : Columns) (arg : Nat) (path : List Bool)
    (laws : (model next (guardedBy L.symbol L.guard L.laws arg path)).Respects T.sig.equations)
    (checked : (obligations next cols (T.protocolAndDeductionRules ++ [freshRule])).all
      (fun ep => checkedInputs L.check arg ep.1 ep.2) = true) : Layer T ex := by
  let test := checkedInputs L.check arg
  have clearSite := fun {i r σ} (f : Execution.Fired T ex i r σ) => L.clearSite f next arg path
  have prot : Protected ex next _ laws cols := protect (ok := laws) valid (fun ep he {_ _} fire => clearSite fire ep.2 (List.all_eq_true.mp checked ep he))
  exact ⟨_,_,laws,cols,prot,nestedCheck next cols test,fun f t h => nestedSound prot (fun f' => clearSite f') f t h⟩

end Tamarin.Semantics.ConstructorOccurrence
