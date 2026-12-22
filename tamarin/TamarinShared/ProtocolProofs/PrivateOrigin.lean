import TamarinShared.ProtocolProofs.ConstructorAlgebra
import TamarinShared.ProtocolProofs.RuleOccurrence

namespace Tamarin.Semantics.GroundExecution.PrivateOrigin

open CausalPredecessor

/-- Syntactic occurrence in the constructor algebra's normal form. -/
inductive Within (token : Message) : Message → Prop
  | here : Within token token
  | child {f xs x} : x ∈ xs → Within token x → Within token (.app f xs)

private theorem unpack {tag f : FunctionSymbolName} {ts xs : List Message}
    (h : Within (.app tag ts) (.app f xs)) :
    .app f xs = (.app tag ts : Message) ∨ ∃ x ∈ xs, Within (.app tag ts) x := by
  cases h with
  | here => exact .inl rfl
  | child hx inner => exact .inr ⟨_, hx, inner⟩

private theorem app_cases (f : FunctionSymbolName) (xs : List Message) :
    signingApp f xs = .app f xs ∨ signingApp f xs = .app "true" [] ∨
      ∃ x ∈ xs, ∀ t, Within t (signingApp f xs) → Within t x := by
  unfold signingApp
  split
  · split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · unfold RootReducer.project
    split
    · exact .inr (.inr ⟨_, .head _, fun _ h => .child (.head _) h⟩)
    · exact .inr (.inr ⟨_, .head _, fun _ h => .child (.tail _ (.head _)) h⟩)
    · exact .inl rfl

private theorem app_origin {tag : FunctionSymbolName} {ts : List Message} (notTrue : tag.text ≠ "true")
    (f : FunctionSymbolName) (xs : List Message) (h : Within (.app tag ts) (signingApp f xs)) :
    signingApp f xs = .app tag ts ∧ f = tag ∨ ∃ x ∈ xs, Within (.app tag ts) x := by
  rcases app_cases f xs with eq | eq | ⟨x, hx, lift⟩
  · rw [eq] at h ⊢
    rcases unpack h with same | inner
    · exact .inl ⟨same, (Term.app.inj same).1⟩
    · exact .inr inner
  · rw [eq] at h
    rcases unpack h with same | ⟨_, hx, _⟩
    · exact (notTrue (Term.app.inj same).1.symm).elim
    · contradiction
  · exact .inr ⟨x, hx, lift _ h⟩

def rigid (f : FunctionSymbolName) : Bool :=
  f.text != "fst" && f.text != "snd" && f.text != "verify"

private theorem app_rigid (f : FunctionSymbolName) (xs : List Message) (h : rigid f = true) :
    signingApp f xs = .app f xs := by
  simp only [rigid, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hf, hs⟩, hv⟩ := h
  unfold signingApp RootReducer.project
  split <;> (first | contradiction | split <;> first | contradiction | rfl)

def normal (θ : GSubst FV PV) (t : TheoryTerm) : Message := signingAlgebra.eval (t.inst θ)

private theorem normal_app (θ : GSubst FV PV) (f : FunctionSymbolName) (xs : List TheoryTerm) :
    normal θ (.app f xs) = signingApp f (xs.map (normal θ)) := by
  simp [normal, Term.inst_app, EquationModel.eval, EquationModel.evalList_eq_map,
    List.map_map, Function.comp_def, signingAlgebra]
  rfl

theorem normal_constructor (θ : GSubst FV PV) (f : FunctionSymbolName) (xs : List TheoryTerm)
    (free : rigid f = true) : normal θ (.app f xs) = .app f (xs.map (normal θ)) := by
  rw [normal_app, app_rigid _ _ free]

/-- A site either introduces the private symbol itself or carries it inside a variable. -/
structure Site where
  introduced : Bool
  term : TheoryTerm
  deriving DecidableEq

def Site.Hit (token : Message) (θ : GSubst FV PV) (s : Site) :=
  if s.introduced then normal θ s.term = token else Within token (normal θ s.term)

mutual
  def sites (tag : FunctionSymbolName) : TheoryTerm → List Site
    | .var x => if x.sort == .fresh || x.sort == .pub then [] else [⟨false, .var x⟩]
    | .pub _ => []
    | .app f xs => (if f == tag then [⟨true, .app f xs⟩] else []) ++ sitesList tag xs
  def sitesList (tag : FunctionSymbolName) : List TheoryTerm → List Site
    | [] => []
    | t :: ts => sites tag t ++ sitesList tag ts
end

private theorem atom_absent {tag : FunctionSymbolName} {xs : List Message} :
    (∀ n, ¬ Within (.app tag xs) (.fresh n)) ∧ (∀ p, ¬ Within (.app tag xs) (.pub p)) :=
  by constructor <;> intro _ h <;> cases h

private theorem sitesList_eq (tag : FunctionSymbolName) : ∀ xs, sitesList tag xs = xs.flatMap (sites tag)
  | [] => rfl
  | x :: xs => by simp only [sitesList, List.flatMap_cons, sitesList_eq tag xs]

private theorem sites_sound {sig : Signature} {θ : GSubst FV PV} (sorted : θ.RespectsSorts sig)
      (tag : FunctionSymbolName) (ht : tag.text ≠ "true") (args : List Message) :
      ∀ t, Within (.app tag args) (normal θ t) →
        ∃ s ∈ sites tag t, s.Hit (.app tag args) θ
    | .var x, h => by
      unfold sites
      split
      · rename_i test
        rcases Bool.or_eq_true_iff.mp test with hf | hp
        · have dom := sorted x
          rw [eq_of_beq hf] at dom
          obtain ⟨n, hn⟩ := dom
          change Within _ (signingAlgebra.eval (θ x)) at h
          rw [hn] at h
          exact (atom_absent.1 _ h).elim
        · have dom := sorted x
          rw [eq_of_beq hp] at dom
          obtain ⟨p, hp⟩ := dom
          change Within _ (signingAlgebra.eval (θ x)) at h
          rw [hp] at h
          exact (atom_absent.2 _ h).elim
      · exact ⟨_, .head _, h⟩
    | .pub p, h => (atom_absent.2 _ h).elim
    | .app f xs, h => by
      rw [normal_app] at h
      rcases app_origin ht f _ h with ⟨eq, rfl⟩ | ⟨x, hx, nested⟩
      · refine ⟨⟨true, .app f xs⟩, by simp [sites], ?_⟩
        simpa [Site.Hit, normal_app] using eq
      · obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hx
        obtain ⟨s, hs, hit⟩ := sites_sound sorted tag ht args t nested
        exact ⟨s, List.mem_append_right _ ((sitesList_eq tag xs) ▸ List.mem_flatMap.mpr ⟨t, hmem, hs⟩), hit⟩
  termination_by t _ => sizeOf t
  decreasing_by have := List.sizeOf_lt_of_mem hmem; simp_wf; omega


mutual
  /-- Subterms that survive normalization of a premise under every substitution. -/
  def visible : TheoryTerm → List TheoryTerm
    | .app f xs => .app f xs :: (if rigid f then visibleList xs else [])
    | t => [t]
  def visibleList : List TheoryTerm → List TheoryTerm
    | [] => []
    | x :: xs => visible x ++ visibleList xs
end

private theorem visibleList_eq : ∀ xs, visibleList xs = xs.flatMap visible
  | [] => rfl
  | x :: xs => by simp only [visibleList, List.flatMap_cons, visibleList_eq xs]

private theorem visible_sound (θ : GSubst FV PV) (token : Message) :
    ∀ x t, t ∈ visible x → Within token (normal θ t) → Within token (normal θ x)
  | .var _, _, h, inner | .pub _, _, h, inner => by
    obtain rfl := List.mem_singleton.mp h
    exact inner
  | .app f xs, t, h, inner => by
    unfold visible at h
    rcases List.mem_cons.mp h with rfl | below
    · exact inner
    · split at below
      · rename_i free
        rw [visibleList_eq] at below
        obtain ⟨x, hx, nested⟩ := List.mem_flatMap.mp below
        rw [normal_app, app_rigid _ _ free]
        exact .child (List.mem_map_of_mem hx) (visible_sound θ token x t nested inner)
      · contradiction
  termination_by x _ _ _ => sizeOf x
  decreasing_by have := List.sizeOf_lt_of_mem hx; simp_wf; omega

def covered (r : Rule) (s : Site) : Bool :=
  r.premises.any fun p => p.args.any fun x => (visible x).contains s.term

/-- All introduction sites left after accounting for the visible premises. -/
def obligations (tag : FunctionSymbolName) (rules : List Rule) : List (Rule × Site) :=
  rules.flatMap fun r => r.conclusions.flatMap fun f =>
    ((sitesList tag f.args).filter fun s => !covered r s).map (r, ·)

variable {E : List Equation} (ok : signingAlgebra.Respects E)

def marked (token : Message) (f : GFact FV PV E) : Prop :=
  ∃ x ∈ f.args, Within token (signingAlgebra.onClass ok x)

theorem marked_inst (token : Message) (f : Fact TheoryTerm) (θ : GSubst FV PV) :
    marked ok token (f.inst E θ) ↔ ∃ x ∈ f.args, Within token (normal θ x) := by
  constructor
  · rintro ⟨y, hy, hit⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, hit⟩
  · rintro ⟨x, hx, hit⟩
    exact ⟨_, List.mem_map_of_mem hx, hit⟩

/-- A marked conclusion either obtains the constructor from a premise or
contains it at an explicit introduction site in this rule. -/
theorem siteOrPremise {sig : Signature} (ok : signingAlgebra.Respects sig.equations)
    (tag : FunctionSymbolName) (ht : tag.text ≠ "true") (args : List Message)
    {r : Rule} {rules : List Rule} (hr : r ∈ rules) {θ : GSubst FV PV}
    (sorted : θ.RespectsSorts sig) {p : Fact TheoryTerm} (hp : p ∈ r.conclusions)
    (hit : marked ok (.app tag args) (p.inst sig.equations θ)) :
    (∃ site, (r,site) ∈ obligations tag rules ∧ site.Hit (.app tag args) θ) ∨
      ∃ prem ∈ r.premises, marked ok (.app tag args) (prem.inst sig.equations θ) := by
  obtain ⟨x, hx, nested⟩ := (marked_inst ok _ _ _).mp hit
  obtain ⟨s, hs, sh⟩ := sites_sound sorted tag ht args x nested
  cases coveredEq : covered r s with
  | true =>
    obtain ⟨prem, hprem, hv⟩ := List.any_eq_true.mp coveredEq
    obtain ⟨t, hmem, hvis⟩ := List.any_eq_true.mp hv
    refine .inr ⟨prem, hprem, (marked_inst ok _ _ _).mpr ⟨t, hmem, ?_⟩⟩
    apply visible_sound θ _ _ s.term (List.contains_iff_mem.mp hvis)
    unfold Site.Hit at sh
    split at sh
    · rw [sh]; exact .here
    · exact sh
  | false =>
    refine .inl ⟨s, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨s, ?_, rfl⟩⟩⟩, sh⟩
    exact List.mem_filter.mpr ⟨(sitesList_eq tag p.args) ▸ List.mem_flatMap.mpr ⟨x, hx, hs⟩,
      by simp [coveredEq]⟩

/-- Discharging the finite introduction sites suffices to trace a private
constructor backwards through every protocol and deduction rule. -/
theorem propagates {sig : Signature} (ok : signingAlgebra.Respects sig.equations)
    (tag : FunctionSymbolName) (ht : tag.text ≠ "true") (args : List Message)
    (rules : List Rule) (source : GFact FV PV sig.equations → Prop)
    (origins : ∀ r site, (r, site) ∈ obligations tag rules →
      ∀ θ : GSubst FV PV, θ.RespectsSorts sig → site.Hit (.app tag args) θ →
        Has source (r.inst sig.equations θ).actions) :
    ∀ g, IsGroundInstance sig rules g → Has (marked ok (.app tag args)) g.conclusions →
      Has source g.actions ∨ Has (marked ok (.app tag args)) g.premises := by
  rintro _ ⟨r, hr, θ, sorted, rfl⟩ ⟨fact, hf, hit⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  rcases siteOrPremise ok tag ht args hr sorted hp hit with ⟨site,mem,sh⟩ | ⟨prem,hp,marked⟩
  · exact Or.inl (origins r site mem θ sorted sh)
  · exact Or.inr ⟨_,List.mem_map_of_mem hp,marked⟩

end Tamarin.Semantics.GroundExecution.PrivateOrigin
