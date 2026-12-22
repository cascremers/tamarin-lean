/-
  Proof of design document §15.5, item 5: formulas.

  A list of entries (a trace of the DSL's model) and a semantics trace *correspond*
  (`Corr`) when the events of the list are mapped, preserving their order, to the
  positions of the semantics trace, with corresponding actions, and every position with
  actions is the image of an event. For a guarded formula of the fragment, the DSL's
  statement holds on the list iff the formula holds on the semantics trace (`formula_iff`).

  The proof follows Tamarin's guardedness check (`Guarded.lean`): the guards of a block
  of quantifiers determine the values of its variables, so that these values occur in the
  trace. Hence it does not matter that the DSL quantifies over all `Bytes` and over trace
  indices, and the semantics over the messages built from the signature and over ℚ. The values
  that occur in the trace are values of such messages (`VRel`), and so are their parts
  (`Term.vars_image`).

  For an atom `s << t`, the DSL's subterm relation on the values of `s` and `t` is the book's
  relation between their instances (`subterm_iff_atom`), if the signature is one on which
  `<<` is in the fragment (`subtermInFragment`); `FormOK` asks this of a formula with such an
  atom. An atom `s << t` is not a guard, so the guard lemmas do not meet it.

  A variable of sort `nat` ranges over the numbers on both sides: the DSL's quantifier guards
  it with `isNat`, the book's domain of the sort is the numbers, and the value of a number
  of the semantics is a number of the model (`qok_of_dom`, `dom_of_qok`). A sum `a %+ b` in a
  guard determines nothing: its variables have the sort `nat`, so their values are numbers
  by the guards of their quantifiers (`Term.vars_image`). The free variables of a formula
  and the variables of a guarded block occur in terms, and a term with a variable of sort
  `nat` belongs to a theory with the built-in (`FormOK.free_nat`, `block_nat`).
-/
import Tamarin.Semantics.Restrictions
import TamarinDyLean.Correspondence.Values
import TamarinDyLean.Correspondence.Lists

set_option linter.unusedSectionVars false

namespace TamarinDyLean
open Tamarin Tamarin.Semantics

open DY

/-! ## The variables below a symbol that `app` normalises itself (D71)

  The DSL's quantifier over a message variable below such a symbol (with the built-in
  `multiset`: below `+`; also below a user-defined AC symbol) ranges over normal forms
  (`Formula.nfVars`). -/

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.nfVars_nil {sig : Signature} (hnf : ∀ f, nfSym sig f = false) :
    ∀ t : TheoryTerm, t.nfVars sig = [] :=
  Term.ind' (fun _ => by simp [Term.nfVars]) (fun _ => by simp [Term.nfVars]) (fun f args ih => by
    simp only [Term.nfVars, hnf f, Bool.false_eq_true, ↓reduceIte]
    simpa [List.flatMap_eq_nil_iff] using ih)

open Tamarin.Semantics.Formula in
theorem _root_.Tamarin.Semantics.Formula.nfVarsRec_nil {sig : Signature} (hnf : ∀ f, nfSym sig f = false) :
    ∀ g : Formula, g.nfVarsRec sig = []
  | .action fa _ => by
    simp only [Formula.nfVarsRec, List.flatMap_eq_nil_iff]
    exact fun a _ => Term.nfVars_nil hnf a
  | .eq s t | .subterm s t => by simp [Formula.nfVarsRec, Term.nfVars_nil hnf]
  | .tless .. | .teq .. | .true | .false => rfl
  | .not g => by simp [Formula.nfVarsRec, Tamarin.Semantics.Formula.nfVarsRec_nil hnf g]
  | .and g h | .or g h | .imp g h | .iff g h => by
    simp [Formula.nfVarsRec, Tamarin.Semantics.Formula.nfVarsRec_nil hnf g, Tamarin.Semantics.Formula.nfVarsRec_nil hnf h]
  | .all _ g | .ex _ g => by simp [Formula.nfVarsRec, Tamarin.Semantics.Formula.nfVarsRec_nil hnf g]

open Tamarin.Semantics.Formula in
/-- The variables below a normalised symbol, by recursion, are those of `Formula.nfVars`. -/
theorem _root_.Tamarin.Semantics.Formula.mem_nfVars {sig : Signature} {g : Formula} {x : Var} (h : x ∈ g.nfVarsRec sig) :
    x ∈ g.nfVars sig := by
  unfold Formula.nfVars
  split
  · exact h
  · next hflags =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false,
      List.isEmpty_iff] at hflags
    obtain ⟨⟨⟨hms, hdh⟩, hxor⟩, hac⟩ := hflags
    rw [Formula.nfVarsRec_nil (fun f => by simp [nfSym, hms, hdh, hxor, hac]) g] at h
    simp at h

/-! ## Quantifier blocks as one quantification -/

/-- A block of quantifiers. -/
def allChain (xs : List QVar) (body : Formula) : Formula := xs.foldr Formula.all body
def exChain (xs : List QVar) (body : Formula) : Formula := xs.foldr Formula.ex body

/-- The guard of the DSL's quantifier over the message variable `y`: the sort of a public
    or fresh variable, and a normal form for a message variable in `N`, the variables below
    a symbol that `app` normalises itself. -/
def QOK [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) (N : List Var) (y : Var) (b : Bytes) : Prop :=
  match y.sort with
  | .pub => isPubOf sig b = true
  | .fresh => isFresh b = true
  | .nat => isNat b = true
  | .msg => y ∈ N → IsNormal sig b

/-- Override the values of the block's message variables. -/
def ovMsg {β : Type} (ρ : Var → β) (xs : List QVar) (bv : Var → β) : Var → β :=
  fun y => if QVar.msg y ∈ xs then bv y else ρ y

/-- Override the values of the block's timepoint variables. -/
def ovTime {β : Type} (τ : TimepointVar → β) (xs : List QVar) (tv : TimepointVar → β) : TimepointVar → β :=
  fun j => if QVar.time j ∈ xs then tv j else τ j

theorem ovMsg_nil {β : Type} (ρ bv : Var → β) : ovMsg ρ [] bv = ρ := by
  funext y; simp [ovMsg]

theorem ovTime_nil {β : Type} (τ tv : TimepointVar → β) : ovTime τ [] tv = τ := by
  funext y; simp [ovTime]

section DSLChains

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable (sig : Signature) (actAt : Nat → LAction DFact → Prop)

theorem dsl_all_msg_semantics (x : Var) (g : Formula)
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) :
    (Formula.all (.msg x) g).dsl sig actAt ρ τ ↔
      ∀ b, QOK sig (g.nfVars sig) x b → g.dsl sig actAt (updEnv ρ x b) τ := by
  simp only [Formula.dsl, QOK]
  cases x.sort with
  | pub => rfl
  | fresh => rfl
  | nat => rfl
  | msg => by_cases hx : x ∈ g.nfVars sig <;> simp [hx]

theorem dsl_ex_msg_semantics (x : Var) (g : Formula)
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) :
    (Formula.ex (.msg x) g).dsl sig actAt ρ τ ↔
      ∃ b, QOK sig (g.nfVars sig) x b ∧ g.dsl sig actAt (updEnv ρ x b) τ := by
  simp only [Formula.dsl, QOK]
  cases x.sort with
  | pub => rfl
  | fresh => rfl
  | nat => rfl
  | msg => by_cases hx : x ∈ g.nfVars sig <;> simp [hx]

theorem nfVars_allChain (body : Formula) : ∀ xs : List QVar,
    (allChain xs body).nfVars sig = body.nfVars sig := by
  have h : ∀ xs : List QVar, (allChain xs body).nfVarsRec sig = body.nfVarsRec sig := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [allChain, Formula.nfVarsRec] using ih
  intro xs; simp only [Formula.nfVars, h]

theorem nfVars_exChain (body : Formula) : ∀ xs : List QVar,
    (exChain xs body).nfVars sig = body.nfVars sig := by
  have h : ∀ xs : List QVar, (exChain xs body).nfVarsRec sig = body.nfVarsRec sig := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simpa [exChain, Formula.nfVarsRec] using ih
  intro xs; simp only [Formula.nfVars, h]

/-- The guards of a block of quantifiers whose body has the variables `N` below a normalised
    symbol. -/
def BlockOK (N : List Var) (xs : List QVar) (bv : Var → Bytes) : Prop :=
  ∀ y, QVar.msg y ∈ xs → QOK sig N y (bv y)

/-- Overriding after an update is overriding with the update. -/
theorem ovMsg_upd (ρ bv : Var → Bytes) (x : Var) (xs : List QVar) (b : Bytes)
    (hb : QVar.msg x ∉ xs → bv x = b) :
    ovMsg (updEnv ρ x b) xs bv = ovMsg ρ (QVar.msg x :: xs) bv := by
  funext y
  by_cases h1 : QVar.msg y ∈ xs
  · simp [ovMsg, h1]
  · by_cases h2 : y = x
    · subst h2; simp [ovMsg, h1, updEnv, hb h1]
    · simp [ovMsg, h1, h2, updEnv]

theorem ovTime_upd (τ tv : TimepointVar → Nat) (i : TimepointVar) (xs : List QVar) (n : Nat)
    (hn : QVar.time i ∉ xs → tv i = n) :
    ovTime (updTime τ i n) xs tv = ovTime τ (QVar.time i :: xs) tv := by
  funext j
  by_cases h1 : QVar.time j ∈ xs
  · simp [ovTime, h1]
  · by_cases h2 : j = i
    · subst h2; simp [ovTime, h1, updTime, hn h1]
    · simp [ovTime, h1, h2, updTime]

theorem ovMsg_time {β : Type} (ρ bv : Var → β) (i : TimepointVar) (xs : List QVar) :
    ovMsg ρ (QVar.time i :: xs) bv = ovMsg ρ xs bv := by
  funext y; simp [ovMsg]

theorem ovTime_msg {β : Type} (τ tv : TimepointVar → β) (x : Var) (xs : List QVar) :
    ovTime τ (QVar.msg x :: xs) tv = ovTime τ xs tv := by
  funext j; simp [ovTime]

theorem dsl_allChain (body : Formula) :
    ∀ (xs : List QVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat),
    (allChain xs body).dsl sig actAt ρ τ ↔
      ∀ (bv : Var → Bytes) (tv : TimepointVar → Nat), BlockOK sig (body.nfVars sig) xs bv →
        body.dsl sig actAt (ovMsg ρ xs bv) (ovTime τ xs tv)
  | [], ρ, τ => by
    simp only [allChain, List.foldr_nil, ovMsg_nil, ovTime_nil]
    exact ⟨fun h _ _ _ => h, fun h => h ρ τ (fun _ h => by simp at h)⟩
  | QVar.msg x :: xs, ρ, τ => by
    have ih := fun ρ τ => dsl_allChain body xs ρ τ
    simp only [allChain, List.foldr_cons] at ih ⊢
    rw [dsl_all_msg_semantics sig actAt]
    have hN : (xs.foldr Formula.all body).nfVars sig = body.nfVars sig := nfVars_allChain sig body xs
    rw [hN]
    constructor
    · intro h bv tv hok
      have := (ih _ _).1 (h (bv x) (hok x (by simp))) bv tv
        (fun y hy => hok y (List.mem_cons_of_mem _ hy))
      rwa [ovMsg_upd ρ bv x xs (bv x) (fun _ => rfl), ← ovTime_msg τ tv x xs] at this
    · intro h b hb
      refine (ih _ _).2 fun bv tv hok => ?_
      let bv' : Var → Bytes := fun y => if QVar.msg y ∈ xs then bv y else if y = x then b else ρ y
      have hok' : BlockOK sig (body.nfVars sig) (QVar.msg x :: xs) bv' := by
        intro y hy
        by_cases h1 : QVar.msg y ∈ xs
        · simp only [bv', h1, ↓reduceIte]; exact hok y h1
        · have : y = x := by simpa [h1] using hy
          subst this; simp only [bv', h1, ↓reduceIte]; exact hb
      have := h bv' tv hok'
      have e : ovMsg ρ (QVar.msg x :: xs) bv' = ovMsg (updEnv ρ x b) xs bv := by
        rw [← ovMsg_upd ρ bv' x xs b (fun h1 => by simp [bv', h1])]
        funext y
        by_cases h1 : QVar.msg y ∈ xs
        · simp [ovMsg, h1, bv']
        · simp [ovMsg, h1]
      rwa [e, ovTime_msg] at this
  | QVar.time i :: xs, ρ, τ => by
    have ih := fun ρ τ => dsl_allChain body xs ρ τ
    simp only [allChain, List.foldr_cons] at ih ⊢
    simp only [Formula.dsl]
    constructor
    · intro h bv tv hok
      have := (ih _ _).1 (h (tv i)) bv tv (fun y hy => hok y (List.mem_cons_of_mem _ hy))
      rwa [ovTime_upd τ tv i xs (tv i) (fun _ => rfl), ← ovMsg_time ρ bv i xs] at this
    · intro h n
      refine (ih _ _).2 fun bv tv hok => ?_
      let tv' : TimepointVar → Nat := fun j => if QVar.time j ∈ xs then tv j else if j = i then n else τ j
      have := h bv tv' (fun y hy => hok y (by simpa using hy))
      have e : ovTime τ (QVar.time i :: xs) tv' = ovTime (updTime τ i n) xs tv := by
        rw [← ovTime_upd τ tv' i xs n (fun h1 => by simp [tv', h1])]
        funext j
        by_cases h1 : QVar.time j ∈ xs
        · simp [ovTime, h1, tv']
        · simp [ovTime, h1]
      rwa [e, ovMsg_time] at this

theorem dsl_exChain (body : Formula) :
    ∀ (xs : List QVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat),
    (exChain xs body).dsl sig actAt ρ τ ↔
      ∃ (bv : Var → Bytes) (tv : TimepointVar → Nat), BlockOK sig (body.nfVars sig) xs bv ∧
        body.dsl sig actAt (ovMsg ρ xs bv) (ovTime τ xs tv)
  | [], ρ, τ => by
    simp only [exChain, List.foldr_nil, ovMsg_nil, ovTime_nil]
    exact ⟨fun h => ⟨ρ, τ, fun _ h => by simp at h, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  | QVar.msg x :: xs, ρ, τ => by
    have ih := fun ρ τ => dsl_exChain body xs ρ τ
    simp only [exChain, List.foldr_cons] at ih ⊢
    rw [dsl_ex_msg_semantics sig actAt]
    have hN : (xs.foldr Formula.ex body).nfVars sig = body.nfVars sig := nfVars_exChain sig body xs
    rw [hN]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨bv, tv, hok, hbody⟩ := (ih _ _).1 h
      let bv' : Var → Bytes := fun y => if QVar.msg y ∈ xs then bv y else if y = x then b else ρ y
      refine ⟨bv', tv, ?_, ?_⟩
      · intro y hy
        by_cases h1 : QVar.msg y ∈ xs
        · simp only [bv', h1, ↓reduceIte]; exact hok y h1
        · have : y = x := by simpa [h1] using hy
          subst this; simp only [bv', h1, ↓reduceIte]; exact hb
      · have e : ovMsg ρ (QVar.msg x :: xs) bv' = ovMsg (updEnv ρ x b) xs bv := by
          rw [← ovMsg_upd ρ bv' x xs b (fun h1 => by simp [bv', h1])]
          funext y
          by_cases h1 : QVar.msg y ∈ xs
          · simp [ovMsg, h1, bv']
          · simp [ovMsg, h1]
        rw [e, ovTime_msg]; exact hbody
    · rintro ⟨bv, tv, hok, h⟩
      refine ⟨bv x, hok x (by simp), (ih _ _).2 ⟨bv, tv, fun y hy => hok y (List.mem_cons_of_mem _ hy), ?_⟩⟩
      rw [ovMsg_upd ρ bv x xs (bv x) (fun _ => rfl), ← ovTime_msg τ tv x xs]
      exact h
  | QVar.time i :: xs, ρ, τ => by
    have ih := fun ρ τ => dsl_exChain body xs ρ τ
    simp only [exChain, List.foldr_cons] at ih ⊢
    simp only [Formula.dsl]
    constructor
    · rintro ⟨n, h⟩
      obtain ⟨bv, tv, hok, hbody⟩ := (ih _ _).1 h
      let tv' : TimepointVar → Nat := fun j => if QVar.time j ∈ xs then tv j else if j = i then n else τ j
      refine ⟨bv, tv', fun y hy => hok y (by simpa using hy), ?_⟩
      have e : ovTime τ (QVar.time i :: xs) tv' = ovTime (updTime τ i n) xs tv := by
        rw [← ovTime_upd τ tv' i xs n (fun h1 => by simp [tv', h1])]
        funext j
        by_cases h1 : QVar.time j ∈ xs
        · simp [ovTime, h1, tv']
        · simp [ovTime, h1]
      rw [e, ovMsg_time]; exact hbody
    · rintro ⟨bv, tv, hok, h⟩
      refine ⟨tv i, (ih _ _).2 ⟨bv, tv, fun y hy => hok y (List.mem_cons_of_mem _ hy), ?_⟩⟩
      rw [ovTime_upd τ tv i xs (tv i) (fun _ => rfl), ← ovMsg_time ρ bv i xs]
      exact h

end DSLChains

section SemanticsChains

variable {FN PN : Type} [PubConst PN] (sig : Signature) (tr : Trace FN PN sig.equations)

open Tamarin.Semantics.Valuation in
/-- Override the values of a block's variables in a valuation. -/
def _root_.Tamarin.Semantics.Valuation.ov (θ : Valuation FN PN) (xs : List QVar) (uv : Var → Msg FN PN) (qv : TimepointVar → Rat) :
    Valuation FN PN :=
  ⟨ovMsg θ.msg xs uv, ovTime θ.time xs qv⟩

/-- The domains of a block's message variables. -/
def DomOK (xs : List QVar) (uv : Var → Msg FN PN) : Prop :=
  ∀ y, QVar.msg y ∈ xs → InDomain sig y.sort (uv y)

open Tamarin.Semantics.Valuation in
theorem _root_.Tamarin.Semantics.Valuation.ov_nil (θ : Valuation FN PN) uv qv : θ.ov [] uv qv = θ := by
  simp [Valuation.ov, ovMsg_nil, ovTime_nil]

open Tamarin.Semantics.Valuation in
theorem _root_.Tamarin.Semantics.Valuation.ov_updMsg (θ : Valuation FN PN) (x : Var) (u : Msg FN PN) (xs : List QVar) uv qv
    (hu : QVar.msg x ∉ xs → uv x = u) :
    (θ.updMsg x u).ov xs uv qv = θ.ov (QVar.msg x :: xs) uv qv := by
  simp only [Valuation.ov, Valuation.updMsg, Valuation.mk.injEq]
  constructor
  · funext y
    by_cases h1 : QVar.msg y ∈ xs
    · simp [ovMsg, h1]
    · by_cases h2 : y = x
      · subst h2; simp [ovMsg, h1, hu h1]
      · simp [ovMsg, h1, h2]
  · funext j; simp [ovTime]

open Tamarin.Semantics.Valuation in
theorem _root_.Tamarin.Semantics.Valuation.ov_updTime (θ : Valuation FN PN) (i : TimepointVar) (q : Rat) (xs : List QVar) uv qv
    (hq : QVar.time i ∉ xs → qv i = q) :
    (θ.updTime i q).ov xs uv qv = θ.ov (QVar.time i :: xs) uv qv := by
  simp only [Valuation.ov, Valuation.updTime, Valuation.mk.injEq]
  constructor
  · funext y; simp [ovMsg]
  · funext j
    by_cases h1 : QVar.time j ∈ xs
    · simp [ovTime, h1]
    · by_cases h2 : j = i
      · subst h2; simp [ovTime, h1, hq h1]
      · simp [ovTime, h1, h2]

theorem sat_allChain (body : Formula) : ∀ (xs : List QVar) (θ : Valuation FN PN),
    Sat sig tr θ (allChain xs body) ↔
      ∀ (uv : Var → Msg FN PN) (qv : TimepointVar → Rat), DomOK sig xs uv → Sat sig tr (θ.ov xs uv qv) body
  | [], θ => by
    simp only [allChain, List.foldr_nil, Valuation.ov_nil]
    exact ⟨fun h _ _ _ => h, fun h => h θ.msg θ.time (fun _ h => by simp at h)⟩
  | QVar.msg x :: xs, θ => by
    have ih := fun θ => sat_allChain body xs θ
    simp only [allChain, List.foldr_cons] at ih ⊢
    simp only [Sat]
    constructor
    · intro h uv qv hok
      have := (ih _).1 (h (uv x) (hok x (by simp))) uv qv (fun y hy => hok y (List.mem_cons_of_mem _ hy))
      rwa [Valuation.ov_updMsg θ x (uv x) xs uv qv (fun _ => rfl)] at this
    · intro h u hu
      refine (ih _).2 fun uv qv hok => ?_
      let uv' : Var → Msg FN PN := fun y => if QVar.msg y ∈ xs then uv y else if y = x then u else θ.msg y
      have hok' : DomOK sig (QVar.msg x :: xs) uv' := by
        intro y hy
        by_cases h1 : QVar.msg y ∈ xs
        · simp only [uv', h1, ↓reduceIte]; exact hok y h1
        · have : y = x := by simpa [h1] using hy
          subst this; simp only [uv', h1, ↓reduceIte]; exact hu
      have := h uv' qv hok'
      rw [← Valuation.ov_updMsg θ x u xs uv' qv (fun h1 => by simp [uv', h1])] at this
      have e : (θ.updMsg x u).ov xs uv' qv = (θ.updMsg x u).ov xs uv qv := by
        simp only [Valuation.ov]
        congr 1
        funext y; by_cases h1 : QVar.msg y ∈ xs <;> simp [ovMsg, h1, uv']
      rwa [e] at this
  | QVar.time i :: xs, θ => by
    have ih := fun θ => sat_allChain body xs θ
    simp only [allChain, List.foldr_cons] at ih ⊢
    simp only [Sat]
    constructor
    · intro h uv qv hok
      have := (ih _).1 (h (qv i)) uv qv (fun y hy => hok y (List.mem_cons_of_mem _ hy))
      rwa [Valuation.ov_updTime θ i (qv i) xs uv qv (fun _ => rfl)] at this
    · intro h q
      refine (ih _).2 fun uv qv hok => ?_
      let qv' : TimepointVar → Rat := fun j => if QVar.time j ∈ xs then qv j else if j = i then q else θ.time j
      have := h uv qv' (fun y hy => hok y (by simpa using hy))
      rw [← Valuation.ov_updTime θ i q xs uv qv' (fun h1 => by simp [qv', h1])] at this
      have e : (θ.updTime i q).ov xs uv qv' = (θ.updTime i q).ov xs uv qv := by
        simp only [Valuation.ov]
        congr 1
        funext j; by_cases h1 : QVar.time j ∈ xs <;> simp [ovTime, h1, qv']
      rwa [e] at this

theorem sat_exChain (body : Formula) : ∀ (xs : List QVar) (θ : Valuation FN PN),
    Sat sig tr θ (exChain xs body) ↔
      ∃ (uv : Var → Msg FN PN) (qv : TimepointVar → Rat), DomOK sig xs uv ∧ Sat sig tr (θ.ov xs uv qv) body
  | [], θ => by
    simp only [exChain, List.foldr_nil, Valuation.ov_nil]
    exact ⟨fun h => ⟨θ.msg, θ.time, fun _ h => by simp at h, h⟩, fun ⟨_, _, _, h⟩ => h⟩
  | QVar.msg x :: xs, θ => by
    have ih := fun θ => sat_exChain body xs θ
    simp only [exChain, List.foldr_cons] at ih ⊢
    simp only [Sat]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨uv, qv, hok, hbody⟩ := (ih _).1 h
      let uv' : Var → Msg FN PN := fun y => if QVar.msg y ∈ xs then uv y else if y = x then u else θ.msg y
      refine ⟨uv', qv, ?_, ?_⟩
      · intro y hy
        by_cases h1 : QVar.msg y ∈ xs
        · simp only [uv', h1, ↓reduceIte]; exact hok y h1
        · have : y = x := by simpa [h1] using hy
          subst this; simp only [uv', h1, ↓reduceIte]; exact hu
      · rw [← Valuation.ov_updMsg θ x u xs uv' qv (fun h1 => by simp [uv', h1])]
        have e : (θ.updMsg x u).ov xs uv' qv = (θ.updMsg x u).ov xs uv qv := by
          simp only [Valuation.ov]
          congr 1
          funext y; by_cases h1 : QVar.msg y ∈ xs <;> simp [ovMsg, h1, uv']
        rw [e]; exact hbody
    · rintro ⟨uv, qv, hok, h⟩
      refine ⟨uv x, hok x (by simp), (ih _).2 ⟨uv, qv, fun y hy => hok y (List.mem_cons_of_mem _ hy), ?_⟩⟩
      rw [Valuation.ov_updMsg θ x (uv x) xs uv qv (fun _ => rfl)]
      exact h
  | QVar.time i :: xs, θ => by
    have ih := fun θ => sat_exChain body xs θ
    simp only [exChain, List.foldr_cons] at ih ⊢
    simp only [Sat]
    constructor
    · rintro ⟨q, h⟩
      obtain ⟨uv, qv, hok, hbody⟩ := (ih _).1 h
      let qv' : TimepointVar → Rat := fun j => if QVar.time j ∈ xs then qv j else if j = i then q else θ.time j
      refine ⟨uv, qv', fun y hy => hok y (by simpa using hy), ?_⟩
      rw [← Valuation.ov_updTime θ i q xs uv qv' (fun h1 => by simp [qv', h1])]
      have e : (θ.updTime i q).ov xs uv qv' = (θ.updTime i q).ov xs uv qv := by
        simp only [Valuation.ov]
        congr 1
        funext j; by_cases h1 : QVar.time j ∈ xs <;> simp [ovTime, h1, qv']
      rw [e]; exact hbody
    · rintro ⟨uv, qv, hok, h⟩
      refine ⟨qv i, (ih _).2 ⟨uv, qv, fun y hy => hok y (List.mem_cons_of_mem _ hy), ?_⟩⟩
      rw [Valuation.ov_updTime θ i (qv i) xs uv qv (fun _ => rfl)]
      exact h

end SemanticsChains

/-! ## Blocks of a formula -/

/-- The block of universal quantifiers at the start of a formula, and its body. -/
def openAll : Formula → List QVar × Formula
  | .all x g => ((openAll g).1.cons x, (openAll g).2)
  | f => ([], f)

def openEx : Formula → List QVar × Formula
  | .ex x g => ((openEx g).1.cons x, (openEx g).2)
  | f => ([], f)

theorem allChain_openAll : ∀ φ : Formula, allChain (openAll φ).1 (openAll φ).2 = φ
  | .all x g => by simp [openAll, allChain, List.foldr_cons]; exact allChain_openAll g
  | .action .. | .tless .. | .teq .. | .eq .. | .subterm .. | .true | .false | .not _ | .and .. | .or .. | .imp ..
  | .iff .. | .ex .. => rfl

theorem exChain_openEx : ∀ φ : Formula, exChain (openEx φ).1 (openEx φ).2 = φ
  | .ex x g => by simp [openEx, exChain, List.foldr_cons]; exact exChain_openEx g
  | .action .. | .tless .. | .teq .. | .eq .. | .subterm .. | .true | .false | .not _ | .and .. | .or .. | .imp ..
  | .iff .. | .all .. => rfl

theorem openAll_body_not_all : ∀ (φ : Formula) (y : QVar) (h : Formula), (openAll φ).2 ≠ .all y h
  | .all x g, y, h => by simp only [openAll]; exact openAll_body_not_all g y h
  | .action .., _, _ | .tless .., _, _ | .teq .., _, _ | .eq .., _, _ | .subterm .., _, _ | .true, _, _ | .false, _, _
  | .not _, _, _ | .and .., _, _ | .or .., _, _ | .imp .., _, _ | .iff .., _, _ | .ex .., _, _ => by
    simp [openAll]

theorem openEx_body_not_ex : ∀ (φ : Formula) (y : QVar) (h : Formula), (openEx φ).2 ≠ .ex y h
  | .ex x g, y, h => by simp only [openEx]; exact openEx_body_not_ex g y h
  | .action .., _, _ | .tless .., _, _ | .teq .., _, _ | .eq .., _, _ | .subterm .., _, _ | .true, _, _ | .false, _, _
  | .not _, _, _ | .and .., _, _ | .or .., _, _ | .imp .., _, _ | .iff .., _, _ | .all .., _, _ => by
    simp [openEx]

theorem allBlock_openAll : ∀ (xs : List QVar) (g : Formula),
    allBlock xs g = allBlock (xs ++ (openAll g).1) (openAll g).2
  | xs, .all y h => by
    rw [allBlock, allBlock_openAll (xs ++ [y]) h]; simp [openAll]
  | xs, .action .. | xs, .tless .. | xs, .teq .. | xs, .eq .. | xs, .subterm .. | xs, .true | xs, .false | xs, .not _
  | xs, .and .. | xs, .or .. | xs, .imp .. | xs, .iff .. | xs, .ex .. => by simp [openAll]

theorem exBlock_openEx : ∀ (xs : List QVar) (g : Formula),
    exBlock xs g = exBlock (xs ++ (openEx g).1) (openEx g).2
  | xs, .ex y h => by
    rw [exBlock, exBlock_openEx (xs ++ [y]) h]; simp [openEx]
  | xs, .action .. | xs, .tless .. | xs, .teq .. | xs, .eq .. | xs, .subterm .. | xs, .true | xs, .false | xs, .not _
  | xs, .and .. | xs, .or .. | xs, .imp .. | xs, .iff .. | xs, .all .. => by simp [openEx]

theorem sizeOf_openAll_lt (x : QVar) (g : Formula) : sizeOf (openAll (.all x g)).2 < sizeOf (Formula.all x g) := by
  have : ∀ φ : Formula, sizeOf (openAll φ).2 ≤ sizeOf φ := by
    intro φ
    induction φ with
    | all y h ih => simp only [openAll]; simp; omega
    | _ => simp [openAll]
  simp only [openAll]
  have := this g
  simp; omega

theorem sizeOf_openEx_lt (x : QVar) (g : Formula) : sizeOf (openEx (.ex x g)).2 < sizeOf (Formula.ex x g) := by
  have : ∀ φ : Formula, sizeOf (openEx φ).2 ≤ sizeOf φ := by
    intro φ
    induction φ with
    | ex y h ih => simp only [openEx]; simp; omega
    | _ => simp [openEx]
  simp only [openEx]
  have := this g
  simp; omega

/-! ## Free variables, terms and actions of blocks and conjuncts -/

theorem free_allChain (body : Formula) : ∀ (xs : List QVar) (v : QVar),
    v ∈ (allChain xs body).free ↔ v ∈ body.free ∧ v ∉ xs
  | [], v => by simp [allChain]
  | x :: xs, v => by
    simp only [allChain, List.foldr_cons, Formula.free, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_cons, not_or]
    have := free_allChain body xs v
    simp only [allChain] at this
    rw [this]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem free_exChain (body : Formula) : ∀ (xs : List QVar) (v : QVar),
    v ∈ (exChain xs body).free ↔ v ∈ body.free ∧ v ∉ xs
  | [], v => by simp [exChain]
  | x :: xs, v => by
    simp only [exChain, List.foldr_cons, Formula.free, List.mem_filter, bne_iff_ne, ne_eq,
      List.mem_cons, not_or]
    have := free_exChain body xs v
    simp only [exChain] at this
    rw [this]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem terms_allChain (body : Formula) : ∀ xs : List QVar, (allChain xs body).terms = body.terms
  | [] => rfl
  | x :: xs => by simp only [allChain, List.foldr_cons, Formula.terms]; exact terms_allChain body xs

theorem terms_exChain (body : Formula) : ∀ xs : List QVar, (exChain xs body).terms = body.terms
  | [] => rfl
  | x :: xs => by simp only [exChain, List.foldr_cons, Formula.terms]; exact terms_exChain body xs

theorem hasSubterm_allChain (body : Formula) : ∀ xs : List QVar,
    (allChain xs body).hasSubterm = body.hasSubterm
  | [] => rfl
  | x :: xs => by
    simp only [allChain, List.foldr_cons, Formula.hasSubterm]; exact hasSubterm_allChain body xs

theorem hasSubterm_exChain (body : Formula) : ∀ xs : List QVar,
    (exChain xs body).hasSubterm = body.hasSubterm
  | [] => rfl
  | x :: xs => by
    simp only [exChain, List.foldr_cons, Formula.hasSubterm]; exact hasSubterm_exChain body xs

theorem actions_allChain (body : Formula) : ∀ xs : List QVar, (allChain xs body).actions = body.actions
  | [] => rfl
  | x :: xs => by simp only [allChain, List.foldr_cons, Formula.actions]; exact actions_allChain body xs

theorem actions_exChain (body : Formula) : ∀ xs : List QVar, (exChain xs body).actions = body.actions
  | [] => rfl
  | x :: xs => by simp only [exChain, List.foldr_cons, Formula.actions]; exact actions_exChain body xs

theorem conjuncts_sub : ∀ (φ : Formula) (c : Formula), c ∈ φ.conjuncts →
    (∀ v ∈ c.free, v ∈ φ.free) ∧ (∀ t ∈ c.terms, t ∈ φ.terms) ∧ (∀ a ∈ c.actions, a ∈ φ.actions)
  | .and g h, c, hc => by
    simp only [Formula.conjuncts, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨h1, h2, h3⟩ := conjuncts_sub g c hc
      exact ⟨fun v hv => by simp [Formula.free, h1 v hv], fun t ht => by simp [Formula.terms, h2 t ht],
        fun a ha => by simp [Formula.actions, h3 a ha]⟩
    · obtain ⟨h1, h2, h3⟩ := conjuncts_sub h c hc
      exact ⟨fun v hv => by simp [Formula.free, h1 v hv], fun t ht => by simp [Formula.terms, h2 t ht],
        fun a ha => by simp [Formula.actions, h3 a ha]⟩
  | .action .., c, hc | .tless .., c, hc | .teq .., c, hc | .eq .., c, hc | .subterm .., c, hc | .true, c, hc
  | .false, c, hc | .not _, c, hc | .or .., c, hc | .imp .., c, hc | .iff .., c, hc | .all .., c, hc
  | .ex .., c, hc => by
    simp only [Formula.conjuncts, List.mem_singleton] at hc; subst hc
    exact ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- A formula with a conjunct that has an atom `s << t` has such an atom. -/
theorem conjuncts_hasSubterm : ∀ (φ : Formula) (c : Formula), c ∈ φ.conjuncts →
    c.hasSubterm = true → φ.hasSubterm = true
  | .and g h, c, hc => by
    simp only [Formula.conjuncts, List.mem_append] at hc
    intro hsub
    rcases hc with hc | hc
    · simp [Formula.hasSubterm, conjuncts_hasSubterm g c hc hsub]
    · simp [Formula.hasSubterm, conjuncts_hasSubterm h c hc hsub]
  | .action .., c, hc | .tless .., c, hc | .teq .., c, hc | .eq .., c, hc | .subterm .., c, hc | .true, c, hc
  | .false, c, hc | .not _, c, hc | .or .., c, hc | .imp .., c, hc | .iff .., c, hc | .all .., c, hc
  | .ex .., c, hc => by
    simp only [Formula.conjuncts, List.mem_singleton] at hc; subst hc
    exact id

theorem conjuncts_nfVars (sig : Signature) : ∀ (φ : Formula) (c : Formula), c ∈ φ.conjuncts →
    ∀ x ∈ c.nfVarsRec sig, x ∈ φ.nfVarsRec sig
  | .and g h, c, hc => by
    simp only [Formula.conjuncts, List.mem_append] at hc
    intro x hx
    simp only [Formula.nfVarsRec, List.mem_append]
    rcases hc with hc | hc
    · exact .inl (conjuncts_nfVars sig g c hc x hx)
    · exact .inr (conjuncts_nfVars sig h c hc x hx)
  | .action .., c, hc | .tless .., c, hc | .teq .., c, hc | .eq .., c, hc | .subterm .., c, hc | .true, c, hc
  | .false, c, hc | .not _, c, hc | .or .., c, hc | .imp .., c, hc | .iff .., c, hc | .all .., c, hc
  | .ex .., c, hc => by
    simp only [Formula.conjuncts, List.mem_singleton] at hc; subst hc
    exact fun _ h => h

/-- A variable below a normalised symbol in a guard is free in the guard. -/
theorem guard_nfVars_free [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) : ∀ (a : Formula), a.isGuard = true →
    ∀ x ∈ a.nfVarsRec sig, QVar.msg x ∈ a.free
  | .action fa i, _, x, hx => by
    simp only [Formula.nfVarsRec, List.mem_flatMap] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    simp only [Formula.free, List.mem_cons, termsQVars, List.mem_map, List.mem_flatMap]
    exact .inr ⟨x, ⟨t, ht, Term.nfVars_sub_vars t x hxt⟩, rfl⟩
  | .eq s t, _, x, hx => by
    simp only [Formula.nfVarsRec, List.mem_append] at hx
    simp only [Formula.free, termsQVars, List.mem_map, List.mem_flatMap]
    rcases hx with hx | hx
    · exact ⟨x, ⟨s, by simp, Term.nfVars_sub_vars s x hx⟩, rfl⟩
    · exact ⟨x, ⟨t, by simp, Term.nfVars_sub_vars t x hx⟩, rfl⟩
  | .teq .., _, x, hx => by simp [Formula.nfVarsRec] at hx
  | .tless .., h, _, _ | .subterm .., h, _, _ | .true, h, _, _ | .false, h, _, _ | .not _, h, _, _
  | .and .., h, _, _
  | .or .., h, _, _ | .imp .., h, _, _ | .iff .., h, _, _ | .all .., h, _, _ | .ex .., h, _, _ => by
    simp [Formula.isGuard] at h

theorem dsl_conjuncts_semantics [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] (sig : Signature) (actAt : Nat → LAction DFact → Prop)
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) :
    ∀ (φ : Formula), φ.dsl sig actAt ρ τ → ∀ c ∈ φ.conjuncts, c.dsl sig actAt ρ τ
  | .and g h, hφ, c, hc => by
    simp only [Formula.conjuncts, List.mem_append] at hc
    simp only [Formula.dsl] at hφ
    rcases hc with hc | hc
    · exact dsl_conjuncts_semantics sig actAt ρ τ g hφ.1 c hc
    · exact dsl_conjuncts_semantics sig actAt ρ τ h hφ.2 c hc
  | .action .., hφ, c, hc | .tless .., hφ, c, hc | .teq .., hφ, c, hc | .eq .., hφ, c, hc | .subterm .., hφ, c, hc
  | .true, hφ, c, hc | .false, hφ, c, hc | .not _, hφ, c, hc | .or .., hφ, c, hc | .imp .., hφ, c, hc
  | .iff .., hφ, c, hc | .all .., hφ, c, hc | .ex .., hφ, c, hc => by
    simp only [Formula.conjuncts, List.mem_singleton] at hc; subst hc; exact hφ

theorem sat_conjuncts {FN PN : Type} [PubConst PN] (sig : Signature) (tr : Trace FN PN sig.equations)
    (θ : Valuation FN PN) :
    ∀ (φ : Formula), Sat sig tr θ φ → ∀ c ∈ φ.conjuncts, Sat sig tr θ c
  | .and g h, hφ, c, hc => by
    simp only [Formula.conjuncts, List.mem_append] at hc
    simp only [Sat] at hφ
    rcases hc with hc | hc
    · exact sat_conjuncts sig tr θ g hφ.1 c hc
    · exact sat_conjuncts sig tr θ h hφ.2 c hc
  | .action .., hφ, c, hc | .tless .., hφ, c, hc | .teq .., hφ, c, hc | .eq .., hφ, c, hc | .subterm .., hφ, c, hc
  | .true, hφ, c, hc | .false, hφ, c, hc | .not _, hφ, c, hc | .or .., hφ, c, hc | .imp .., hφ, c, hc
  | .iff .., hφ, c, hc | .all .., hφ, c, hc | .ex .., hφ, c, hc => by
    simp only [Formula.conjuncts, List.mem_singleton] at hc; subst hc; exact hφ

/-! ## Corresponding traces -/

section Corr

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- Two lists related elementwise. -/
inductive ListRel {α β : Type} (r : α → β → Prop) : List α → List β → Prop
  | nil : ListRel r [] []
  | cons {a b as bs} : r a b → ListRel r as bs → ListRel r (a :: as) (b :: bs)

theorem ListRel.length_eq {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel r as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ListRel.get {α β : Type} {r : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel r as bs) (k : Nat) (h1 : k < as.length) (h2 : k < bs.length) : r as[k] bs[k] := by
  induction h generalizing k with
  | nil => simp at h1
  | cons hab _ ih =>
    cases k with
    | zero => simpa using hab
    | succ k => simpa using ih k (by simpa using h1) (by simpa using h2)

theorem ListRel.of_get {α β : Type} {r : α → β → Prop} : ∀ {as : List α} {bs : List β},
    as.length = bs.length → (∀ k (h1 : k < as.length) (h2 : k < bs.length), r as[k] bs[k]) →
    ListRel r as bs
  | [], [], _, _ => .nil
  | a :: as, b :: bs, hl, h => by
    refine .cons ?_ (ListRel.of_get (by simpa using hl) (fun k h1 h2 => ?_))
    · have := h 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this
      exact this
    · have := h (k + 1) (by simpa using h1) (by simpa using h2)
      simp only [List.getElem_cons_succ] at this
      exact this
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- A semantics class and a value correspond (under the renaming `ν`): the class is that of a
    message built from the signature, and the value is the value of that message. -/
def VRel (sig : Signature) (ν : FV → FV) (c : MsgE FV PV sig.equations) (b : Bytes) : Prop :=
  ∃ m : M, m.Built sig ∧ c = m.cls sig.equations ∧ vl sig ν m = b

/-- An action of the DSL's trace and an action of the semantics trace correspond. -/
def ActRel (sig : Signature) (ν : FV → FV) :
    LAction DFact → GFact FV PV sig.equations → Prop
  | .K b, f => f.name = "K" ∧ f.persistent = false ∧ ∃ c, f.args = [c] ∧ VRel sig ν c b
  | .user a, f => f.name = a.name ∧ f.persistent = a.persistent ∧
      ListRel (VRel sig ν) f.args a.args

/-- Index `i` of the list is an event. -/
def IsEv (es : List Entry) (i : Nat) : Prop := ∃ ri, es[i]? = some (Entry.ev ri)

/-- The list `es` and the semantics trace `tr` correspond, with the event at index `i` at
    position `pos i`. -/
structure CorrAt (sig : Signature) (ν : FV → FV) (es : List Entry)
    (tr : Trace FV PV sig.equations) (pos : Nat → Nat) : Prop where
  mono : ∀ i j : Nat, IsEv es i → IsEv es j → i < j → pos i < pos j
  idx : ∀ i : Nat, IsEv es i → Semantics.idx tr (pos i)
  acts : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (Entry.ev ri) → ∀ f,
    tr.at (pos i) f ↔ ∃ a ∈ RuleInstance.actions ri, ActRel sig ν a f
  total : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (Entry.ev ri) →
    ∀ a ∈ RuleInstance.actions ri, ∃ f, ActRel sig ν a f
  onto : ∀ (k : Nat) f, Semantics.idx tr k → tr.at k f → ∃ i, IsEv es i ∧ pos i = k
  plain : ∀ (i : Nat) (ri : RuleInstance DFact), es[i]? = some (Entry.ev ri) → ∀ (u : DFact), LAction.user u ∈ RuleInstance.actions ri →
    u.name ≠ "K"

/-- The correspondence of the values of variables. -/
def ValRel (sig : Signature) (ν : FV → FV) (es : List Entry) (pos : Nat → Nat)
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV) : QVar → Prop
  | .msg x => ρ x = vl sig ν (θ.msg x)
  | .time i => IsEv es (τ i) ∧ θ.time i = ((pos (τ i) : Nat) : Rat)

/-- The fragment's conditions on the terms and actions of a formula; and a formula with an
    atom `s << t` has a signature on which `<<` is in the fragment (`subtermInFragment`). -/
def FormOK (sig : Signature) (φ : Formula) : Prop :=
  (∀ t ∈ φ.terms, Term.declared sig t = true ∧ Term.irreducible sig t = true) ∧
  (∀ fa ∈ φ.actions, fa.name = "K" → fa.args.length = 1 ∧ fa.persistent = false) ∧
  (φ.hasSubterm = true → subtermInFragment sig = true)

theorem FormOK.mono {sig : Signature} {φ ψ : Formula} (h : FormOK sig φ)
    (ht : ∀ t ∈ ψ.terms, t ∈ φ.terms) (ha : ∀ a ∈ ψ.actions, a ∈ φ.actions)
    (hsb : ψ.hasSubterm = true → φ.hasSubterm = true) : FormOK sig ψ :=
  ⟨fun t htt => h.1 t (ht t htt), fun a haa => h.2.1 a (ha a haa), fun hsub => h.2.2 (hsb hsub)⟩

variable {sig : Signature} {ν : FV → FV}

open Tamarin.Semantics.Term in
theorem _root_.Tamarin.Semantics.Term.ev_congr (ρ ρ' : Var → Bytes) :
    ∀ t : TheoryTerm, (∀ x ∈ t.vars, ρ x = ρ' x) → t.ev sig ρ = t.ev sig ρ' := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro h; simp [Term.ev, h x (by simp [Term.vars_var])]
  | hconst s => intro _; simp [Term.ev]
  | happ f args ih =>
    intro h
    simp only [Term.ev, Term.evs_map]
    congr 1
    exact List.map_congr_left fun a ha => ih a ha fun x hx =>
      h x (by simp only [Term.vars_app, List.mem_flatMap]; exact ⟨a, ha, hx⟩)

/-- A valuation that respects sorts gives a variable of sort `nat` a number. -/
theorem isNat_of_respects {θ : Valuation FV PV} (hθ : θ.RespectsSorts sig) {x : Var} (hs : x.sort = .nat) :
    (θ.msg x).IsNat := by
  have := hθ x; rwa [hs] at this

open Tamarin.Semantics.Term in
/-- Under related valuations, the value of a term is the value of its instance. -/
theorem _root_.Tamarin.Semantics.Term.ev_rel (hn : NatSyms sig) (ρ : Var → Bytes) {θ : Valuation FV PV} (hθ : θ.RespectsSorts sig)
    (t : TheoryTerm) (hd : Term.declared sig t = true)
    (h : ∀ x ∈ t.vars, ρ x = vl sig ν (θ.msg x)) : t.ev sig ρ = vl sig ν (t.inst θ.msg) := by
  rw [Term.ev_congr ρ (fun x => vl sig ν (θ.msg x)) t h]
  exact Term.vl_inst hn θ.msg t hd (fun x _ hs => isNat_of_respects hθ hs)

open Tamarin.Semantics.Term in
/-- A declared term whose variables have values of messages built from the signature, and
    those of sort `nat` numbers, has the value of such a message. -/
theorem _root_.Tamarin.Semantics.Term.image (hn : NatSyms sig) (ρ : Var → Bytes) (t : TheoryTerm) (hd : Term.declared sig t = true)
    (h : ∀ x ∈ t.vars, ∃ u, u.Built sig ∧ ρ x = vl sig ν u)
    (hS : ∀ x ∈ t.vars, x.sort = .nat → isNat (ρ x) = true) :
    ∃ m, m.Built sig ∧ t.ev sig ρ = vl sig ν m := by
  classical
  let θ : GSubst FV PV := fun x =>
    if x.sort = .nat then
      (if hx : ∃ u : M, vl sig ν u = ρ x ∧ u.IsNat then hx.choose else .app "%1" [])
    else if hx : ∃ u, u.Built sig ∧ ρ x = vl sig ν u then hx.choose else .pub ByteArray.empty
  have hex : ∀ x ∈ t.vars, x.sort = .nat → ∃ u : M, vl sig ν u = ρ x ∧ u.IsNat := fun x hx hs =>
    exists_vl_of_isNat (Term.declared_vars t hd x hx hs) (hS x hx hs)
  have hθn : ∀ x ∈ t.vars, x.sort = .nat → (θ x).IsNat := by
    intro x hx hs
    simp only [θ, if_pos hs, dif_pos (hex x hx hs)]
    exact (hex x hx hs).choose_spec.2
  have hθb : ∀ x ∈ t.vars, x.sort ≠ .nat → (θ x).Built sig := by
    intro x hx hs
    simp only [θ, if_neg hs, dif_pos (h x hx)]
    exact (h x hx).choose_spec.1
  refine ⟨t.inst θ, Term.inst_built_of_vars hn t hd hθb hθn, ?_⟩
  rw [← Term.vl_inst hn θ t hd hθn]
  apply Term.ev_congr
  intro x hx
  by_cases hs : x.sort = .nat
  · simp only [θ, if_pos hs, dif_pos (hex x hx hs)]; exact (hex x hx hs).choose_spec.1.symm
  · simp only [θ, if_neg hs, dif_pos (h x hx)]; exact (h x hx).choose_spec.2

theorem termsQVars_sub {ts ts' : List TheoryTerm} (h : ∀ t ∈ ts, t ∈ ts') :
    ∀ v ∈ termsQVars ts, v ∈ termsQVars ts' := by
  intro v hv
  simp only [termsQVars, List.mem_map, List.mem_flatMap] at hv ⊢
  obtain ⟨x, ⟨u, hu, hx⟩, rfl⟩ := hv
  exact ⟨x, ⟨u, h u hu, hx⟩, rfl⟩

theorem mem_termsQVars {ts : List TheoryTerm} {v : QVar} (h : v ∈ termsQVars ts) :
    ∃ x, v = .msg x ∧ ∃ t ∈ ts, x ∈ t.vars := by
  simp only [termsQVars, List.mem_map, List.mem_flatMap] at h
  obtain ⟨x, ⟨t, ht, hx⟩, rfl⟩ := h
  exact ⟨x, rfl, t, ht, hx⟩

variable {es : List Entry} {tr : Trace FV PV sig.equations} {pos : Nat → Nat}

theorem CorrAt.pos_inj (hc : CorrAt sig ν es tr pos) {i j : Nat} (hi : IsEv es i) (hj : IsEv es j)
    (h : pos i = pos j) : i = j := by
  rcases Nat.lt_trichotomy i j with hl | he | hg
  · exact absurd h (Nat.ne_of_lt (hc.mono i j hi hj hl))
  · exact he
  · exact absurd h.symm (Nat.ne_of_lt (hc.mono j i hj hi hg))

theorem CorrAt.pos_lt_iff (hc : CorrAt sig ν es tr pos) {i j : Nat} (hi : IsEv es i) (hj : IsEv es j) :
    pos i < pos j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with hl | he | hg
    · exact hl
    · subst he; exact absurd h (Nat.lt_irrefl _)
    · exact absurd (hc.mono j i hj hi hg) (Nat.lt_asymm h)
  · exact hc.mono i j hi hj

/-! ### The guard lemmas -/

/-- What a guard determines on the DSL's side: a message variable has the value of a
    message built from the signature, a timepoint variable is an event. -/
def DetD (sig : Signature) (ν : FV → FV) (es : List Entry) (ρ : Var → Bytes) (τ : TimepointVar → Nat) :
    QVar → Prop
  | .msg x => ∃ u, u.Built sig ∧ ρ x = vl sig ν u
  | .time i => IsEv es (τ i)

/-- On the semantics side: a timepoint variable is the position of an event. -/
def DetB (es : List Entry) (pos : Nat → Nat) (θ : Valuation FV PV) : QVar → Prop
  | .msg _ => True
  | .time i => ∃ n, IsEv es n ∧ θ.time i = ((pos n : Nat) : Rat)

theorem mem_minus {ug vs : List QVar} {v : QVar} :
    v ∈ remainingUnguarded.minus ug vs ↔ v ∈ ug ∧ v ∉ vs := by
  simp [remainingUnguarded.minus]

theorem not_mem_minus {ug vs : List QVar} {v : QVar} (h : v ∉ remainingUnguarded.minus ug vs) :
    v ∉ ug ∨ v ∈ vs := by
  by_cases hv : v ∈ vs
  · exact .inr hv
  · exact .inl fun hu => h (mem_minus.2 ⟨hu, hv⟩)

theorem covered_iff {vs ug : List QVar} :
    remainingUnguarded.covered vs ug = true ↔ ∀ v ∈ vs, v ∉ ug := by
  simp [remainingUnguarded.covered]

/-! ### Variables of sort `nat`

  A term with a variable of sort `nat` belongs to a theory with the built-in
  `natural-numbers` (`Term.declared`). The free message variables of a formula occur in its
  terms, and so do the variables of a guarded block, each in a guard. So a variable of sort
  `nat` that the proof meets is one of a theory with the built-in. -/

/-- A free message variable of a formula occurs in one of its terms. -/
theorem free_msg_terms : ∀ (φ : Formula) (x : Var), QVar.msg x ∈ φ.free → ∃ t ∈ φ.terms, x ∈ t.vars
  | .action fa i, x, h => by
    simp only [Formula.free, List.mem_cons, reduceCtorEq, false_or] at h
    obtain ⟨y, hy, t, ht, hx⟩ := mem_termsQVars h
    cases hy
    exact ⟨t, by simpa [Formula.terms] using ht, hx⟩
  | .eq s t, x, h | .subterm s t, x, h => by
    simp only [Formula.free] at h
    obtain ⟨y, hy, u, hu, hx⟩ := mem_termsQVars h
    cases hy
    exact ⟨u, by simpa [Formula.terms] using hu, hx⟩
  | .tless .., x, h | .teq .., x, h | .true, x, h | .false, x, h => by simp [Formula.free] at h
  | .not g, x, h => by
    obtain ⟨t, ht, hx⟩ := free_msg_terms g x (by simpa [Formula.free] using h)
    exact ⟨t, by simpa [Formula.terms] using ht, hx⟩
  | .and g k, x, h | .or g k, x, h | .imp g k, x, h | .iff g k, x, h => by
    simp only [Formula.free, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨t, ht, hx⟩ := free_msg_terms g x h
      exact ⟨t, by simp [Formula.terms, ht], hx⟩
    · obtain ⟨t, ht, hx⟩ := free_msg_terms k x h
      exact ⟨t, by simp [Formula.terms, ht], hx⟩
  | .all y g, x, h | .ex y g, x, h => by
    simp only [Formula.free, List.mem_filter] at h
    obtain ⟨t, ht, hx⟩ := free_msg_terms g x h.1
    exact ⟨t, by simpa [Formula.terms] using ht, hx⟩

/-- A free message variable of sort `nat` of a formula of the fragment: the theory has the
    built-in `natural-numbers`. -/
theorem FormOK.free_nat {φ : Formula} (h : FormOK sig φ) {x : Var} (hx : QVar.msg x ∈ φ.free) :
    x.sort = .nat → sig.nat = true := by
  obtain ⟨t, ht, hxt⟩ := free_msg_terms φ x hx
  exact Term.declared_vars t (h.1 t ht).1 x hxt

/-- A variable that Tamarin's check counts as guarded is free in one of the guards. -/
theorem remainingUnguarded_go_free : ∀ (atoms : List Formula) (ug : List QVar),
    remainingUnguarded.go ug atoms = [] → ∀ v ∈ ug, ∃ a ∈ atoms, v ∈ a.free
  | [], ug, h, v, hv => by
    simp only [remainingUnguarded.go] at h
    subst h; simp at hv
  | a :: rest, ug, h, v, hv => by
    have next : ∀ ug' : List QVar, remainingUnguarded.go ug' rest = [] → v ∈ ug' →
        ∃ b ∈ a :: rest, v ∈ b.free := fun ug' h' hv' => by
      obtain ⟨b, hb, hvb⟩ := remainingUnguarded_go_free rest ug' h' v hv'
      exact ⟨b, List.mem_cons_of_mem _ hb, hvb⟩
    cases a with
    | action fa i =>
      simp only [remainingUnguarded.go] at h
      by_cases hin : v ∈ QVar.time i :: termsQVars fa.args
      · exact ⟨_, List.mem_cons_self .., by simpa [Formula.free] using hin⟩
      · exact next _ h (mem_minus.2 ⟨hv, hin⟩)
    | eq s t =>
      simp only [remainingUnguarded.go] at h
      by_cases hin : v ∈ termsQVars [s, t]
      · exact ⟨_, List.mem_cons_self .., by simpa [Formula.free] using hin⟩
      · have hs' : v ∉ termsQVars [s] := fun hm =>
          hin (termsQVars_sub (fun u hu => by simp at hu; simp [hu]) v hm)
        have ht' : v ∉ termsQVars [t] := fun hm =>
          hin (termsQVars_sub (fun u hu => by simp at hu; simp [hu]) v hm)
        refine next _ h ?_
        simp only [remainingUnguarded.eqn]
        split
        · exact mem_minus.2 ⟨hv, ht'⟩
        · split
          · exact mem_minus.2 ⟨hv, hs'⟩
          · exact hv
    | teq i j =>
      simp only [remainingUnguarded.go] at h
      by_cases hin : v ∈ [QVar.time i, QVar.time j]
      · exact ⟨_, List.mem_cons_self .., by simpa [Formula.free] using hin⟩
      · have hi' : v ∉ [QVar.time i] := fun hm => hin (by simp at hm; simp [hm])
        have hj' : v ∉ [QVar.time j] := fun hm => hin (by simp at hm; simp [hm])
        refine next _ h ?_
        simp only [remainingUnguarded.eqn]
        split
        · exact mem_minus.2 ⟨hv, hj'⟩
        · split
          · exact mem_minus.2 ⟨hv, hi'⟩
          · exact hv
    | _ =>
      simp only [remainingUnguarded.go] at h
      exact next _ h hv

/-- A message variable of sort `nat` of a guarded block over a formula of the fragment: the
    theory has the built-in. The variable occurs in a guard, a conjunct of the formula. -/
theorem block_nat {xs : List QVar} {A : Formula} (hokA : FormOK sig A)
    (hrem : remainingUnguarded xs (A.conjuncts.filter Formula.isGuard) = []) :
    ∀ y, QVar.msg y ∈ xs → y.sort = .nat → sig.nat = true := by
  intro y hy
  obtain ⟨a, ha, hya⟩ := remainingUnguarded_go_free _ xs hrem _ hy
  have hmem : a ∈ A.conjuncts := by
    simp only [List.mem_append, List.mem_filter] at ha
    rcases ha with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  exact hokA.free_nat ((conjuncts_sub A a hmem).1 _ hya)

variable (hs : SigOK sig) (hν : Inj ν) (hc : CorrAt sig ν es tr pos)
include hs hν hc

/-- A DSL action atom that holds determines its variables. -/
theorem action_det (fa : Fact TheoryTerm) (i : TimepointVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat)
    (hok : FormOK sig (.action fa i))
    (hN : ∀ x ∈ (Formula.action fa i).nfVarsRec sig, IsNormal sig (ρ x))
    (hS : ∀ x, QVar.msg x ∈ (Formula.action fa i).free → x.sort = .nat → isNat (ρ x) = true)
    (h : (Formula.action fa i).dsl sig (ActionAtL es) ρ τ) :
    ∀ v ∈ (Formula.action fa i).free, DetD sig ν es ρ τ v := by
  have hirr : ∀ t ∈ fa.args, Term.irreducible sig t = true := fun t ht => (hok.1 t (by simpa [Formula.terms] using ht)).2
  have hfa := hok.2.1 fa (by simp [Formula.actions])
  simp only [Formula.dsl] at h
  -- the event and the values of the arguments
  have key : IsEv es (τ i) ∧ ∀ t ∈ fa.args, ∃ m, m.Built sig ∧ t.ev sig ρ = vl sig ν m := by
    split at h
    · next hK =>
      obtain ⟨ri, hri, hmem⟩ := h
      obtain ⟨f, hf⟩ := hc.total _ ri hri _ hmem
      obtain ⟨-, -, c, -, m, hmb, -, hm⟩ := hf
      obtain ⟨hlen, -⟩ := hfa hK
      refine ⟨⟨ri, hri⟩, fun t ht => ⟨m, hmb, ?_⟩⟩
      match hargs : fa.args, hlen with
      | [t0], _ =>
        rw [hargs] at ht
        simp at ht; subst ht
        simp [hargs] at hm
        exact hm.symm
    · obtain ⟨ri, hri, hmem⟩ := h
      obtain ⟨f, hf⟩ := hc.total _ ri hri _ hmem
      obtain ⟨-, -, hf2⟩ := hf
      refine ⟨⟨ri, hri⟩, fun t ht => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      have hlen := hf2.length_eq
      simp only [List.length_map] at hlen
      obtain ⟨m, hmb, -, hm⟩ := hf2.get k (by omega) (by simp; omega)
      exact ⟨m, hmb, by simpa using hm.symm⟩
  intro v hv
  simp only [Formula.free, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact key.1
  · obtain ⟨x, rfl, t, ht, hx⟩ := mem_termsQVars hv
    exact Term.vars_image hs hν ρ t (hok.1 t (by simpa [Formula.terms] using ht)).1 (hirr t ht)
      (fun y hy => hN y (by simp only [Formula.nfVarsRec, List.mem_flatMap]; exact ⟨t, ht, hy⟩))
      (fun y hy => hS y (List.mem_cons_of_mem _ (List.mem_map.2 ⟨y, List.mem_flatMap.2 ⟨t, ht, hy⟩, rfl⟩)))
      (key.2 t ht) x hx

/-- **The guard lemma, DSL side.** If the guards of a block hold, the variables that
    Tamarin's check counts as guarded are determined. -/
theorem guards_det_dsl (ρ : Var → Bytes) (τ : TimepointVar → Nat) (R : QVar → Prop) :
    ∀ (atoms : List Formula) (ug : List QVar),
    (∀ a ∈ atoms, a.dsl sig (ActionAtL es) ρ τ) →
    (∀ a ∈ atoms, FormOK sig a) →
    (∀ a ∈ atoms, ∀ x ∈ a.nfVarsRec sig, IsNormal sig (ρ x)) →
    (∀ a ∈ atoms, ∀ x, QVar.msg x ∈ a.free → x.sort = .nat → isNat (ρ x) = true) →
    (∀ a ∈ atoms, ∀ v ∈ a.free, R v) →
    (∀ v, R v → v ∉ ug → DetD sig ν es ρ τ v) →
    ∀ v, R v → v ∉ remainingUnguarded.go ug atoms → DetD sig ν es ρ τ v
  | [], ug, _, _, _, _, _, hinv => by simpa [remainingUnguarded.go] using hinv
  | a :: rest, ug, hhold, hok, hN, hS, hR, hinv => by
    have hN' := fun b hb => hN b (List.mem_cons_of_mem _ hb)
    have hS' := fun b hb => hS b (List.mem_cons_of_mem _ hb)
    have haS := hS a (by simp)
    have haN := hN a (by simp)
    have hhold' := fun b hb => hhold b (List.mem_cons_of_mem _ hb)
    have hok' := fun b hb => hok b (List.mem_cons_of_mem _ hb)
    have hR' := fun b hb => hR b (List.mem_cons_of_mem _ hb)
    have ha := hhold a (by simp)
    have haok := hok a (by simp)
    have haR := hR a (by simp)
    cases a with
    | action fa i =>
      simp only [remainingUnguarded.go]
      refine guards_det_dsl ρ τ R rest _ hhold' hok' hN' hS' hR' ?_
      intro v hv hnot
      replace hnot := not_mem_minus hnot
      rcases hnot with hnot | hin
      · exact hinv v hv hnot
      · exact action_det hs hν hc fa i ρ τ haok haN haS ha v (by simpa [Formula.free] using hin)
    | eq s t =>
      simp only [remainingUnguarded.go]
      refine guards_det_dsl ρ τ R rest _ hhold' hok' hN' hS' hR' ?_
      simp only [Formula.dsl] at ha
      have hirr : Term.irreducible sig s = true ∧ Term.irreducible sig t = true :=
        ⟨(haok.1 s (by simp [Formula.terms])).2, (haok.1 t (by simp [Formula.terms])).2⟩
      have hdecl : Term.declared sig s = true ∧ Term.declared sig t = true :=
        ⟨(haok.1 s (by simp [Formula.terms])).1, (haok.1 t (by simp [Formula.terms])).1⟩
      have hSv : ∀ u ∈ [s, t], ∀ x ∈ u.vars, x.sort = .nat → isNat (ρ x) = true := fun u hu x hx =>
        haS x (List.mem_map.2 ⟨x, List.mem_flatMap.2 ⟨u, hu, hx⟩, rfl⟩)
      have det_side : ∀ (u w : TheoryTerm), u ∈ [s, t] → w ∈ [s, t] → u.ev sig ρ = w.ev sig ρ →
          Term.declared sig u = true →
          Term.declared sig w = true → (∀ x ∈ w.nfVars sig, IsNormal sig (ρ x)) →
          Term.irreducible sig w = true →
          (∀ v ∈ termsQVars [u], v ∉ ug) → (∀ v ∈ termsQVars [u], R v) →
          ∀ v ∈ termsQVars [w], DetD sig ν es ρ τ v := by
        intro u w hus hws huw hud hwd hwN hw hcov hRu v hv
        have hu : ∃ m, m.Built sig ∧ u.ev sig ρ = vl sig ν m := by
          refine Term.image hs.natsyms ρ u hud (fun x hx => ?_) (hSv u hus)
          have hq : QVar.msg x ∈ termsQVars [u] := by simp [termsQVars, hx]
          exact hinv _ (hRu _ hq) (hcov _ hq)
        obtain ⟨x, rfl, w', hw', hx⟩ := mem_termsQVars hv
        have hw'' : w' = w := by simpa using hw'
        subst w'
        obtain ⟨m, hmb, hm⟩ := hu
        exact Term.vars_image hs hν ρ w hwd hw hwN (hSv w hws) ⟨m, hmb, huw ▸ hm⟩ x hx
      have hRs : ∀ v ∈ termsQVars [s], R v := fun v hv =>
        haR v (termsQVars_sub (fun u hu => by simp at hu; simp [hu]) v hv)
      have hRt : ∀ v ∈ termsQVars [t], R v := fun v hv =>
        haR v (termsQVars_sub (fun u hu => by simp at hu; simp [hu]) v hv)
      intro v hv hnot
      simp only [remainingUnguarded.eqn] at hnot
      split at hnot
      · next hcov =>
        replace hnot := not_mem_minus hnot
        rcases hnot with hnot | hin
        · exact hinv v hv hnot
        · exact det_side s t (by simp) (by simp) ha hdecl.1 hdecl.2
            (fun x hx => haN x (by simp [Formula.nfVarsRec, hx])) hirr.2 (covered_iff.1 hcov) hRs v hin
      · split at hnot
        · next hcov =>
          replace hnot := not_mem_minus hnot
          rcases hnot with hnot | hin
          · exact hinv v hv hnot
          · exact det_side t s (by simp) (by simp) ha.symm hdecl.2 hdecl.1
              (fun x hx => haN x (by simp [Formula.nfVarsRec, hx])) hirr.1 (covered_iff.1 hcov) hRt v hin
        · exact hinv v hv hnot
    | teq i j =>
      simp only [remainingUnguarded.go]
      refine guards_det_dsl ρ τ R rest _ hhold' hok' hN' hS' hR' ?_
      simp only [Formula.dsl] at ha
      intro v hv hnot
      simp only [remainingUnguarded.eqn] at hnot
      split at hnot
      · next hcov =>
        replace hnot := not_mem_minus hnot
        rcases hnot with hnot | hin
        · exact hinv v hv hnot
        · simp at hin; subst hin
          have := hinv (.time i) (haR _ (by simp [Formula.free])) ((covered_iff.1 hcov) _ (by simp))
          simp only [DetD] at this ⊢; rw [← ha]; exact this
      · split at hnot
        · next hcov =>
          replace hnot := not_mem_minus hnot
          rcases hnot with hnot | hin
          · exact hinv v hv hnot
          · simp at hin; subst hin
            have := hinv (.time j) (haR _ (by simp [Formula.free])) ((covered_iff.1 hcov) _ (by simp))
            simp only [DetD] at this ⊢; rw [ha]; exact this
        · exact hinv v hv hnot
    | _ =>
      simp only [remainingUnguarded.go]
      exact guards_det_dsl ρ τ R rest ug hhold' hok' hN' hS' hR' hinv

/-- **The guard lemma, semantics side**, for timepoints: if the guards of a block hold in the
    semantics trace, its guarded timepoint variables are positions of events. -/
theorem guards_det_semantics (θ : Valuation FV PV) (R : QVar → Prop) :
    ∀ (atoms : List Formula) (ug : List QVar),
    (∀ a ∈ atoms, Sat sig tr θ a) →
    (∀ a ∈ atoms, ∀ v ∈ a.free, R v) →
    (∀ v, R v → v ∉ ug → DetB es pos θ v) →
    ∀ v, R v → v ∉ remainingUnguarded.go ug atoms → DetB es pos θ v
  | [], ug, _, _, hinv => by simpa [remainingUnguarded.go] using hinv
  | a :: rest, ug, hhold, hR, hinv => by
    have hhold' := fun b hb => hhold b (List.mem_cons_of_mem _ hb)
    have hR' := fun b hb => hR b (List.mem_cons_of_mem _ hb)
    have ha := hhold a (by simp)
    have haR := hR a (by simp)
    cases a with
    | action fa i =>
      simp only [remainingUnguarded.go]
      refine guards_det_semantics θ R rest _ hhold' hR' ?_
      intro v hv hnot
      replace hnot := not_mem_minus hnot
      rcases hnot with hnot | hin
      · exact hinv v hv hnot
      · simp only [List.mem_cons] at hin
        rcases hin with rfl | hin
        · obtain ⟨k, hk, hidx, hat⟩ := ha
          obtain ⟨n, hn, rfl⟩ := hc.onto k _ hidx hat
          exact ⟨n, hn, hk⟩
        · obtain ⟨x, rfl, -⟩ := mem_termsQVars hin
          trivial
    | eq s t =>
      simp only [remainingUnguarded.go]
      refine guards_det_semantics θ R rest _ hhold' hR' ?_
      intro v hv hnot
      simp only [remainingUnguarded.eqn] at hnot
      split at hnot
      · replace hnot := not_mem_minus hnot
        rcases hnot with hnot | hin
        · exact hinv v hv hnot
        · obtain ⟨x, rfl, -⟩ := mem_termsQVars hin; trivial
      · split at hnot
        · replace hnot := not_mem_minus hnot
          rcases hnot with hnot | hin
          · exact hinv v hv hnot
          · obtain ⟨x, rfl, -⟩ := mem_termsQVars hin; trivial
        · exact hinv v hv hnot
    | teq i j =>
      simp only [remainingUnguarded.go]
      refine guards_det_semantics θ R rest _ hhold' hR' ?_
      simp only [Sat] at ha
      intro v hv hnot
      simp only [remainingUnguarded.eqn] at hnot
      split at hnot
      · next hcov =>
        replace hnot := not_mem_minus hnot
        rcases hnot with hnot | hin
        · exact hinv v hv hnot
        · simp at hin; subst hin
          obtain ⟨n, hn, he⟩ := hinv (.time i) (haR _ (by simp [Formula.free])) ((covered_iff.1 hcov) _ (by simp))
          exact ⟨n, hn, ha ▸ he⟩
      · split at hnot
        · next hcov =>
          replace hnot := not_mem_minus hnot
          rcases hnot with hnot | hin
          · exact hinv v hv hnot
          · simp at hin; subst hin
            obtain ⟨n, hn, he⟩ := hinv (.time j) (haR _ (by simp [Formula.free])) ((covered_iff.1 hcov) _ (by simp))
            exact ⟨n, hn, ha.symm ▸ he⟩
        · exact hinv v hv hnot
    | _ =>
      simp only [remainingUnguarded.go]
      exact guards_det_semantics θ R rest ug hhold' hR' hinv

end Corr

/-! ## Atoms and sorts -/

section Atoms

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}
variable {es : List Entry} {tr : Trace FV PV sig.equations} {pos : Nat → Nat}

theorem isPub_pv (l : PV) : isPub (pv l) = true := by
  simp [isPub, pv, Literal.bytesToLiteral_literalToBytes]

theorem isFresh_fv (n : FV) : isFresh (fv n) = true := by
  simp [isFresh, fv, freshValue, BytesView.view?_pack]

/-- The value of a message of the domain of a variable passes the guard of the DSL's
    quantifier: the value of a message built from the signature is a normal form. -/
theorem qok_of_dom {N : List Var} {y : Var} {u : M} (hn : NatSyms sig) (hy : y.sort = .nat → sig.nat = true)
    (h : InDomain sig y.sort u) : QOK sig N y (vl sig ν u) := by
  unfold QOK
  cases hs : y.sort with
  | nat => rw [hs] at h; exact isNat_vl (hy hs) h
  | msg => rw [hs] at h; exact fun _ => isNormal_mval hn h.ren
  | pub =>
    rw [hs] at h; obtain ⟨p, rfl⟩ := h; simp only [vl_pub]
    exact isPubOf_pvOf sig p
  | fresh => rw [hs] at h; obtain ⟨n, rfl⟩ := h; simp only [vl_fresh]; exact isFresh_fv _

/-- A valuation that respects sorts gives every variable a message built from the signature;
    a number is built from the signature of a theory with the built-in `natural-numbers`. -/
theorem built_of_respects {θ : Valuation FV PV} (hθ : θ.RespectsSorts sig) :
    ∀ x, (x.sort = .nat → sig.nat = true) → (θ.msg x).Built sig :=
  fun x enabled => (hθ x).built enabled

open Tamarin.Semantics.Term in
/-- The instance of a declared term under a valuation that respects sorts is built from the
    signature. -/
theorem _root_.Tamarin.Semantics.Term.inst_built_val (hn : NatSyms sig) {θ : Valuation FV PV} (hθ : θ.RespectsSorts sig) (t : TheoryTerm)
    (hd : Term.declared sig t = true) : (t.inst θ.msg).Built sig :=
  Term.inst_built hn hθ t hd

theorem time_rel {ρ : Var → Bytes} {τ : TimepointVar → Nat} {θ : Valuation FV PV} {i : TimepointVar}
    (h : ValRel sig ν es pos ρ τ θ (.time i)) : IsEv es (τ i) ∧ θ.time i = ((pos (τ i) : Nat) : Rat) := h

theorem msg_rel {ρ : Var → Bytes} {τ : TimepointVar → Nat} {θ : Valuation FV PV} {x : Var}
    (h : ValRel sig ν es pos ρ τ θ (.msg x)) : ρ x = vl sig ν (θ.msg x) := h

variable (hs : SigOK sig) (hν : Inj ν)
include hs hν

theorem dom_of_qok {N : List Var} {y : Var} {u : M} (hy : y.sort = .nat → sig.nat = true) (hu : u.Built sig)
    (h : QOK sig N y (vl sig ν u)) :
    ∃ u', vl sig ν u' = vl sig ν u ∧ InDomain sig y.sort u' := by
  unfold QOK at h
  cases hsort : y.sort with
  | nat => rw [hsort] at h; exact exists_vl_of_isNat (hy hsort) h
  | msg => exact ⟨u, rfl, hu⟩
  | pub =>
    rw [hsort] at h
    obtain ⟨l, hl⟩ := eq_pvOf_of_isPubOf h
    exact ⟨.pub l, by rw [vl_pub, hl], ⟨l, rfl⟩⟩
  | fresh =>
    rw [hsort] at h
    obtain ⟨n, hn⟩ := hs.fresh hν hu h
    exact ⟨.fresh n, by rw [vl_fresh]; exact hn.symm, ⟨n, rfl⟩⟩

variable (hc : CorrAt sig ν es tr pos)
include hc

theorem eq_iff_atom (s t : TheoryTerm) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (hθ : θ.RespectsSorts sig) (hok : FormOK sig (.eq s t))
    (hrel : ∀ v ∈ (Formula.eq s t).free, ValRel sig ν es pos ρ τ θ v) :
    (Formula.eq s t).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (.eq s t) := by
  have hv : ∀ u : TheoryTerm, u ∈ [s, t] → ∀ x ∈ u.vars, ρ x = vl sig ν (θ.msg x) := by
    intro u hu x hx
    exact msg_rel (hrel (.msg x) (List.mem_map.2 ⟨x, List.mem_flatMap.2 ⟨u, hu, hx⟩, rfl⟩))
  simp only [Formula.dsl, Sat, ← Msg.cls_eq_iff]
  have hds := (hok.1 s (by simp [Formula.terms])).1
  have hdt := (hok.1 t (by simp [Formula.terms])).1
  rw [Term.ev_rel hs.natsyms ρ hθ s hds (hv s (by simp)), Term.ev_rel hs.natsyms ρ hθ t hdt (hv t (by simp))]
  exact vl_eq_iff hs hν (Term.inst_built_val hs.natsyms hθ s hds) (Term.inst_built_val hs.natsyms hθ t hdt)

/-- **The atom `s << t`.** Under corresponding valuations, the DSL's subterm relation holds
    between the values of `s` and `t` iff the book's relation `<<` holds between their
    instances, which are messages built from the signature. -/
theorem subterm_iff_atom (s t : TheoryTerm) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (hθ : θ.RespectsSorts sig) (hok : FormOK sig (.subterm s t))
    (hrel : ∀ v ∈ (Formula.subterm s t).free, ValRel sig ν es pos ρ τ θ v) :
    (Formula.subterm s t).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (.subterm s t) := by
  have hv : ∀ u : TheoryTerm, u ∈ [s, t] → ∀ x ∈ u.vars, ρ x = vl sig ν (θ.msg x) := by
    intro u hu x hx
    exact msg_rel (hrel (.msg x) (List.mem_map.2 ⟨x, List.mem_flatMap.2 ⟨u, hu, hx⟩, rfl⟩))
  simp only [Formula.dsl, Sat]
  have hds := (hok.1 s (by simp [Formula.terms])).1
  have hdt := (hok.1 t (by simp [Formula.terms])).1
  rw [Term.ev_rel hs.natsyms ρ hθ s hds (hv s (by simp)), Term.ev_rel hs.natsyms ρ hθ t hdt (hv t (by simp))]
  exact hs.subterm (hok.2.2 rfl) hν (Term.inst_built_val hs.natsyms hθ s hds)
    (Term.inst_built_val hs.natsyms hθ t hdt)

theorem teq_iff_atom (i j : TimepointVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (hrel : ∀ v ∈ (Formula.teq i j).free, ValRel sig ν es pos ρ τ θ v) :
    (Formula.teq i j).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (.teq i j) := by
  obtain ⟨hi, hθi⟩ := time_rel (hrel (.time i) (by simp [Formula.free]))
  obtain ⟨hj, hθj⟩ := time_rel (hrel (.time j) (by simp [Formula.free]))
  simp only [Formula.dsl, Sat, hθi, hθj, Rat.natCast_inj]
  exact ⟨fun h => by rw [h], fun h => hc.pos_inj hi hj h⟩

theorem tless_iff_atom (i j : TimepointVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (hrel : ∀ v ∈ (Formula.tless i j).free, ValRel sig ν es pos ρ τ θ v) :
    (Formula.tless i j).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (.tless i j) := by
  obtain ⟨hi, hθi⟩ := time_rel (hrel (.time i) (by simp [Formula.free]))
  obtain ⟨hj, hθj⟩ := time_rel (hrel (.time j) (by simp [Formula.free]))
  simp only [Formula.dsl, Sat, hθi, hθj, Rat.natCast_lt_natCast]
  exact (hc.pos_lt_iff hi hj).symm

theorem action_iff_atom (fa : Fact TheoryTerm) (i : TimepointVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat)
    (θ : Valuation FV PV) (hθ : θ.RespectsSorts sig) (hok : FormOK sig (.action fa i))
    (hrel : ∀ v ∈ (Formula.action fa i).free, ValRel sig ν es pos ρ τ θ v) :
    (Formula.action fa i).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (.action fa i) := by
  obtain ⟨⟨ri, hri⟩, hθi⟩ := time_rel (hrel (.time i) (by simp [Formula.free]))
  have hargs : ∀ t ∈ fa.args, t.ev sig ρ = vl sig ν (t.inst θ.msg) := by
    intro t ht
    refine Term.ev_rel hs.natsyms ρ hθ t (hok.1 t (by simpa [Formula.terms] using ht)).1 fun x hx => ?_
    exact msg_rel (hrel (.msg x) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, List.mem_flatMap.2 ⟨t, ht, hx⟩, rfl⟩)))
  have hfa := hok.2.1 fa (by simp [Formula.actions])
  have hbuilt : ∀ t ∈ fa.args, (t.inst θ.msg).Built sig := fun t ht =>
    Term.inst_built_val hs.natsyms hθ t (hok.1 t (by simpa [Formula.terms] using ht)).1
  -- The semantics side: the instance of the action is at position `pos (τ i)`.
  have hsemantics : Sat sig tr θ (.action fa i) ↔ tr.at (pos (τ i)) (fa.inst sig.equations θ.msg) := by
    simp only [Sat]
    constructor
    · rintro ⟨k, hk, -, hat⟩
      rw [hθi, Rat.natCast_inj] at hk
      rw [hk]; exact hat
    · intro hat
      exact ⟨pos (τ i), hθi, hc.idx _ ⟨ri, hri⟩, hat⟩
  rw [hsemantics, hc.acts _ ri hri]
  have hL : ∀ a, ActionAtL es (τ i) a ↔ a ∈ ri.actions := by
    intro a
    simp only [ActionAtL]
    constructor
    · rintro ⟨ri', hri', ha⟩
      rw [hri] at hri'
      cases hri'; exact ha
    · intro ha; exact ⟨ri, hri, ha⟩
  simp only [Formula.dsl]
  split
  · next hK =>
    obtain ⟨hlen, hpers⟩ := hfa hK
    match hfargs : fa.args, hlen with
    | [t0], _ =>
      rw [hL]
      have ht0 := hargs t0 (by simp [hfargs])
      constructor
      · intro hmem
        refine ⟨_, hmem, ?_⟩
        simp only [ActRel, Fact.inst, hK, hpers, hfargs, List.map_cons, List.map_nil, true_and]
        exact ⟨_, rfl, t0.inst θ.msg, hbuilt t0 (by simp [hfargs]), rfl, by simp at ht0 ⊢; exact ht0.symm⟩
      · rintro ⟨a, ha, hrel'⟩
        cases a with
        | K b =>
          simp only [ActRel, Fact.inst, hfargs, List.map_cons, List.map_nil, List.cons.injEq,
            and_true] at hrel'
          obtain ⟨-, -, c, hc', m, -, hcm, hm⟩ := hrel'
          have : b = vl sig ν (t0.inst θ.msg) := by
            rw [← hm]; exact hs.respects hν (hc'.trans hcm).symm
          simp only [List.headD_cons]
          rw [ht0, ← this]; exact ha
        | user u =>
          simp only [ActRel, Fact.inst] at hrel'
          exact absurd (hrel'.1 ▸ hK) (hc.plain _ ri hri u ha)
  · next hK =>
    rw [hL]
    have hvals : fa.args.map (Term.ev sig ρ) = fa.args.map (fun t => vl sig ν (t.inst θ.msg)) :=
      List.map_congr_left hargs
    constructor
    · intro hmem
      refine ⟨_, hmem, ?_⟩
      simp only [ActRel, Fact.inst, true_and]
      rw [hvals]
      refine ListRel.of_get (by simp) fun k h1 h2 => ?_
      simp only [List.getElem_map]
      exact ⟨_, hbuilt _ (List.getElem_mem _), rfl, rfl⟩
    · rintro ⟨a, ha, hrel'⟩
      cases a with
      | K b =>
        simp only [ActRel, Fact.inst] at hrel'
        exact absurd hrel'.1 hK
      | user u =>
        simp only [ActRel, Fact.inst] at hrel'
        obtain ⟨hname, hpers, hargs'⟩ := hrel'
        have hargs_eq : u.args = fa.args.map (Term.ev sig ρ) := by
          rw [hvals]
          have hlen := hargs'.length_eq
          simp only [List.length_map] at hlen
          apply List.ext_getElem (by simp; omega)
          intro k h1 h2
          obtain ⟨m, -, hcm, hm⟩ := hargs'.get k (by simp; omega) h1
          simp only [List.getElem_map] at hcm ⊢
          rw [← hm]; exact hs.respects hν hcm.symm
        have : u = { name := fa.name, persistent := fa.persistent, args := fa.args.map (Term.ev sig ρ) } := by
          cases u; simp only [Fact.mk.injEq] at hname hpers hargs_eq ⊢
          exact ⟨hname.symm, hpers.symm, hargs_eq⟩
        rw [← this]; exact ha

end Atoms

/-! ## The formula lemma -/

theorem allBlock_spec (xs : List QVar) (body : Formula) (h : allBlock xs body = true)
    (hb : ∀ y g, body ≠ .all y g) :
    ∃ ante suc, body = .imp ante suc ∧
      remainingUnguarded xs (ante.conjuncts.filter Formula.isGuard) = [] ∧
      ante.guarded = true ∧ suc.guarded = true := by
  cases body with
  | imp ante suc =>
    simp only [allBlock, Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨ante, suc, rfl, h.1.1, h.1.2, h.2⟩
  | all y g => exact absurd rfl (hb y g)
  | _ => simp [allBlock] at h

theorem exBlock_spec (xs : List QVar) (body : Formula) (h : exBlock xs body = true)
    (hb : ∀ y g, body ≠ .ex y g) :
    remainingUnguarded xs (body.conjuncts.filter Formula.isGuard) = [] ∧ body.guarded = true := by
  cases body with
  | ex y g => exact absurd rfl (hb y g)
  | _ => simpa [exBlock, List.isEmpty_iff] using h

section Main

variable [Bytes.Def] [Bytes.Has AppF]
variable [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature} {ν : FV → FV}
variable {es : List Entry} {tr : Trace FV PV sig.equations} {pos : Nat → Nat}

theorem ovMsg_in {β : Type} {ρ bv : Var → β} {xs : List QVar} {y : Var} (h : QVar.msg y ∈ xs) :
    ovMsg ρ xs bv y = bv y := by simp [ovMsg, h]
theorem ovMsg_out {β : Type} {ρ bv : Var → β} {xs : List QVar} {y : Var} (h : QVar.msg y ∉ xs) :
    ovMsg ρ xs bv y = ρ y := by simp [ovMsg, h]
theorem ovTime_in {β : Type} {τ tv : TimepointVar → β} {xs : List QVar} {j : TimepointVar} (h : QVar.time j ∈ xs) :
    ovTime τ xs tv j = tv j := by simp [ovTime, h]
theorem ovTime_out {β : Type} {τ tv : TimepointVar → β} {xs : List QVar} {j : TimepointVar} (h : QVar.time j ∉ xs) :
    ovTime τ xs tv j = τ j := by simp [ovTime, h]

/-- The relation is kept by overriding a block's variables with related values. -/
theorem valRel_ov (xs : List QVar) (ρ bv : Var → Bytes) (τ tv : TimepointVar → Nat) (θ : Valuation FV PV)
    (uv : Var → M) (qv : TimepointVar → Rat) (v : QVar)
    (hin : v ∈ xs → ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v)
    (hout : v ∉ xs → ValRel sig ν es pos ρ τ θ v) :
    ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v := by
  by_cases hv : v ∈ xs
  · exact hin hv
  · have h := hout hv
    cases v with
    | msg y => simp only [ValRel, Valuation.ov] at h ⊢; rw [ovMsg_out hv, ovMsg_out hv]; exact h
    | time j => simp only [ValRel, Valuation.ov] at h ⊢; rw [ovTime_out hv, ovTime_out hv]; exact h

theorem respects_ov (θ : Valuation FV PV) (xs : List QVar) (uv : Var → M) (qv : TimepointVar → Rat)
    (hθ : θ.RespectsSorts sig) (hdom : DomOK sig xs uv) : (θ.ov xs uv qv).RespectsSorts sig := by
  intro y
  by_cases h : QVar.msg y ∈ xs
  · simp only [Valuation.ov]; rw [ovMsg_in h]; exact hdom y h
  · simp only [Valuation.ov]; rw [ovMsg_out h]; exact hθ y

variable (hs : SigOK sig) (hν : Inj ν) (hc : CorrAt sig ν es tr pos)
include hs hν hc

/-- The guards of a block determine its variables, on the DSL's side. -/
theorem block_det_dsl (xs : List QVar) (A : Formula)
    (hrem : remainingUnguarded xs (A.conjuncts.filter Formula.isGuard) = [])
    (hokA : FormOK sig A) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (hθ : θ.RespectsSorts sig)
    (hrel : ∀ v, v ∈ A.free → v ∉ xs → ValRel sig ν es pos ρ τ θ v)
    (bv : Var → Bytes) (tv : TimepointVar → Nat) (N : List Var) (hbv : BlockOK sig N xs bv)
    (hAN : ∀ x ∈ A.nfVarsRec sig, x ∈ N)
    (hA : A.dsl sig (ActionAtL es) (ovMsg ρ xs bv) (ovTime τ xs tv)) :
    ∀ v ∈ xs, DetD sig ν es (ovMsg ρ xs bv) (ovTime τ xs tv) v := by
  let G := A.conjuncts.filter Formula.isGuard
  let L := G.filter Formula.isAction ++ G.filter (fun a => !a.isAction)
  have hL : ∀ a ∈ L, a ∈ A.conjuncts := by
    intro a ha
    simp only [L, G, List.mem_append, List.mem_filter] at ha
    rcases ha with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  have hLg : ∀ a ∈ L, a.isGuard = true := by
    intro a ha
    simp only [L, G, List.mem_append, List.mem_filter] at ha
    rcases ha with ⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩ <;> exact h
  -- the variables below a sum symbol in the guards have normal forms as values
  have hLN : ∀ a ∈ L, ∀ x ∈ a.nfVarsRec sig, IsNormal sig (ovMsg ρ xs bv x) := by
    intro a ha x hx
    by_cases hxs : QVar.msg x ∈ xs
    · rw [ovMsg_in hxs]
      have hq := hbv x hxs
      unfold QOK at hq
      cases hsort : x.sort with
      | msg => rw [hsort] at hq; exact hq (hAN x (conjuncts_nfVars sig A a (hL a ha) x hx))
      | pub => rw [hsort] at hq; exact .pub _ (isPub_of_isPubOf hq)
      | fresh => rw [hsort] at hq; exact .fresh _ hq
      | nat => rw [hsort] at hq; exact isNormal_of_isNat sig hq
    · rw [ovMsg_out hxs]
      have hfree : QVar.msg x ∈ A.free :=
        (conjuncts_sub A a (hL a ha)).1 _ (guard_nfVars_free sig a (hLg a ha) x hx)
      have h := hrel _ hfree hxs
      simp only [ValRel] at h
      rw [h]
      exact isNormal_mval hs.natsyms (built_of_respects hθ x (hokA.free_nat hfree)).ren
  -- the variables of sort `nat` in the guards have numbers as values
  have hLS : ∀ a ∈ L, ∀ x, QVar.msg x ∈ a.free → x.sort = .nat → isNat (ovMsg ρ xs bv x) = true := by
    intro a ha x hx hsort
    by_cases hxs : QVar.msg x ∈ xs
    · rw [ovMsg_in hxs]
      have hq := hbv x hxs
      unfold QOK at hq
      rw [hsort] at hq; exact hq
    · rw [ovMsg_out hxs]
      have hfree : QVar.msg x ∈ A.free := (conjuncts_sub A a (hL a ha)).1 _ hx
      have h := hrel _ hfree hxs
      simp only [ValRel] at h
      rw [h]
      exact isNat_vl (hokA.free_nat hfree hsort) (isNat_of_respects hθ hsort)
  have key := guards_det_dsl hs hν hc (ovMsg ρ xs bv) (ovTime τ xs tv) (fun v => v ∈ xs ∨ v ∈ A.free) L xs
    (fun a ha => dsl_conjuncts_semantics sig _ _ _ A hA a (hL a ha))
    (fun a ha => hokA.mono (fun t ht => (conjuncts_sub A a (hL a ha)).2.1 t ht)
      (fun b hb => (conjuncts_sub A a (hL a ha)).2.2 b hb) (conjuncts_hasSubterm A a (hL a ha)))
    hLN hLS
    (fun a ha v hv => .inr ((conjuncts_sub A a (hL a ha)).1 v hv))
    (by
      intro v hv hnot
      rcases hv with hv | hv
      · exact absurd hv hnot
      · have h := hrel v hv hnot
        cases v with
        | msg y =>
          simp only [ValRel] at h; simp only [DetD]; rw [ovMsg_out hnot]
          exact ⟨_, built_of_respects hθ y (hokA.free_nat hv), h⟩
        | time j => simp only [ValRel] at h; simp only [DetD]; rw [ovTime_out hnot]; exact h.1)
  intro v hv
  refine key v (.inl hv) ?_
  have : remainingUnguarded.go xs L = [] := hrem
  rw [this]; simp

/-- The guards of a block determine its timepoints, on the semantics side. -/
theorem block_det_semantics (xs : List QVar) (A : Formula)
    (hrem : remainingUnguarded xs (A.conjuncts.filter Formula.isGuard) = [])
    (θ : Valuation FV PV) (ρ : Var → Bytes) (τ : TimepointVar → Nat)
    (hrel : ∀ v, v ∈ A.free → v ∉ xs → ValRel sig ν es pos ρ τ θ v)
    (uv : Var → M) (qv : TimepointVar → Rat) (hA : Sat sig tr (θ.ov xs uv qv) A) :
    ∀ v ∈ xs, DetB es pos (θ.ov xs uv qv) v := by
  let G := A.conjuncts.filter Formula.isGuard
  let L := G.filter Formula.isAction ++ G.filter (fun a => !a.isAction)
  have hL : ∀ a ∈ L, a ∈ A.conjuncts := by
    intro a ha
    simp only [L, G, List.mem_append, List.mem_filter] at ha
    rcases ha with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
  have key := guards_det_semantics hs hν hc (θ.ov xs uv qv) (fun v => v ∈ xs ∨ v ∈ A.free) L xs
    (fun a ha => sat_conjuncts sig tr _ A hA a (hL a ha))
    (fun a ha v hv => .inr ((conjuncts_sub A a (hL a ha)).1 v hv))
    (by
      intro v hv hnot
      rcases hv with hv | hv
      · exact absurd hv hnot
      · have h := hrel v hv hnot
        cases v with
        | msg y => trivial
        | time j =>
          simp only [ValRel] at h; simp only [DetB, Valuation.ov]; rw [ovTime_out hnot]
          exact ⟨_, h.1, h.2⟩)
  intro v hv
  refine key v (.inl hv) ?_
  have : remainingUnguarded.go xs L = [] := hrem
  rw [this]; simp

/-- From a DSL block assignment whose guards hold, a related semantics assignment. -/
theorem semantics_of_dsl (xs : List QVar) (ρ bv : Var → Bytes) (τ tv : TimepointVar → Nat) (θ : Valuation FV PV)
    (N : List Var) (hnn : ∀ y, QVar.msg y ∈ xs → y.sort = .nat → sig.nat = true) (hok : BlockOK sig N xs bv) (hdet : ∀ v ∈ xs, DetD sig ν es (ovMsg ρ xs bv) (ovTime τ xs tv) v) :
    ∃ (uv : Var → M) (qv : TimepointVar → Rat), DomOK sig xs uv ∧
      ∀ v ∈ xs, ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v := by
  classical
  let uv : Var → M := fun y =>
    if h : ∃ u, vl sig ν u = bv y ∧ InDomain sig y.sort u then h.choose else θ.msg y
  let qv : TimepointVar → Rat := fun j => ((pos (ovTime τ xs tv j) : Nat) : Rat)
  have huv : ∀ y, QVar.msg y ∈ xs → vl sig ν (uv y) = bv y ∧ InDomain sig y.sort (uv y) := by
    intro y hy
    have hd := hdet _ hy
    simp only [DetD] at hd
    rw [ovMsg_in hy] at hd
    obtain ⟨u, hub, hu⟩ := hd
    have hsort := hok y hy
    rw [hu] at hsort
    obtain ⟨u', hu', hdom⟩ := dom_of_qok hs hν (hnn y hy) hub hsort
    have hex : ∃ u, vl sig ν u = bv y ∧ InDomain sig y.sort u := ⟨u', hu'.trans hu.symm, hdom⟩
    simp only [uv, dif_pos hex]
    exact hex.choose_spec
  refine ⟨uv, qv, fun y hy => (huv y hy).2, fun v hv => ?_⟩
  cases v with
  | msg y =>
    simp only [ValRel, Valuation.ov]
    rw [ovMsg_in hv, ovMsg_in hv, (huv y hv).1]
  | time j =>
    have hd := hdet _ hv
    simp only [DetD] at hd
    simp only [ValRel, Valuation.ov]
    rw [ovTime_in (τ := θ.time) hv]
    exact ⟨hd, rfl⟩

/-- From a semantics block assignment whose timepoints are events, a related DSL assignment. -/
theorem dsl_of_semantics (xs : List QVar) (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV)
    (uv : Var → M) (qv : TimepointVar → Rat) (N : List Var) (hnn : ∀ y, QVar.msg y ∈ xs → y.sort = .nat → sig.nat = true)
    (hdom : DomOK sig xs uv) (hdet : ∀ v ∈ xs, DetB es pos (θ.ov xs uv qv) v) :
    ∃ (bv : Var → Bytes) (tv : TimepointVar → Nat), BlockOK sig N xs bv ∧
      ∀ v ∈ xs, ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v := by
  classical
  let bv : Var → Bytes := fun y => vl sig ν (uv y)
  let tv : TimepointVar → Nat := fun j =>
    if h : ∃ n, IsEv es n ∧ (θ.ov xs uv qv).time j = ((pos n : Nat) : Rat) then h.choose else 0
  refine ⟨bv, tv, fun y hy => qok_of_dom hs.natsyms (hnn y hy) (hdom y hy), fun v hv => ?_⟩
  cases v with
  | msg y =>
    simp only [ValRel, Valuation.ov]
    rw [ovMsg_in hv, ovMsg_in hv]
  | time j =>
    have hd := hdet _ hv
    simp only [DetB] at hd
    simp only [ValRel]
    rw [ovTime_in hv]
    simp only [tv, dif_pos hd]
    exact hd.choose_spec

/-- **A block of universal quantifiers.** -/
theorem block_all (xs : List QVar) (ante suc : Formula)
    (hrem : remainingUnguarded xs (ante.conjuncts.filter Formula.isGuard) = [])
    (hokA : FormOK sig ante)
    (ihA : ∀ ρ τ θ, θ.RespectsSorts sig → (∀ v ∈ ante.free, ValRel sig ν es pos ρ τ θ v) →
      (ante.dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ ante))
    (ihS : ∀ ρ τ θ, θ.RespectsSorts sig → (∀ v ∈ suc.free, ValRel sig ν es pos ρ τ θ v) →
      (suc.dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ suc))
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV) (hθ : θ.RespectsSorts sig)
    (hrel : ∀ v ∈ (allChain xs (.imp ante suc)).free, ValRel sig ν es pos ρ τ θ v) :
    (allChain xs (.imp ante suc)).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (allChain xs (.imp ante suc)) := by
  have hout : ∀ v, v ∈ (Formula.imp ante suc).free → v ∉ xs → ValRel sig ν es pos ρ τ θ v :=
    fun v hv hn => hrel v ((free_allChain _ xs v).2 ⟨hv, hn⟩)
  have houtA : ∀ v, v ∈ ante.free → v ∉ xs → ValRel sig ν es pos ρ τ θ v :=
    fun v hv hn => hout v (by simp [Formula.free, hv]) hn
  rw [dsl_allChain , sat_allChain]
  simp only [Formula.dsl, Sat]
  constructor
  · intro hD uv qv hdom hSa
    have hdet := block_det_semantics hs hν hc xs ante hrem θ ρ τ houtA uv qv hSa
    obtain ⟨bv, tv, hok, hrelxs⟩ := dsl_of_semantics (hs := hs) (hν := hν) (hc := hc) xs ρ τ θ uv qv
      ((Formula.imp ante suc).nfVars sig) (block_nat hokA hrem) hdom hdet
    have hrel' : ∀ v, v ∈ (Formula.imp ante suc).free →
        ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v :=
      fun v hv => valRel_ov xs ρ bv τ tv θ uv qv v (hrelxs v) (hout v hv)
    have hθ' := respects_ov θ xs uv qv hθ hdom
    have hDa := (ihA _ _ _ hθ' (fun v hv => hrel' v (by simp [Formula.free, hv]))).2 hSa
    exact (ihS _ _ _ hθ' (fun v hv => hrel' v (by simp [Formula.free, hv]))).1 (hD bv tv hok hDa)
  · intro hB bv tv hok hDa
    have hdet := block_det_dsl hs hν hc xs ante hrem hokA ρ τ θ hθ houtA bv tv _ hok
      (fun x hx => Formula.mem_nfVars (by simp [Formula.nfVarsRec, hx])) hDa
    obtain ⟨uv, qv, hdom, hrelxs⟩ := semantics_of_dsl (hs := hs) (hν := hν) (hc := hc) xs ρ bv τ tv θ _
      (block_nat hokA hrem) hok hdet
    have hrel' : ∀ v, v ∈ (Formula.imp ante suc).free →
        ValRel sig ν es pos (ovMsg ρ xs bv) (ovTime τ xs tv) (θ.ov xs uv qv) v :=
      fun v hv => valRel_ov xs ρ bv τ tv θ uv qv v (hrelxs v) (hout v hv)
    have hθ' := respects_ov θ xs uv qv hθ hdom
    have hSa := (ihA _ _ _ hθ' (fun v hv => hrel' v (by simp [Formula.free, hv]))).1 hDa
    exact (ihS _ _ _ hθ' (fun v hv => hrel' v (by simp [Formula.free, hv]))).2 (hB uv qv hdom hSa)

/-- **A block of existential quantifiers.** -/
theorem block_ex (xs : List QVar) (body : Formula)
    (hrem : remainingUnguarded xs (body.conjuncts.filter Formula.isGuard) = [])
    (hokB : FormOK sig body)
    (ihB : ∀ ρ τ θ, θ.RespectsSorts sig → (∀ v ∈ body.free, ValRel sig ν es pos ρ τ θ v) →
      (body.dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ body))
    (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV) (hθ : θ.RespectsSorts sig)
    (hrel : ∀ v ∈ (exChain xs body).free, ValRel sig ν es pos ρ τ θ v) :
    (exChain xs body).dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ (exChain xs body) := by
  have hout : ∀ v, v ∈ body.free → v ∉ xs → ValRel sig ν es pos ρ τ θ v :=
    fun v hv hn => hrel v ((free_exChain _ xs v).2 ⟨hv, hn⟩)
  rw [dsl_exChain , sat_exChain]
  constructor
  · rintro ⟨bv, tv, hok, hD⟩
    have hdet := block_det_dsl hs hν hc xs body hrem hokB ρ τ θ hθ hout bv tv _ hok
      (fun x hx => Formula.mem_nfVars hx) hD
    obtain ⟨uv, qv, hdom, hrelxs⟩ := semantics_of_dsl (hs := hs) (hν := hν) (hc := hc) xs ρ bv τ tv θ _
      (block_nat hokB hrem) hok hdet
    have hθ' := respects_ov θ xs uv qv hθ hdom
    exact ⟨uv, qv, hdom, (ihB _ _ _ hθ' (fun v hv =>
      valRel_ov xs ρ bv τ tv θ uv qv v (hrelxs v) (hout v hv))).1 hD⟩
  · rintro ⟨uv, qv, hdom, hS⟩
    have hdet := block_det_semantics hs hν hc xs body hrem θ ρ τ hout uv qv hS
    obtain ⟨bv, tv, hok, hrelxs⟩ := dsl_of_semantics (hs := hs) (hν := hν) (hc := hc) xs ρ τ θ uv qv
      (body.nfVars sig) (block_nat hokB hrem) hdom hdet
    have hθ' := respects_ov θ xs uv qv hθ hdom
    exact ⟨bv, tv, hok, (ihB _ _ _ hθ' (fun v hv =>
      valRel_ov xs ρ bv τ tv θ uv qv v (hrelxs v) (hout v hv))).2 hS⟩

theorem formula_iff_aux : ∀ (n : Nat) (φ : Formula), sizeOf φ < n → φ.guarded = true →
    FormOK sig φ → ∀ (ρ : Var → Bytes) (τ : TimepointVar → Nat) (θ : Valuation FV PV),
    θ.RespectsSorts sig → (∀ v ∈ φ.free, ValRel sig ν es pos ρ τ θ v) →
    (φ.dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ φ)
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, φ, hsz, hg, hok => by
    intro ρ τ θ hθ hrel
    -- the induction hypothesis for a smaller formula
    have IH : ∀ ψ : Formula, sizeOf ψ < sizeOf φ → ψ.guarded = true →
        (ψ.hasSubterm = true → φ.hasSubterm = true) →
        (∀ t ∈ ψ.terms, t ∈ φ.terms) → (∀ a ∈ ψ.actions, a ∈ φ.actions) →
        ∀ ρ τ θ, θ.RespectsSorts sig → (∀ v ∈ ψ.free, ValRel sig ν es pos ρ τ θ v) →
        (ψ.dsl sig (ActionAtL es) ρ τ ↔ Sat sig tr θ ψ) :=
      fun ψ hψ hgψ hsbψ ht ha => formula_iff_aux n ψ (by omega) hgψ (hok.mono ht ha hsbψ)
    -- a part of a conjunction, disjunction, implication or equivalence with an atom `s << t`
    have hsb1 : ∀ {g h : Formula}, g.hasSubterm = true → (g.hasSubterm || h.hasSubterm) = true :=
      fun hg => by simp [hg]
    have hsb2 : ∀ {g h : Formula}, h.hasSubterm = true → (g.hasSubterm || h.hasSubterm) = true :=
      fun hh => by simp [hh]
    cases φ with
    | action fa i => exact action_iff_atom hs hν hc fa i ρ τ θ hθ hok hrel
    | eq s t => exact eq_iff_atom hs hν hc s t ρ τ θ hθ hok hrel
    | subterm s t => exact subterm_iff_atom hs hν hc s t ρ τ θ hθ hok hrel
    | teq i j => exact teq_iff_atom hs hν hc i j ρ τ θ hrel
    | tless i j => exact tless_iff_atom hs hν hc i j ρ τ θ hrel
    | true => simp [Formula.dsl, Sat]
    | false => simp [Formula.dsl, Sat]
    | not g =>
      simp only [Formula.guarded] at hg
      simp only [Formula.dsl, Sat]
      exact not_congr (IH g (by simp <;> omega) hg id (by simp [Formula.terms]) (by simp [Formula.actions])
        ρ τ θ hθ (fun v hv => hrel v (by simpa [Formula.free] using hv)))
    | and g h =>
      simp only [Formula.guarded, Bool.and_eq_true] at hg
      simp only [Formula.dsl, Sat]
      exact and_congr
        (IH g (by simp <;> omega) hg.1 hsb1 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
        (IH h (by simp <;> omega) hg.2 hsb2 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
    | or g h =>
      simp only [Formula.guarded, Bool.and_eq_true] at hg
      simp only [Formula.dsl, Sat]
      exact or_congr
        (IH g (by simp <;> omega) hg.1 hsb1 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
        (IH h (by simp <;> omega) hg.2 hsb2 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
    | imp g h =>
      simp only [Formula.guarded, Bool.and_eq_true] at hg
      simp only [Formula.dsl, Sat]
      exact imp_congr
        (IH g (by simp <;> omega) hg.1 hsb1 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
        (IH h (by simp <;> omega) hg.2 hsb2 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
    | iff g h =>
      simp only [Formula.guarded, Bool.and_eq_true] at hg
      simp only [Formula.dsl, Sat]
      exact iff_congr
        (IH g (by simp <;> omega) hg.1 hsb1 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
        (IH h (by simp <;> omega) hg.2 hsb2 (fun t ht => by simp [Formula.terms, ht]) (fun a ha => by simp [Formula.actions, ha])
          ρ τ θ hθ (fun v hv => hrel v (by simp [Formula.free, hv])))
    | all x g =>
      have hg' : allBlock [x] g = true := by simpa [Formula.guarded] using hg
      rw [allBlock_openAll] at hg'
      obtain ⟨ante, suc, hbody, hrem, hrestA, hsucG⟩ :=
        allBlock_spec _ _ hg' (fun y h => openAll_body_not_all g y h)
      have hφ : Formula.all x g = allChain ([x] ++ (openAll g).1) (.imp ante suc) := by
        rw [← hbody]
        have := allChain_openAll (.all x g)
        simp only [openAll] at this
        simpa using this.symm
      have hsz' : sizeOf (Formula.imp ante suc) < sizeOf (Formula.all x g) := by
        have := sizeOf_openAll_lt x g
        simp only [openAll] at this
        rw [hbody] at this; exact this
      have hterms : ∀ t, t ∈ (Formula.imp ante suc).terms → t ∈ (Formula.all x g).terms := by
        intro t ht; rw [hφ, terms_allChain]; exact ht
      have hacts : ∀ a, a ∈ (Formula.imp ante suc).actions → a ∈ (Formula.all x g).actions := by
        intro a ha; rw [hφ, actions_allChain]; exact ha
      have hsbB : (Formula.imp ante suc).hasSubterm = true → (Formula.all x g).hasSubterm = true := by
        intro h'; rw [hφ, hasSubterm_allChain]; exact h'
      rw [hφ] at hrel ⊢
      refine block_all hs hν hc _ ante suc hrem
        ((hok.mono hterms hacts hsbB).mono (fun t ht => by simp [Formula.terms, ht])
          (fun a ha => by simp [Formula.actions, ha]) hsb1)
        (fun ρ τ θ hθ hr => IH ante (by simp at hsz' ⊢ <;> omega) hrestA
          (fun h' => hsbB (hsb1 h'))
          (fun t ht => hterms t (by simp [Formula.terms, ht]))
          (fun a ha => hacts a (by simp [Formula.actions, ha])) ρ τ θ hθ hr)
        (fun ρ τ θ hθ hr => IH suc (by simp at hsz' ⊢ <;> omega) hsucG (fun h' => hsbB (hsb2 h'))
          (fun t ht => hterms t (by simp [Formula.terms, ht]))
          (fun a ha => hacts a (by simp [Formula.actions, ha])) ρ τ θ hθ hr)
        ρ τ θ hθ hrel
    | ex x g =>
      have hg' : exBlock [x] g = true := by simpa [Formula.guarded] using hg
      rw [exBlock_openEx] at hg'
      obtain ⟨hrem, hrestB⟩ := exBlock_spec _ _ hg' (fun y h => openEx_body_not_ex g y h)
      have hφ : Formula.ex x g = exChain ([x] ++ (openEx g).1) (openEx g).2 := by
        have := exChain_openEx (.ex x g)
        simp only [openEx] at this
        simpa using this.symm
      have hsz' : sizeOf (openEx g).2 < sizeOf (Formula.ex x g) := by
        have := sizeOf_openEx_lt x g
        simp only [openEx] at this; exact this
      have hterms : ∀ t, t ∈ (openEx g).2.terms → t ∈ (Formula.ex x g).terms := by
        intro t ht; rw [hφ, terms_exChain]; exact ht
      have hacts : ∀ a, a ∈ (openEx g).2.actions → a ∈ (Formula.ex x g).actions := by
        intro a ha; rw [hφ, actions_exChain]; exact ha
      have hsbB : (openEx g).2.hasSubterm = true → (Formula.ex x g).hasSubterm = true := by
        intro h'; rw [hφ, hasSubterm_exChain]; exact h'
      rw [hφ] at hrel ⊢
      exact block_ex hs hν hc _ _ hrem (hok.mono hterms hacts hsbB)
        (fun ρ τ θ hθ hr => IH _ hsz' hrestB hsbB hterms hacts ρ τ θ hθ hr)
        ρ τ θ hθ hrel

/-- **Formulas.** For a closed guarded formula of the fragment, the DSL's statement on a
    list of entries holds iff the formula holds on a corresponding semantics trace. -/
theorem formula_iff (φ : Formula) (hg : φ.guarded = true) (hok : FormOK sig φ)
    (hclosed : φ.free = []) :
    φ.dsl sig (ActionAtL es) (fun _ => dflt) (fun _ => 0) ↔ Models sig tr φ := by
  have key := fun θ hθ => formula_iff_aux hs hν hc (sizeOf φ + 1) φ (Nat.lt_succ_self _) hg hok
    (fun _ => dflt) (fun _ => 0) θ hθ (by simp [hclosed])
  let θ₀ : Valuation FV PV := ⟨fun x => match x.sort with
    | .fresh => .fresh 0
    | .nat => .app "%1" []
    | _ => .pub ByteArray.empty, fun _ => 0⟩
  have hθ₀ : θ₀.RespectsSorts sig := by
    intro x; simp only [θ₀]; cases x.sort <;> simp [InDomain]
    · exact .pub _
    · exact .one
  constructor
  · intro h θ hθ; exact (key θ hθ).1 h
  · intro h; exact (key θ₀ hθ₀).2 (h θ₀ hθ₀)

end Main

end TamarinDyLean
