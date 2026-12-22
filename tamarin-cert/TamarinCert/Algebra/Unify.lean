/-
  Unification modulo the axioms of C and AC symbols, computed by
  `tamarin-algebra`, as a unifier of the checker (`Unifier`, `Cert/AC/Unify.lean`).

  `libUnifier sig` encodes the equations between theory terms (`encTerm`,
  `Cert/Algebra/Query.lean`), calls `TamarinAlgebra.Api.unify`, and reads every answer back
  as a substitution of the checker (`decodeUnifier`): a variable of an answer that is the
  image of a variable of the equations of its sort keeps that variable's name, and the other
  variables get names that are not names of the constraint system (`unifName`). It returns
  `none` when the library gives up, and when a check fails:

  * `symbolChecks` (`Cert/Algebra/Encoding.lean`) for the symbols `sigSyms` of the
    signature;
  * the signature has no natural numbers;
  * `unifyQueryChecks`: the denotation of the encoded equations, read back, is the list of
    equations; its names are the constants of the equations; its variables have the sorts of
    their names, and none is of sort *nat*;
  * for every answer, `rowChecks` (`Cert/Algebra/Query.lean`) on the images of the variables
    of the equations, and no variable of the constraint system outside the equations is the
    name of a variable of these images.

  `libUnifier_sound`: **the unifier is sound** (`Unifier.Sound`), if public constants are
  injective: every answer is a complete set of unifiers modulo the axioms of the signature.
  The proof is `unify_transfer` (`Cert/Algebra/Modulo.lean`) for the library's statement
  `TamarinAlgebra.Api.unify_correct`. Unification is modulo the axioms only: the rewrite
  rules of the theory play no part, so the rule table of the encoded theory is not compared
  with the signature's equations (`exactChecks` is not needed).

  `hybridUnifier sig` is the unifier of the certificate theorems for signatures with C and AC
  symbols (`Cert/Algebra/Main.lean`): syntactic unification (`synUnifier`,
  `Cert/AC/Unify.lean`) for equations whose terms apply no C or AC symbol of the signature
  (`eqsAxFree`); the others are decomposed at their other symbols (`decompEq`), and what
  remains is solved syntactically if no C or AC symbol is left. When such symbols
  remain, `bindOnly` tries variable elimination before calling `libUnifier sig`.
  It is sound for every signature, if
  public constants are injective (`hybridUnifier_sound`, from `synUnifier_complete_axFree`, `bindOnly_complete` and
  `libUnifier_sound`). For a signature without such symbols it is `synUnifier`.
-/
import TamarinCert.Algebra.Query
import TamarinCert.Algebra.Modulo
import TamarinCertCore.Reuse

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)
open TamarinAlgebra.Rewriting (Aligned)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## The query and the answers -/

/-- The equations as equations of the library's interface. -/
def encEqs (e : Encoding) (vars : List Var) (consts : List String) (E : Eqs) :
    Option (List (TamarinAlgebra.Api.Term × TamarinAlgebra.Api.Term)) :=
  E.mapM fun p =>
    match encTerm e vars consts p.1, encTerm e vars consts p.2 with
    | some a, some b => some (a, b)
    | _, _ => none

/-- The checks on the denotation `p` of the encoded equations. -/
def unifyQueryChecks (e : Encoding) (T : TamarinAlgebra.Api.Theory) (vars : List Var)
    (consts : List String) (E : Eqs) (p : TamarinAlgebra.Problem T.Sig) : Bool :=
  p.map (fun q => (tterm (e.symbols T) (constText consts) (queryName vars) q.lhs,
    tterm (e.symbols T) (constText consts) (queryName vars) q.rhs)) == E &&
  p.all (fun q => atomsAll (queryAtom consts) q.lhs && atomsAll (queryAtom consts) q.rhs) &&
  (problemVars p).all fun v => encSort (queryName vars v).sort == v.sort && v.sort != .nat

/-- A name for the variable number `i` of an answer that is not a name of `keep`. -/
def freshName (keep : List Var) (i : Nat) : String :=
  let cand := fun j => if j == 0 then "v." ++ toString i else "v." ++ toString i ++ "_" ++ toString j
  (((List.range (keep.length + 1)).find? fun j => !(keep.any fun x => x.name == cand j)).map cand).getD
    ("v." ++ toString i)

/-- The name of a variable `w` of an answer: that of the first variable of the equations, of
    the sort of `w`, that the answer (`binds`) sends to `w`, and otherwise a name that is not
    a name of `keep`, from the position of `w` among the answer's variables. -/
def unifName {s : TamarinAlgebra.Signature} (keep vars : List Var)
    (binds : List (Variable × TamarinAlgebra.Term s)) (rowVars : List Variable) (w : Variable) : Var :=
  match boundName vars binds w with
  | some x => x
  | none => ⟨freshName keep (rowVars.idxOf w), decSort w.sort⟩

/-- The checks on the images `binds` of the variables of the equations under an answer: the
    checks of a row, and no variable of `keep` outside the equations is the name of a
    variable of the images. The variables of the images (`rowVars`) and their names are
    computed once. -/
def unifierChecks {s : TamarinAlgebra.Signature} (ok : s.Atom → Bool) (keep vars : List Var)
    (binds : List (Variable × TamarinAlgebra.Term s)) : Bool :=
  let vals := binds.map (·.2)
  let rowVars := vals.flatMap TamarinAlgebra.Term.variables
  let vn := unifName keep vars binds rowVars
  let bound := binds.map fun b => queryName vars b.1
  let named := rowVars.map vn
  rowChecks ok vn vals &&
  keep.all fun x => decide (x ∈ bound) || !decide (x ∈ named)

/-- The substitution of the checker for the images `binds`. -/
def unifierSubst (e : Encoding) (T : TamarinAlgebra.Api.Theory) (keep vars : List Var)
    (consts : List String) (binds : List (Variable × TamarinAlgebra.Term T.Sig)) : Subst :=
  let vn := unifName keep vars binds ((binds.map (·.2)).flatMap TamarinAlgebra.Term.variables)
  binds.map fun b => (queryName vars b.1, tterm (e.symbols T) (constText consts) vn b.2)

/-- An answer as a substitution of the checker, if it passes the checks. -/
def decodeUnifier (e : Encoding) (T : TamarinAlgebra.Api.Theory) (keep vars : List Var)
    (consts : List String) (qvars : List Variable) (a : TamarinAlgebra.Api.Subst) : Option Subst :=
  match qvars.mapM (fun v => (T.denote (a.image v)).map (v, ·)) with
  | some binds =>
    if unifierChecks (rowAtom consts) keep vars binds then
      some (unifierSubst e T keep vars consts binds)
    else none
  | none => none

/-- The unifiers of the equations `E` in the encoded theory `T`, modulo its axioms. -/
def termUnifyIn (e : Encoding) (T : TamarinAlgebra.Api.Theory) (keep : Thunk (List Var)) (E : Eqs) :
    Option (List Subst) :=
  let ts := E.flatMap fun p => [p.1, p.2]
  let vars := Term.varsList ts
  let consts := termConstsList ts
  match encEqs e vars consts E with
  | none => none
  | some eqs =>
    match T.problem eqs with
    | none => none
    | some p =>
      if unifyQueryChecks e T vars consts E p then
        match TamarinAlgebra.Api.unify T eqs with
        | .answer answers => answers.mapM fun a =>
          decodeUnifier e T keep.get vars consts (problemVars p) a
        | _ => none
      else none

/-- **Unification modulo the axioms of the signature's C and AC symbols**, by
    `tamarin-algebra`: `none` if the library gives up or a check fails. The encoded theory
    and the checks on its symbols are computed once for the signature, not for every
    call. -/
def libUnifier (sig : Signature) : Unifier :=
  let e := Encoding.ofSignature sig []
  match e.theory sig with
  | none => ⟨fun _ _ => none⟩
  | some T =>
    if symbolChecks e T sig (sigSyms sig) && !sig.nat then ⟨termUnifyIn e T⟩
    else ⟨fun _ _ => none⟩

/-! ## Soundness -/

variable [PubConst PN]

/-- **The computed unifiers are a complete set modulo the axioms**, for an encoded theory
    that passes the checks. -/
theorem termUnifyIn_complete {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature}
    {S : ACSyms} {AC : List Equation}
    (hsym : symbolChecks e T sig S = true) (hax : ACAxioms S AC) (hnat : sig.nat = false)
    (hci : ConstInj PN) {retained : Thunk (List Var)} {E : Eqs} {σs : List Subst}
    (h : termUnifyIn e T retained E = some σs) : CompleteUnifiers FN PN sig AC retained.get E σs := by
  let keep := retained.get
  intro θ hθ hsat
  -- the computation
  simp only [termUnifyIn] at h
  generalize Term.varsList (E.flatMap fun p => [p.1, p.2]) = vars at h
  generalize termConstsList (E.flatMap fun p => [p.1, p.2]) = consts at h
  split at h
  · cases h
  rename_i eqs heqs
  split at h
  · cases h
  rename_i p hp
  split at h
  rotate_left
  · cases h
  rename_i hqc
  split at h
  rotate_left
  · cases h
  rename_i answers hv
  -- the library's statement
  obtain ⟨p', lσs, hp', hal, hcs, -⟩ := TamarinAlgebra.Api.unify_correct hv
  rw [hp] at hp'; cases hp'
  -- the checks on the query
  simp only [unifyQueryChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at hqc
  obtain ⟨⟨hts, hqat⟩, hqv⟩ := hqc
  -- the names of the values
  obtain ⟨k0, hk0⟩ := hθ ⟨"", .fresh⟩
  let p0 : PN := PubConst.const ""
  let qv := problemVars p
  let L : List FN := qv.flatMap fun v => msgFresh (θ (queryName vars v))
  let X : List PN := qv.flatMap fun v => msgPub (θ (queryName vars v))
  have ok := symOk_of_checks hsym
  have hpa : ∀ q ∈ p, Atoms (fun a => liveAtom L (consts.map PubConst.const ++ X) a ∧
        (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0)).atom a =
          .pub (PubConst.const (constText consts a))) q.lhs ∧
      Atoms (fun a => liveAtom L (consts.map PubConst.const ++ X) a ∧
        (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0)).atom a =
          .pub (PubConst.const (constText consts a))) q.rhs := by
    intro q hq
    have := hqat q hq
    exact ⟨queryAtoms_live hci consts L k0 X p0 this.1, queryAtoms_live hci consts L k0 X p0 this.2⟩
  have hrep : ∀ v, p.Occurs v → ∃ a : TamarinAlgebra.Term T.Sig,
      Live (liveAtom L (consts.map PubConst.const ++ X)) a ∧
      (∀ ρ, (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0)).term ρ a =
        θ (queryName vars v)) ∧ HasSort a v.sort := by
    intro v hv
    have hvq : v ∈ qv := mem_problemVars.2 hv
    obtain ⟨hs, hn⟩ := hqv v hvq
    have hdom := hθ (queryName vars v)
    have hbuilt : (θ (queryName vars v)).Built sig := by
      apply hdom.built
      intro h; rw [h] at hs; exact absurd hs.symm hn
    obtain ⟨a, hl, hm, hf, hp⟩ := ok.rep_built hnat L k0 (consts.map PubConst.const ++ X) p0 _ hbuilt
      (fun k hk => List.mem_flatMap.mpr ⟨v, hvq, hk⟩)
      (fun p hp => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hvq, hp⟩))
    refine ⟨a, hl, hm, ?_⟩
    rw [← hs]
    cases hx : (queryName vars v).sort with
    | msg => exact ok.live_msg (liveAtom_sort L _) a hl
    | fresh =>
      rw [hx] at hdom
      obtain ⟨k, hk⟩ := hdom
      exact hf k hk
    | pub =>
      rw [hx] at hdom
      obtain ⟨p, hp'⟩ := hdom
      exact hp p hp'
    | nat => rw [hx] at hs; exact absurd hs.symm hn
  have hsol : ∀ q ∈ p, Semantics.EqE AC
      ((tterm (e.symbols T) (constText consts) (queryName vars) q.lhs).inst θ)
      ((tterm (e.symbols T) (constText consts) (queryName vars) q.rhs).inst θ) := by
    intro q hq
    exact hsat _ (hts ▸ List.mem_map.2 ⟨q, hq, rfl⟩)
  -- the answers
  let bindsOf : Substitution T.Sig → List (Variable × TamarinAlgebra.Term T.Sig) :=
    fun σ => qv.map fun v => (v, σ.image v)
  have hvals : ∀ σ : Substitution T.Sig, (bindsOf σ).map (·.2) = (problemVars p).map σ.image := by
    intro σ; simp only [bindsOf, qv, List.map_map]; rfl
  let dec : Substitution T.Sig → Variable → Var := fun σ =>
    unifName keep vars (bindsOf σ) (((bindsOf σ).map (·.2)).flatMap TamarinAlgebra.Term.variables)
  have hsub : ∀ σ : Substitution T.Sig, unifierSubst e T keep vars consts (bindsOf σ) =
      (bindsOf σ).map fun b =>
        (queryName vars b.1, tterm (e.symbols T) (constText consts) (dec σ) b.2) := fun _ => rfl
  have hW : Aligned (fun (σ : Substitution T.Sig) (o : Subst) =>
      unifierChecks (rowAtom consts) keep vars (bindsOf σ) = true ∧
      o = unifierSubst e T keep vars consts (bindsOf σ)) lσs σs := by
    refine aligned_share ?_ hal (Aligned.of_mapM h)
    intro a σ o hden hdec
    have hb : (problemVars p).mapM (fun v => (T.denote (a.image v)).map (v, ·)) =
        some (bindsOf σ) :=
      mapM_of_forall (fun v => by rw [hden v]; rfl) _
    simp only [decodeUnifier, hb] at hdec
    split at hdec
    · rename_i hc
      exact ⟨hc, (Option.some.inj hdec).symm⟩
    · cases hdec
  have hchk : ∀ σ ∈ lσs, unifierChecks (rowAtom consts) keep vars (bindsOf σ) = true := by
    intro σ hσ
    obtain ⟨o, -, hc, -⟩ := hW.mem_right σ hσ
    exact hc
  have hrows : ∀ σ ∈ lσs, RowOk (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0))
      (constText consts) (dec σ) ((problemVars p).map σ.image) := by
    intro σ hσ
    have hc := hchk σ hσ
    simp only [unifierChecks, Bool.and_eq_true] at hc
    rw [← hvals σ]
    exact rowOk_of_checks consts L k0 X p0 _ hc.1
  obtain ⟨σ, hσ, θ', hθ', heq, hout⟩ := unify_transfer ok.symbolsInjective
    (atomsInjective e T L k0 (consts.map PubConst.const ++ X) p0) (ok.axiomsExact hax)
    (ok.typed L k0 (consts.map PubConst.const ++ X) p0) hcs (constText consts) (queryName vars)
    hpa θ hθ hrep hsol dec hrows
  obtain ⟨o, ho, hc, rfl⟩ := hW.mem_right σ hσ
  refine ⟨_, ho, θ', hθ', ?_⟩
  intro x hx
  simp only [Subst.app]
  split
  · rename_i b hb
    have hbm := List.mem_of_find?_eq_some hb
    have hbx : b.1 = x := by simpa using List.find?_some hb
    rw [hsub σ] at hbm
    simp only [bindsOf, List.map_map, List.mem_map, Function.comp] at hbm
    obtain ⟨v, hvq, rfl⟩ := hbm
    rw [← hbx]
    exact heq v (mem_problemVars.1 hvq)
  · rename_i hnone
    simp only [unifierChecks, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    have hxe : θ' x = θ x := by
      rcases hc.2 x hx with hin | hnot
      · exfalso
        simp only [bindsOf, List.map_map, List.mem_map, Function.comp] at hin
        obtain ⟨v, hvq, hvx⟩ := hin
        have := List.find?_eq_none.1 hnone
          (queryName vars v, tterm (e.symbols T) (constText consts) (dec σ) (σ.image v))
          (by
            rw [hsub σ]
            simp only [bindsOf, List.map_map, List.mem_map, Function.comp]
            exact ⟨v, hvq, rfl⟩)
        simp [hvx] at this
      · apply hout x
        intro t ht v hv he
        apply hnot
        have ht' : t ∈ (bindsOf σ).map (·.2) := by rw [hvals σ]; exact ht
        exact List.mem_map.2 ⟨v, List.mem_flatMap.2 ⟨t, ht',
          (TamarinAlgebra.Term.mem_variables _ _).2 hv⟩, he⟩
    show Semantics.EqE AC (θ' x) (θ x)
    rw [hxe]
    exact .refl _

/-- **The library's unifier is sound**: every answer is a complete set of unifiers modulo the
    axioms of the signature's C and AC symbols. -/
theorem libUnifier_sound (sig : Signature) (hci : ConstInj PN) :
    (libUnifier sig).Sound FN PN sig := by
  intro keep E σs h
  simp only [libUnifier] at h
  split at h
  · cases h
  rename_i T hT
  split at h
  rotate_left
  · cases h
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  exact termUnifyIn_complete hc.1 (sigAxioms sig) hc.2 hci h

/-! ## The unifier of the certificate theorems -/

/-- The equations of a list of pairs, each by `f`; `none` if `f` gives none for a pair. -/
def collectEqs (f : TheoryTerm → TheoryTerm → Option Eqs) : Eqs → Option Eqs
  | [] => some []
  | p :: l =>
    match f p.1 p.2, collectEqs f l with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- **Decompose an equation at symbols that are neither AC nor commutative** (`N` lists the AC
    and commutative symbols), to the depth `n`: an equation between applications of such a
    symbol becomes the equations between the arguments; `none` if the symbols or the numbers
    of arguments differ, so that the sides are equal under no valuation. The fact and node
    symbols of the checker's encodings (`factTerm`, `nodeFact`) are such symbols. -/
def decompEq (N : List FunctionSymbolName) : Nat → TheoryTerm → TheoryTerm → Option Eqs
  | n + 1, .app f as, .app g bs =>
    if f ∈ N then (if g ∈ N then some [(.app f as, .app g bs)] else none)
    else if f = g ∧ as.length = bs.length then collectEqs (decompEq N n) (as.zip bs)
    else none
  | _, s, t => some [(s, t)]

/-- The depth to which the unifier decomposes equations. -/
def decompDepth : Nat := 64

/-- A binding affects earlier images only when the variable occurs in them. -/
private def propagate (x : Var) (u : TheoryTerm) (σ : Subst) : Subst :=
  if σ.any (fun p => p.2.occurs x) then
    σ.map (fun p => (p.1, p.2.substF fun y => if x = y then u else .var y))
  else σ

private theorem subst_absent (x : Var) (u t : TheoryTerm) (h : t.occurs x = false) :
    t.substF (fun y => if x = y then u else .var y) = t := by
  induction t using Term.ind' with
  | hvar y => simp [Term.occurs] at h; simp [Term.substF, Ne.symm h]
  | hconst => simp [Term.substF]
  | happ f ts ih =>
    simp only [Term.occurs, List.any_eq_false, Bool.not_eq_true] at h
    rw [Term.substF, List.map_congr_left (g := id) ?_, List.map_id]
    exact fun t ht => ih t ht (h ⟨t,ht⟩ (List.mem_attach _ _))

private theorem propagate_eq (x : Var) (u : TheoryTerm) (σ : Subst) :
    propagate x u σ = σ.map (fun p => (p.1, p.2.substF fun y => if x = y then u else .var y)) := by
  unfold propagate
  split
  · rfl
  · rename_i h
    simp only [Bool.not_eq_true, List.any_eq_false] at h
    rw [List.map_congr_left (g := id) ?_, List.map_id]
    intro p hp
    simp [subst_absent x u p.2 (h p hp)]

/-- Solve equations by binding variables only. A C or AC symbol can occur in an
    image, but we never decompose it. Apply the accumulated substitution on demand
    to the next pair. A clash, a failed occurs or sort check, or a pair of unequal
    applications leaves the entire problem to the general solver. -/
def bindOnly (σ : Subst) : Eqs → Option Subst
  | [] => some σ
  | (s, t) :: es =>
    let a := s.substF σ.app
    let b := t.substF σ.app
    if a = b then bindOnly σ es
    else
      let choice := match a, b with
        | .var x, u | u, .var x => varChoice x u
        | _, _ => .unknown
      match choice with
      | .bind x u =>
        bindOnly ((x, u) :: propagate x u σ) es
      | _ => none

section BindOnly

variable {AC : List Equation} {θ : Semantics.GSubst FN PN}

private theorem choice_eqE {x y : Var} {t u : TheoryTerm}
    (hc : varChoice x t = .bind y u) (h : Semantics.EqE AC (θ x) (t.inst θ)) :
    Semantics.EqE AC (θ y) (u.inst θ) := by
  unfold varChoice at hc
  split at hc
  · cases hc
  split at hc
  · cases hc; exact h
  split at hc
  · split at hc
    · cases hc; exact .symm h
    · cases hc
  · split at hc <;> cases hc
  · cases hc

/-- Each binding holds under the original valuation, up to the axioms. -/
private def AgreesMod (AC : List Equation) (θ : Semantics.GSubst FN PN) (σ : Subst) :=
  ∀ b ∈ σ, Semantics.EqE AC (θ b.1) (b.2.inst θ)

private theorem AgreesMod.app {σ : Subst} (h : AgreesMod AC θ σ) (y : Var) :
    Semantics.EqE AC ((σ.app y).inst θ) (θ y) := by
  unfold Subst.app
  split
  · rename_i b hb
    have hy : b.1 = y := by simpa using List.find?_some hb
    rw [← hy]; exact .symm (h b (List.mem_of_find?_eq_some hb))
  · simp only [Term.inst_var]; exact .refl _

private theorem bindOnly_agrees {es : Eqs} {σ τ : Subst} (h : bindOnly σ es = some τ)
    (hs : AgreesMod AC θ σ) (he : SatEqsMod AC θ es) : AgreesMod AC θ τ := by
  induction es generalizing σ with
  | nil => simp only [bindOnly, Option.some.injEq] at h; exact h ▸ hs
  | cons p es ih =>
    obtain ⟨s, t⟩ := p
    have htail : SatEqsMod AC θ es := fun e he' => he e (List.mem_cons_of_mem _ he')
    have hp : Semantics.EqE AC ((s.substF σ.app).inst θ) ((t.substF σ.app).inst θ) := by
      rw [Term.inst_comp, Term.inst_comp]
      exact .trans (Term.inst_eqE hs.app s)
        (.trans (he (s, t) (.head _)) (.symm (Term.inst_eqE hs.app t)))
    simp only [bindOnly] at h
    split at h
    · exact ih h hs htail
    split at h
    · rename_i x u hc
      have hx : Semantics.EqE AC (θ x) (u.inst θ) := by
        split at hc
        · apply choice_eqE hc; grind [Term.inst_var]
        · apply choice_eqE hc; apply Semantics.EqE.symm; grind [Term.inst_var]
        · cases hc
      refine ih h ?_ htail
      intro b hb
      simp only [propagate_eq, List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | ⟨p, hp', rfl⟩
      · exact hx
      simp only [Term.inst_comp]
      refine .trans (hs p hp') (Term.inst_eqE (fun y => ?_) p.2)
      split
      · subst y; exact hx
      · simp only [Term.inst_var]; exact .refl _
    · cases h


/-- Every solution of the equations instantiates the returned substitution using
    the original valuation. No normalization or freshness assumption is needed. -/
theorem bindOnly_complete {sig : Signature} {keep : List Var} {E : Eqs} {τ : Subst}
    (h : bindOnly [] E = some τ) : CompleteUnifiers FN PN sig AC keep E [τ] := by
  intro θ hθ he
  have hs := bindOnly_agrees h (by simp [AgreesMod]) he
  exact ⟨τ, .head _, θ, hθ, fun x _ => hs.app x⟩

end BindOnly

/-- Share the prepared library unifier across all queries for this signature. -/
@[noinline] def hybridRun (N : List FunctionSymbolName) (lib : Unifier) (keep : Thunk (List Var)) (E : Eqs) :
    Option (List Subst) :=
  if eqsAxFree N E then synUnifier.run keep E
  else
    match collectEqs (decompEq N decompDepth) E with
    | none => some []
    | some E' =>
      if eqsAxFree N E' then synUnifier.run keep E'
      else
        match bindOnly [] E' with
        | some τ => some [τ]
        | none => lib.run keep E'

/-- **The checker's unifier for a signature with C and AC symbols**: syntactic unification
    (`synUnifier`: at most one answer, the most general unifier) for
    equations whose terms apply no C or AC symbol of the signature. The others are decomposed
    at the other symbols (`decompEq`). Solve the remaining equations syntactically if
    free of C and AC, by variable elimination if possible, and otherwise by
    `tamarin-algebra` (`libUnifier`) modulo the axioms. -/
def hybridUnifier (sig : Signature) : Unifier :=
  ⟨hybridRun ((sigSyms sig).ac ++ (sigSyms sig).c) (libUnifier sig)⟩

section Decompose

variable {S : ACSyms} {AC : List Equation}

theorem collectEqs_sat {f : TheoryTerm → TheoryTerm → Option Eqs} {θ : Semantics.GSubst FN PN} :
    ∀ {l E' : Eqs}, (∀ p ∈ l, ∀ E0, f p.1 p.2 = some E0 →
        Semantics.EqE AC (p.1.inst θ) (p.2.inst θ) → SatEqsMod AC θ E0) →
      collectEqs f l = some E' → SatEqsMod AC θ l → SatEqsMod AC θ E'
  | [], E', _, h, _ => by cases h; intro e he; cases he
  | p :: l, E', hf, h, hsat => by
    unfold collectEqs at h
    split at h
    · rename_i a b ha hb
      cases h
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hf p List.mem_cons_self a ha (hsat p List.mem_cons_self) e he
      · exact collectEqs_sat (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hb
          (fun q hq => hsat q (List.mem_cons_of_mem _ hq)) e he
    · cases h

theorem collectEqs_none {f : TheoryTerm → TheoryTerm → Option Eqs} {θ : Semantics.GSubst FN PN} :
    ∀ {l : Eqs}, (∀ p ∈ l, f p.1 p.2 = none → ¬ Semantics.EqE AC (p.1.inst θ) (p.2.inst θ)) →
      collectEqs f l = none → ¬ SatEqsMod AC θ l
  | [], _, h, _ => by cases h
  | p :: l, hf, h, hsat => by
    cases ha : f p.1 p.2 with
    | none => exact hf p List.mem_cons_self ha (hsat p List.mem_cons_self)
    | some a =>
      cases hb : collectEqs f l with
      | none =>
        exact collectEqs_none (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hb
          (fun q hq => hsat q (List.mem_cons_of_mem _ hq))
      | some b => simp [collectEqs, ha, hb] at h

/-- If every equation of a list that a valuation satisfies gives equations that it satisfies,
    the list gives equations that the valuation satisfies. -/
theorem collectEqs_spec {f : TheoryTerm → TheoryTerm → Option Eqs} {θ : Semantics.GSubst FN PN}
    {l : Eqs}
    (hf : ∀ p ∈ l, Semantics.EqE AC (p.1.inst θ) (p.2.inst θ) →
      ∃ E1, f p.1 p.2 = some E1 ∧ SatEqsMod AC θ E1)
    (hsat : SatEqsMod AC θ l) : ∃ E', collectEqs f l = some E' ∧ SatEqsMod AC θ E' := by
  cases hc : collectEqs f l with
  | some E' =>
    refine ⟨E', rfl, collectEqs_sat (fun p hm E0 hE0 hp => ?_) hc hsat⟩
    obtain ⟨E1, h1, h2⟩ := hf p hm hp
    rw [hE0] at h1; cases h1; exact h2
  | none =>
    exfalso
    refine collectEqs_none (fun p hm hn hp => ?_) hc hsat
    obtain ⟨E1, h1, -⟩ := hf p hm hp
    rw [hn] at h1; cases h1

/-- A valuation that makes the sides of an equation equal modulo the axioms satisfies the
    equations it decomposes into, and there are such equations. -/
theorem decompEq_spec (hax : ACAxioms S AC) (θ : Semantics.GSubst FN PN) :
    ∀ (n : Nat) (s t : TheoryTerm), Semantics.EqE AC (s.inst θ) (t.inst θ) →
      ∃ E', decompEq (S.ac ++ S.c) n s t = some E' ∧ SatEqsMod AC θ E' := by
  intro n
  induction n with
  | zero =>
    intro s t hst
    refine ⟨[(s, t)], by simp [decompEq], ?_⟩
    intro e he; simp only [List.mem_singleton] at he; subst he; exact hst
  | succ n ih =>
    intro s t hst
    have triv : SatEqsMod AC θ [(s, t)] := by
      intro e he; simp only [List.mem_singleton] at he; subst he; exact hst
    match s, t, hst, triv with
    | .app f as, .app g bs, hst, triv =>
      unfold decompEq
      by_cases hf : f ∈ S.ac ++ S.c
      · simp only [hf, ↓reduceIte]
        by_cases hg : g ∈ S.ac ++ S.c
        · simp only [hg, ↓reduceIte]; exact ⟨_, rfl, triv⟩
        · exfalso
          have hg' : ¬ (g ∈ S.ac ∨ g ∈ S.c) := fun h => hg (List.mem_append.2 h)
          simp only [Term.inst_app] at hst
          obtain ⟨args', he, -⟩ := eqE_app_free hax (fun h => hg' (.inl h)) (fun h => hg' (.inr h)) hst.symm
          cases he; exact hg hf
      · simp only [hf, ↓reduceIte]
        have hf' : ¬ (f ∈ S.ac ∨ f ∈ S.c) := fun h => hf (List.mem_append.2 h)
        simp only [Term.inst_app] at hst
        obtain ⟨args', he, hmap⟩ := eqE_app_free hax (fun h => hf' (.inl h)) (fun h => hf' (.inr h)) hst
        cases he
        have hlen : as.length = bs.length := by
          have := congrArg List.length hmap
          simpa using this.symm
        simp only [hlen, and_self, ↓reduceIte]
        have hmap' : bs.map (fun a => cn S (a.inst θ)) = as.map (fun a => cn S (a.inst θ)) := by
          simpa [List.map_map, Function.comp_def] using hmap
        have hz : SatEqsMod AC θ (as.zip bs) := fun p hp =>
          (cn_eq_iff hax).1 (zip_of_map_eq hmap'.symm p hp)
        exact collectEqs_spec (fun p _ hp => ih p.1 p.2 hp) hz
    | .var _, t, _, triv => exact ⟨_, by simp [decompEq], triv⟩
    | .pub _, t, _, triv => exact ⟨_, by simp [decompEq], triv⟩
    | .app _ _, .var _, _, triv => exact ⟨_, by simp [decompEq], triv⟩
    | .app _ _, .pub _, _, triv => exact ⟨_, by simp [decompEq], triv⟩

end Decompose

/-- Decomposition and variable elimination preserve completeness for any
    sound solver of the residual equations. -/
theorem hybridRun_sound (sig : Signature) (hci : ConstInj PN) {lib : Unifier}
    (hl : lib.Sound FN PN sig) :
    Unifier.Sound FN PN sig ⟨hybridRun ((sigSyms sig).ac ++ (sigSyms sig).c) lib⟩ := by
  intro keep E σs h
  simp only [hybridRun] at h
  split at h
  · exact synUnifier_complete_axFree (sigAxioms sig) hci ‹_› h
  · have hdec : ∀ θ : Semantics.GSubst FN PN, SatEqsMod sig.acEquations θ E →
        ∃ E', collectEqs (decompEq ((sigSyms sig).ac ++ (sigSyms sig).c) decompDepth) E = some E' ∧
          SatEqsMod sig.acEquations θ E' := by
      intro θ hsat
      exact collectEqs_spec
        (fun p _ hp => decompEq_spec (sigAxioms sig) θ decompDepth p.1 p.2 hp) hsat
    split at h
    · rename_i hn
      cases h
      intro θ _ hsat
      obtain ⟨E', hE', -⟩ := hdec θ hsat
      rw [hn] at hE'; cases hE'
    · rename_i E' hE'
      have hc : CompleteUnifiers FN PN sig sig.acEquations keep E' σs := by
        split at h
        · exact synUnifier_complete_axFree (sigAxioms sig) hci ‹_› h
        · split at h
          · cases h; exact bindOnly_complete ‹_›
          · exact hl keep E' σs h
      intro θ hθ hsat
      obtain ⟨E1, h1, h2⟩ := hdec θ hsat
      rw [hE'] at h1; cases h1
      exact hc θ hθ h2

/-- **The hybrid unifier is sound**, for every signature: every answer is a complete set of
    unifiers modulo the axioms of the signature's C and AC symbols. -/
theorem hybridUnifier_sound (sig : Signature) (hci : ConstInj PN) :
    (hybridUnifier sig).Sound FN PN sig :=
  hybridRun_sound sig hci (libUnifier_sound sig hci)

end Tamarin.Cert.Algebra
