/-
  The variants of a list of theory terms, computed by
  `tamarin-algebra`, and their completeness in the semantics.

  `termVariants sig fuel ts` encodes the terms `ts` of a theory with the signature `sig`
  (`encTerms`: the variable `x` is the library's variable with the position of `x` among the
  variables of `ts` as identifier, the quoted constant `'c'` the public name with the
  position of `c` among the constants of `ts`), calls `TamarinAlgebra.Api.variants`, and
  reads each row's values back as theory terms (`decodeRow`). It returns `none` when the
  library gives up, and when a check on the query or on a row fails:

  * `queryChecks`: the denotation of the encoded query, read back, is `ts`; its names are
    the constants of `ts`; its variables have the sorts of their names, and none is of sort
    *nat*;
  * `rowChecks`: the names of a row's values are constants of `ts`, different variables of
    the row get different names, and every variable has the sort *msg*, *fresh* or *pub* of
    its name.

  `termVariantsChecked sig fuel ts family` is the same with `TamarinAlgebra.Api.variantsCheck`
  on a given family of substitutions in place of the library's search: the kernel evaluates
  it (`decide +kernel`), and the library's statement about it has the conclusion of the one
  about the search (`VariantCall`). `termFamily` computes a family with the search; no
  statement is about it. `termVariantsCheckedK` is `termVariantsChecked` with the library's
  `Api.variantsCheckK`, the form of the same call for the kernel (`termVariantsCheckedK_eq`).

  `ruleChecks`: the rewrite rules of the signature, with those of its built-in theories, agree
  with the rules of the encoded theory modulo the axioms (the library's
  `Api.Theory.rulesAgree`, for the list `Encoding.rules` of the signature's own rewrite
  rules); the table that the library reads from that list is rule by rule the list
  (`exactChecks`), and the rules are between declared terms. `rules_of_checks`: on a certified
  theory that table is then range restricted and a canonical presentation, with the variant
  replies of the rules of the theory (the library's `Api.rulesAgree_canonical`).

  `termVariants_complete` (and `termVariantsChecked_complete`, both from
  `termVariantsSig_complete`): if the signature passes `sigChecks` (the library certifies the
  encoded theory, `symbolChecks`, and `ruleChecks`) and has no natural numbers, then for every
  valuation `θ` that respects sorts and has values in normal form modulo the axioms of the
  signature's C and AC symbols there are a row of `termVariants sig fuel ts` and a valuation
  `σ` that respects sorts such that each term of the row under `σ` is a message over the
  signature, in normal form modulo the axioms, and equal modulo the equations of the
  signature to the corresponding term of `ts` under `θ` (from `variants_transfer`,
  `Cert/Algebra/Modulo.lean`). The types of fresh values and public constants are arbitrary:
  the proof numbers the names of the values of `θ` (`Cert/Algebra/Encoding.lean`;
  `SymOk.rep_built`: a message over the signature is the message of a live term).
-/
import TamarinCert.Algebra.Encoding
import TamarinCertCore.Unify

namespace Tamarin.Cert.Algebra

open Tamarin.Semantics Tamarin.Replay.Algebra
open TamarinAlgebra (HasSort EquivB Variable Substitution Subsort SortId)
open TamarinAlgebra.Rewriting (ruleRoot Aligned Observed CompleteVariants)
open TamarinAlgebra.MaudeOperations (CanonicalPresentation VariantReply)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {FN PN : Type} [DecidableEq FN] [DecidableEq PN]

/-! ## The names of a message -/

mutual
/-- The fresh values of a message. -/
def msgFresh : Msg FN PN → List FN
  | .fresh k => [k]
  | .pub _ => []
  | .var x => nomatch x
  | .app _ args => msgFreshs args
def msgFreshs : List (Msg FN PN) → List FN
  | [] => []
  | a :: l => msgFresh a ++ msgFreshs l
end

mutual
/-- The public constants of a message. -/
def msgPub : Msg FN PN → List PN
  | .fresh _ => []
  | .pub p => [p]
  | .var x => nomatch x
  | .app _ args => msgPubs args
def msgPubs : List (Msg FN PN) → List PN
  | [] => []
  | a :: l => msgPub a ++ msgPubs l
end

theorem mem_msgFreshs {k : FN} : ∀ {args : List (Msg FN PN)} {a : Msg FN PN}, a ∈ args →
    k ∈ msgFresh a → k ∈ msgFreshs args
  | b :: l, a, ha, hk => by
    simp only [msgFreshs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl hk
    · exact .inr (mem_msgFreshs ha hk)

theorem mem_msgPubs {p : PN} : ∀ {args : List (Msg FN PN)} {a : Msg FN PN}, a ∈ args →
    p ∈ msgPub a → p ∈ msgPubs args
  | b :: l, a, ha, hk => by
    simp only [msgPubs, List.mem_append]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl hk
    · exact .inr (mem_msgPubs ha hk)

/-- **Every message over the signature with names in `L` and `P` is the message of a live
    term**, which is a name of the message's sort if the message is a name. -/
theorem SymOk.rep_built {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature} {S : ACSyms}
    (ok : SymOk e T sig S) (hnat : sig.nat = false) (L : List FN) (k0 : FN) (P : List PN) (p0 : PN) :
    ∀ m : Msg FN PN, m.Built sig → (∀ k ∈ msgFresh m, k ∈ L) → (∀ p ∈ msgPub m, p ∈ P) →
    ∃ a : TamarinAlgebra.Term T.Sig, Live (liveAtom L P) a ∧
      (∀ ρ, (names e T (atomMsg L k0 P p0)).term ρ a = m) ∧
      (∀ k, m = .fresh k → HasSort a .fresh) ∧ (∀ p, m = .pub p → HasSort a .pub) := by
  intro m
  induction m using Semantics.Msg.ind with
  | hpub p =>
    intro _ _ hP
    have hi : P.idxOf p < P.length := List.idxOf_lt_length_of_mem (hP p (by simp [msgPub]))
    obtain ⟨-, hof, hsort, -⟩ := TamarinAlgebra.Api.sig_names T
    refine ⟨.atom (T.name (P.idxOf p) .pub), ?_, fun ρ => ?_, fun k h => (by cases h), fun _ _ => ?_⟩
    · show liveName L P (T.nameOf (T.name (P.idxOf p) .pub))
      rw [hof]
      exact ⟨hi, by rw [List.getElem_idxOf hi]⟩
    · show atomMsg L k0 P p0 (T.nameOf (T.name (P.idxOf p) .pub)) = _
      rw [hof]
      simp [atomMsg, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
    · have := HasSort.atom (sig := T.Sig) (T.name (P.idxOf p) .pub)
      rwa [hsort] at this
  | hfresh k =>
    intro _ hL _
    have hi : L.idxOf k < L.length := List.idxOf_lt_length_of_mem (hL k (by simp [msgFresh]))
    obtain ⟨-, hof, hsort, -⟩ := TamarinAlgebra.Api.sig_names T
    refine ⟨.atom (T.name (L.idxOf k) .fresh), ?_, fun ρ => ?_, fun _ _ => ?_, fun p h => (by cases h)⟩
    · show liveName L P (T.nameOf (T.name (L.idxOf k) .fresh))
      rw [hof]
      exact ⟨hi, by rw [List.getElem_idxOf hi]⟩
    · show atomMsg L k0 P p0 (T.nameOf (T.name (L.idxOf k) .fresh)) = _
      rw [hof]
      simp [atomMsg, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
    · have := HasSort.atom (sig := T.Sig) (T.name (L.idxOf k) .fresh)
      rwa [hsort] at this
  | happ f args ih =>
    intro hb hL hP
    cases hb with
    | nat _ hn _ => rw [hnat] at hn; cases hn
    | app _ _ hsym hargs =>
      have hall : ∀ x ∈ args, ∃ a : TamarinAlgebra.Term T.Sig, Live (liveAtom L P) a ∧
          (∀ ρ, (names e T (atomMsg L k0 P p0)).term ρ a = x) := by
        intro x hx
        obtain ⟨a, h1, h2, -⟩ := ih x hx (hargs _ hx)
          (fun k hk => hL k (by simp only [msgFresh]; exact mem_msgFreshs hx hk))
          (fun p hp => hP p (by simp only [msgPub]; exact mem_msgPubs hx hp))
        exact ⟨a, h1, h2⟩
      rcases ok.symbol hsym with ⟨g, hg, har⟩ | ⟨g, hg, har⟩ | ⟨g, hg, har⟩
      · have hall' : ∀ i : Fin args.length, ∃ a : TamarinAlgebra.Term T.Sig, Live (liveAtom L P) a ∧
            (∀ ρ, (names e T (atomMsg L k0 P p0)).term ρ a = args[i]) :=
          fun i => hall _ (List.getElem_mem _)
        refine ⟨.free g (fun i => (hall' (Fin.cast har i)).choose),
          fun i => (hall' (Fin.cast har i)).choose_spec.1, fun ρ => ?_, fun k h => (by cases h),
          fun p h => (by cases h)⟩
        show Semantics.Term.app ((e.symbols T).free g) _ = _
        rw [hg]
        congr 1
        apply List.ext_getElem (by simp only [List.length_ofFn]; exact har)
        intro i h1 h2
        simp only [List.getElem_ofFn]
        exact (hall' _).choose_spec.2 ρ
      · match args, har, hall with
        | [x, y], _, hall =>
          obtain ⟨a, ha1, ha2⟩ := hall x (by simp)
          obtain ⟨b, hb1, hb2⟩ := hall y (by simp)
          refine ⟨.comm g a b, ⟨ha1, hb1⟩, fun ρ => ?_, fun k h => (by cases h),
            fun p h => (by cases h)⟩
          show Semantics.Term.app ((e.symbols T).comm g) [_, _] = _
          rw [hg, ha2 ρ, hb2 ρ]
      · match args, har, hall with
        | [x, y], _, hall =>
          obtain ⟨a, ha1, ha2⟩ := hall x (by simp)
          obtain ⟨b, hb1, hb2⟩ := hall y (by simp)
          refine ⟨.ac g a b, ⟨ha1, hb1⟩, fun ρ => ?_, fun k h => (by cases h),
            fun p h => (by cases h)⟩
          show Semantics.Term.app ((e.symbols T).ac g) [_, _] = _
          rw [hg, ha2 ρ, hb2 ρ]

theorem idxOf_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) (a : α) : ∀ l : List α, (l.map f).idxOf (f a) = l.idxOf a
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, idxOf_map hinj a l]
    by_cases h : x = a
    · simp [h]
    · have : f x ≠ f a := fun h' => h (hinj _ _ h')
      simp [h, this]

/-! ## Encoding theory terms, reading terms back -/

def encSort : MSort → SortId
  | .msg => .msg
  | .fresh => .fresh
  | .pub => .pub
  | .nat => .nat

def decSort : SortId → MSort
  | .fresh => .fresh
  | .pub => .pub
  | .nat => .nat
  | _ => .msg

mutual
/-- The quoted constants of a theory term. -/
def termConsts : TheoryTerm → List String
  | .fresh k => nomatch k
  | .pub c => [c]
  | .var _ => []
  | .app _ args => termConstsList args
def termConstsList : List TheoryTerm → List String
  | [] => []
  | t :: ts => termConsts t ++ termConstsList ts
end

mutual
/-- A theory term as a term of the library's interface: variables and constants are numbered
    by their positions in `vars` and `consts`. -/
def encTerm (e : Encoding) (vars : List Var) (consts : List String) : TheoryTerm → Option TamarinAlgebra.Api.Term
  | .fresh k => nomatch k
  | .pub c => some (.name (consts.idxOf c) .pub)
  | .var x => some (.var (vars.idxOf x) (encSort x.sort))
  | .app f args =>
    match e.symbol f, encTerms e vars consts args with
    | some g, some as => some (.app g as)
    | _, _ => none
def encTerms (e : Encoding) (vars : List Var) (consts : List String) :
    List TheoryTerm → Option (List TamarinAlgebra.Api.Term)
  | [] => some []
  | t :: ts =>
    match encTerm e vars consts t, encTerms e vars consts ts with
    | some x, some xs => some (x :: xs)
    | _, _ => none
end

/-- The variable of the query with the identifier of `v`. -/
def queryName (vars : List Var) (v : Variable) : Var := vars[v.id]?.getD ⟨"", .msg⟩

/-- Find the first query variable mapped to this variable of the answer.
    Check the image before looking up the query variable by position. -/
def boundName {s : TamarinAlgebra.Signature} (vars : List Var)
    (binds : List (Variable × TamarinAlgebra.Term s)) (w : Variable) : Option Var :=
  binds.findSome? fun (v,t) =>
    match t with
    | .var u =>
      if u == w then
        let x := queryName vars v
        if encSort x.sort == w.sort then some x else none
      else none
    | _ => none

/-- The name of a variable `w` of a row: that of the first variable of the query, of the
    sort of `w`, that the row's substitution (`binds`) sends to `w`, and otherwise `v.i` for
    the position `i` of `w` among the row's variables. -/
def rowName {s : TamarinAlgebra.Signature} (vars : List Var)
    (binds : List (Variable × TamarinAlgebra.Term s)) (rowVars : List Variable) (w : Variable) : Var :=
  match boundName vars binds w with
  | some x => x
  | none => ⟨"v." ++ toString (rowVars.idxOf w), decSort w.sort⟩

/-- The text of the constant that a public name denotes: the entry of the name's identifier
    (`Theory.nameOf`). -/
def constText {T : TamarinAlgebra.Api.Theory} (consts : List String) (a : T.Sig.Atom) : String :=
  consts[(T.nameOf a).1]?.getD ""

/-- A name of the query, by identifier and sort: a public name whose number is the position
    of a constant. -/
def isQueryName (consts : List String) : Nat × SortId → Bool
  | (i, .pub) => decide (i < consts.length) && consts.idxOf (consts[i]?.getD "") == i
  | _ => false

/-- A name of the query: a public name whose number is the position of a constant. -/
def queryAtom {T : TamarinAlgebra.Api.Theory} (consts : List String) (a : T.Sig.Atom) : Bool :=
  isQueryName consts (T.nameOf a)

/-- A name of a row that can be read back, by identifier and sort: a public name with the
    number of a constant. -/
def isRowName (consts : List String) : Nat × SortId → Bool
  | (i, .pub) => decide (i < consts.length)
  | _ => false

/-- A name of a row that can be read back: a public name with the number of a constant. -/
def rowAtom {T : TamarinAlgebra.Api.Theory} (consts : List String) (a : T.Sig.Atom) : Bool :=
  isRowName consts (T.nameOf a)

/-- Every name of the term passes `ok`. -/
def atomsAll {s : TamarinAlgebra.Signature} (ok : s.Atom → Bool) : TamarinAlgebra.Term s → Bool
  | .var _ => true
  | .atom a => ok a
  | .free _ args => (List.ofFn fun i => atomsAll ok (args i)).all id
  | .comm _ a b | .ac _ a b => atomsAll ok a && atomsAll ok b

theorem atoms_of_atomsAll {s : TamarinAlgebra.Signature} {ok : s.Atom → Bool} :
    ∀ {t : TamarinAlgebra.Term s}, atomsAll ok t = true → Atoms (fun a => ok a = true) t := by
  intro t
  induction t with
  | var => exact fun _ => trivial
  | atom a => exact id
  | free f args ih =>
    intro h i
    exact ih i (List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | comm _ _ _ ia ib | ac _ _ _ ia ib =>
    intro h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ia ha, ib hb⟩

/-- The checks on the denotation `q` of the encoded query. -/
def queryChecks (e : Encoding) (T : TamarinAlgebra.Api.Theory) (vars : List Var) (consts : List String)
    (ts : List TheoryTerm) (q : List (TamarinAlgebra.Term T.Sig)) : Bool :=
  q.map (tterm (e.symbols T) (constText consts) (queryName vars)) == ts &&
  q.all (atomsAll (queryAtom consts)) &&
  (q.flatMap TamarinAlgebra.Term.variables).all fun v =>
    encSort (queryName vars v).sort == v.sort && v.sort != .nat

/-- The checks on the values of a row, read with the variable names `vn`: the atoms are
    names of the row, different variables have different names, and a name has the sort of
    its variable. The names are computed once, as the table `tbl` of the variables with
    their names. -/
def rowChecks {s : TamarinAlgebra.Signature} (ok : s.Atom → Bool) (vn : Variable → Var)
    (vals : List (TamarinAlgebra.Term s)) : Bool :=
  let tbl := (vals.flatMap TamarinAlgebra.Term.variables).eraseDups.map fun v => (v, vn v)
  vals.all (atomsAll ok) &&
  tbl.all (fun p => tbl.all fun q => p.2 != q.2 || p.1 == q.1) &&
  tbl.all (fun p => (p.1.sort == .msg && p.2.sort == .msg) ||
    (p.1.sort == .fresh && p.2.sort == .fresh) || (p.1.sort == .pub && p.2.sort == .pub))

/-- The values of a row as theory terms, if they pass the checks. -/
def decodeRow (e : Encoding) (T : TamarinAlgebra.Api.Theory) (vars : List Var) (consts : List String)
    (qvars : List Variable) (row : TamarinAlgebra.Api.Variant) : Option (List TheoryTerm) :=
  match row.values.mapM T.denote, qvars.mapM (fun v => (T.denote (row.subst.image v)).map (v, ·)) with
  | some vals, some binds =>
    let vn := rowName vars binds (vals.flatMap TamarinAlgebra.Term.variables)
    if rowChecks (rowAtom consts) vn vals then
      some (vals.map (tterm (e.symbols T) (constText consts) vn))
    else none
  | _, _ => none

/-- The variants of the terms `ts` in the encoded theory `T`, from a reply `call` of the
    library to the encoded terms: the values of each row. -/
def termVariantsOf (e : Encoding) (T : TamarinAlgebra.Api.Theory) (ts : List TheoryTerm)
    (call : List TamarinAlgebra.Api.Term → TamarinAlgebra.Api.Reply (List TamarinAlgebra.Api.Variant)) :
    Option (List (List TheoryTerm)) :=
  let vars := Term.varsList ts
  let consts := termConstsList ts
  match encTerms e vars consts ts with
  | none => none
  | some xs =>
    match xs.mapM T.denote with
    | none => none
    | some q =>
      if queryChecks e T vars consts ts q then
        match call xs with
        | .answer rows => rows.mapM (decodeRow e T vars consts (q.flatMap TamarinAlgebra.Term.variables))
        | _ => none
      else none

/-- **A reply of the library that denotes a complete family of variants**: what
    `Api.variants_correct` says of `Api.variants`, and `Api.variantsCheck_correct` of
    `Api.variantsCheck`. -/
def VariantCall (T : TamarinAlgebra.Api.Theory)
    (call : List TamarinAlgebra.Api.Term → TamarinAlgebra.Api.Reply (List TamarinAlgebra.Api.Variant)) : Prop :=
  ∀ xs rows, call xs = .answer rows →
    ∃ R q rows', T.equations = some R ∧ xs.mapM T.denote = some q ∧
      Aligned T.DenotesVariant rows rows' ∧
      TamarinAlgebra.MaudeOperations.VariantReply (ruleRoot R) q [] rows'

/-- The variant algebra certifies exactly the declared equations. Completion
    rules serve ordered root reduction, without adding equations or variants. -/
def statedTheory (sig : Signature) : Option TamarinAlgebra.Api.Theory :=
  (Encoding.ofSignature sig []).theory { sig with rules := sig.stated }

/-- **The variants of a list of theory terms**: the lists of their values, one for each
    variant that `tamarin-algebra` computes; `none` if the library gives up or a check
    fails. -/
def termVariants (sig : Signature) (fuel : Nat) (ts : List TheoryTerm) : Option (List (List TheoryTerm)) :=
  match statedTheory sig with
  | none => none
  | some T => termVariantsOf (Encoding.ofSignature sig []) T ts fun xs => TamarinAlgebra.Api.variants T xs fuel

/-- The family of substitutions of the variants of a list of theory terms that
    `tamarin-algebra` computes (`Api.variants`), in the library's terms: the input of
    `termVariantsChecked`. It is not part of any statement. -/
def termFamily (sig : Signature) (fuel : Nat) (ts : List TheoryTerm) : Option (List TamarinAlgebra.Api.Subst) :=
  match statedTheory sig with
  | none => none
  | some T =>
    match encTerms (Encoding.ofSignature sig []) (Term.varsList ts) (termConstsList ts) ts with
    | none => none
    | some xs =>
      match TamarinAlgebra.Api.variants T xs fuel with
      | .answer rows => some (rows.map (·.subst))
      | _ => none

/-- **The variants of a list of theory terms, from a given family of substitutions that
    `tamarin-algebra` checks** (`Api.variantsCheck`, which the kernel evaluates): the lists of
    their values, one for each member of the family; `none` if the library does not accept
    the family as complete or a check fails. -/
def termVariantsChecked (sig : Signature) (fuel : Nat) (ts : List TheoryTerm)
    (family : List TamarinAlgebra.Api.Subst) : Option (List (List TheoryTerm)) :=
  match statedTheory sig with
  | none => none
  | some T =>
    termVariantsOf (Encoding.ofSignature sig []) T ts fun xs =>
      TamarinAlgebra.Api.variantsCheck T xs family fuel

/-- `termVariantsChecked` with the library's `Api.variantsCheckK` for `Api.variantsCheck`: the
    same value (`termVariantsCheckedK_eq`), in a form that the kernel evaluates in less time
    and memory. It is in no statement but that equation. -/
def termVariantsCheckedK (sig : Signature) (fuel : Nat) (ts : List TheoryTerm)
    (family : List TamarinAlgebra.Api.Subst) : Option (List (List TheoryTerm)) :=
  match statedTheory sig with
  | none => none
  | some T =>
    termVariantsOf (Encoding.ofSignature sig []) T ts fun xs =>
      TamarinAlgebra.Api.variantsCheckK T xs family fuel

theorem termVariantsCheckedK_eq (sig : Signature) (fuel : Nat) (ts : List TheoryTerm)
    (family : List TamarinAlgebra.Api.Subst) :
    termVariantsCheckedK sig fuel ts family = termVariantsChecked sig fuel ts family := by
  simp only [termVariantsCheckedK, termVariantsChecked, TamarinAlgebra.Api.variantsCheckK_eq]

/-- **The rewrite rules of the signature agree with the rules of the encoded theory modulo the
    axioms**: the library accepts the list of the signature's rewrite rules, with those of its
    built-in theories (`Signature.rewriteRules`, encoded by `Encoding.rules`), as agreeing with
    the rules of the theory (`Api.Theory.rulesAgree`: each is an instance modulo the axioms of
    a rule of the theory, and each stated equation of the theory an instance of one of them);
    the table that the library reads from that list (`Api.Theory.problem`) is rule by rule
    the list (`exactChecks`); and the rules are between declared terms. -/
def ruleChecks (sig : Signature) (T : TamarinAlgebra.Api.Theory) : Bool :=
  match (Encoding.ofSignature sig []).rules sig.rewriteRules with
  | none => false
  | some L =>
    T.rulesAgree L &&
    (match T.problem L with
      | some P => exactChecks ((Encoding.ofSignature sig []).symbols T) sig.rewriteRules P
      | none => false) &&
    sig.rewriteRules.all fun r =>
      EquationTerm.declaredB sig r.lhs && EquationTerm.declaredB sig r.rhs

/-- **The checks on a signature**: the library certifies the encoded theory with the given
    budget, the encoded signature has the signature's symbols (`symbolChecks`), and the
    rewrite rules of the signature agree with the rules of the encoded theory modulo the
    axioms (`ruleChecks`). -/
def sigChecks (sig : Signature) (budget : Nat) : Bool :=
  match statedTheory sig with
  | none => false
  | some T =>
    decide (TamarinAlgebra.Api.certify T budget = .accepted) &&
    symbolChecks (Encoding.ofSignature sig []) T sig (sigSyms sig) &&
    ruleChecks sig T

/-- **The rewrite rules of a signature that passes `ruleChecks`, on a certified theory**: the
    library reads them as a rule table `P` that is rule by rule the list (`Exact`), range
    restricted and a canonical presentation, and a variant reply for the rules `R` of the
    theory is one for `P` (the library's `Api.certify_sound` and `Api.rulesAgree_canonical`);
    the rules are between declared terms. -/
theorem rules_of_checks {sig : Signature} {T : TamarinAlgebra.Api.Theory} {budget : Nat}
    (hcert : TamarinAlgebra.Api.certify T budget = .accepted) (h : ruleChecks sig T = true) :
    ∃ (R P : TamarinAlgebra.Problem T.Sig), T.equations = some R ∧
      Exact ((Encoding.ofSignature sig []).symbols T) sig.rewriteRules P ∧
      TamarinAlgebra.ReferenceReduction.Bound P ∧ CanonicalPresentation (ruleRoot P) ∧
      (∀ q avoid rows, VariantReply (ruleRoot R) q avoid rows → VariantReply (ruleRoot P) q avoid rows) ∧
      ∀ r ∈ sig.rewriteRules,
        EquationTerm.declaredB sig r.lhs = true ∧ EquationTerm.declaredB sig r.rhs = true := by
  obtain ⟨R, hR, hbound, hc, -⟩ := TamarinAlgebra.Api.certify_sound hcert
  unfold ruleChecks at h
  split at h
  · cases h
  rename_i L hL
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hag, hex⟩, hdecl⟩ := h
  obtain ⟨P, hP, -, -, hb, hcp, -, -, hv⟩ := TamarinAlgebra.Api.rulesAgree_canonical hR hag
  simp only [hP] at hex
  exact ⟨R, P, hR, exact_of_checks hex, hb hbound, hcp hc,
    fun q avoid rows hr => (hv q avoid rows).2 hr, hdecl⟩

/-! ## Completeness -/

theorem mapM_of_forall {α β : Type} {f : α → Option β} {g : α → β} (h : ∀ a, f a = some (g a)) :
    ∀ l : List α, l.mapM f = some (l.map g)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, h a, mapM_of_forall h l]

/-- Two lists in correspondence with a third are in correspondence with each other. -/
theorem aligned_share {α β γ : Type} {P : α → β → Prop} {Q : α → γ → Prop} {W : β → γ → Prop}
    (hW : ∀ x y z, P x y → Q x z → W y z) {xs : List α} {ys : List β} {zs : List γ}
    (t : Aligned P xs ys) (u : Aligned Q xs zs) : Aligned W ys zs :=
  Aligned.zip3 (fun y x z p q => hW x y z p q) t.flip u.flip

variable [PubConst PN]

/-- The values of a row that passes the checks can be read as theory terms. -/
theorem rowOk_of_checks {e : Encoding} {T : TamarinAlgebra.Api.Theory} (consts : List String)
    (L : List FN) (k0 : FN) (X : List PN) (p0 : PN) (vn : Variable → Var)
    {vals : List (TamarinAlgebra.Term T.Sig)} (h : rowChecks (rowAtom consts) vn vals = true) :
    RowOk (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0)) (constText consts) vn vals := by
  simp only [rowChecks, List.all_map, List.mem_eraseDups, Function.comp_def, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq, List.mem_flatMap, TamarinAlgebra.Term.mem_variables] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun t ht => ?_, fun t ht t' ht' v w hv hw he => ?_, fun t ht v hv => ?_⟩
  · refine Atoms.mono ?_ (atoms_of_atomsAll (h1 t ht))
    intro a ha
    have ha' : isRowName consts (T.nameOf a) = true := ha
    show atomMsg L k0 (consts.map (PubConst.const : String → PN) ++ X) p0 (T.nameOf a) =
      .pub (PubConst.const (consts[(T.nameOf a).1]?.getD ""))
    revert ha'
    generalize T.nameOf a = x
    intro ha
    rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | cases ha | skip
    have hi : i < consts.length := by simpa [isRowName] using ha
    simp [atomMsg, List.getElem?_append_left, hi]
  · rcases h2 v ⟨t, ht, hv⟩ w ⟨t', ht', hw⟩ with h | h
    · exact absurd he h
    · exact h
  · rcases h3 v ⟨t, ht, hv⟩ with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- The names of a query are live names that denote the constants of their texts. -/
theorem queryAtoms_live {e : Encoding} {T : TamarinAlgebra.Api.Theory} (hci : ConstInj PN)
    (consts : List String) (L : List FN) (k0 : FN) (X : List PN) (p0 : PN)
    {t : TamarinAlgebra.Term T.Sig} (h : atomsAll (queryAtom consts) t = true) :
    Atoms (fun a => liveAtom L (consts.map PubConst.const ++ X) a ∧
      (names e T (atomMsg L k0 (consts.map PubConst.const ++ X) p0)).atom a =
        .pub (PubConst.const (constText consts a))) t := by
  refine Atoms.mono ?_ (atoms_of_atomsAll h)
  intro a ha
  have ha' : isQueryName consts (T.nameOf a) = true := ha
  show liveName L (consts.map (PubConst.const : String → PN) ++ X) (T.nameOf a) ∧
    atomMsg L k0 (consts.map (PubConst.const : String → PN) ++ X) p0 (T.nameOf a) =
      .pub (PubConst.const (consts[(T.nameOf a).1]?.getD ""))
  revert ha'
  generalize T.nameOf a = x
  intro ha
  rcases x with ⟨i, _ | _ | _ | _ | _⟩ <;> first | cases ha | skip
  simp only [isQueryName, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
  obtain ⟨hi, hidx⟩ := ha
  have hiP : i < (consts.map (PubConst.const : String → PN) ++ X).length := by
    simp only [List.length_append, List.length_map]; omega
  have hPi : (consts.map (PubConst.const : String → PN) ++ X)[i] = PubConst.const consts[i] := by
    rw [List.getElem_append_left (by simpa using hi)]
    simp
  refine ⟨⟨hiP, ?_⟩, ?_⟩
  · rw [hPi]
    simp only [List.idxOf_append, List.mem_map_of_mem (List.getElem_mem hi), ↓reduceIte]
    rw [idxOf_map hci]
    simpa [List.getElem?_eq_getElem hi] using hidx
  · simp [atomMsg, List.getElem?_eq_getElem hiP, hPi, List.getElem?_eq_getElem hi]

/-- **Completeness of the computed variants**, for an encoded theory that passes the checks:
    for every valuation `θ` that respects sorts and has values in normal form modulo the
    axioms, some row under a valuation `σ` that respects sorts gives, term by term, a message
    over the signature in normal form modulo the axioms that is equal modulo the equations
    and the axioms to the value of the term under `θ`. -/
theorem termVariantsOf_complete {e : Encoding} {T : TamarinAlgebra.Api.Theory} {sig : Signature}
    {S : ACSyms} {AC : List Equation} {R : TamarinAlgebra.Problem T.Sig}
    {call : List TamarinAlgebra.Api.Term → TamarinAlgebra.Api.Reply (List TamarinAlgebra.Api.Variant)}
    (hcall : VariantCall T call) (hR : T.equations = some R)
    (hsym : symbolChecks e T sig S = true) (hax : ACAxioms S AC)
    {E : List Equation} {R₀ : TamarinAlgebra.Problem T.Sig} (hex : Exact (e.symbols T) E R₀)
    (hbound : TamarinAlgebra.ReferenceReduction.Bound R₀)
    (hcanon : TamarinAlgebra.MaudeOperations.CanonicalPresentation (ruleRoot R₀))
    (hsame : ∀ q avoid rows, TamarinAlgebra.MaudeOperations.VariantReply (ruleRoot R) q avoid rows →
      TamarinAlgebra.MaudeOperations.VariantReply (ruleRoot R₀) q avoid rows)
    (hnat : sig.nat = false) (hci : ConstInj PN) {ts : List TheoryTerm} {rows : List (List TheoryTerm)}
    (h : termVariantsOf e T ts call = some rows)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig) (hirr : ∀ x, IrreducibleMod AC E (θ x)) :
    ∃ vals ∈ rows, ∃ σ : GSubst FN PN, σ.RespectsSorts sig ∧
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧ IrreducibleMod AC E (tv.inst σ) ∧
        Semantics.EqE (E ++ AC) (tr.inst θ) (tv.inst σ)) vals ts := by
  -- the computation
  simp only [termVariantsOf] at h
  generalize Term.varsList ts = vars at h
  generalize termConstsList ts = consts at h
  split at h
  · cases h
  rename_i xs hxs
  split at h
  · cases h
  rename_i q hq
  split at h
  rotate_left
  · cases h
  rename_i hqc
  split at h
  rotate_left
  · cases h
  rename_i arows hv
  -- the library's statements
  obtain ⟨R', q', rows', hR', hq', hal, hreply⟩ := hcall _ _ hv
  rw [hR] at hR'; cases hR'
  rw [hq] at hq'; cases hq'
  have hreply := hsame _ _ _ hreply
  -- the checks on the query
  simp only [queryChecks, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    List.mem_flatMap, TamarinAlgebra.Term.mem_variables] at hqc
  obtain ⟨⟨hts, hqat⟩, hqv⟩ := hqc
  -- the names of the values
  obtain ⟨k0, hk0⟩ := hθ ⟨"", .fresh⟩
  let p0 : PN := PubConst.const ""
  let qv := q.flatMap TamarinAlgebra.Term.variables
  let L : List FN := qv.flatMap fun v => msgFresh (θ (queryName vars v))
  let X : List PN := qv.flatMap fun v => msgPub (θ (queryName vars v))
  let P : List PN := consts.map PubConst.const ++ X
  have ok := symOk_of_checks hsym
  have hlive := ok.live_msg (liveAtom_sort (T := T) L P)
  have hqa : ∀ t ∈ q, Atoms (fun a => liveAtom L P a ∧
      (names e T (atomMsg L k0 P p0)).atom a = .pub (PubConst.const (constText consts a))) t :=
    fun t ht => queryAtoms_live hci consts L k0 X p0 (hqat t ht)
  have hrep : ∀ v, Observed q v → ∃ a : TamarinAlgebra.Term T.Sig, Live (liveAtom L P) a ∧
      (∀ ρ, (names e T (atomMsg L k0 P p0)).term ρ a = θ (queryName vars v)) ∧ HasSort a v.sort := by
    rintro v ⟨t, ht, hv⟩
    have hvq : v ∈ qv := List.mem_flatMap.mpr ⟨t, ht, (TamarinAlgebra.Term.mem_variables _ _).mpr hv⟩
    obtain ⟨hs, hn⟩ := hqv v ⟨t, ht, hv⟩
    have hdom := hθ (queryName vars v)
    have hbuilt : (θ (queryName vars v)).Built sig := by
      apply hdom.built
      intro h; rw [h] at hs; exact absurd hs.symm hn
    obtain ⟨a, hl, hm, hf, hp⟩ := ok.rep_built hnat L k0 P p0 _ hbuilt
      (fun k hk => List.mem_flatMap.mpr ⟨v, hvq, hk⟩)
      (fun p hp => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, hvq, hp⟩))
    refine ⟨a, hl, hm, ?_⟩
    rw [← hs]
    cases hx : (queryName vars v).sort with
    | msg => exact hlive a hl
    | fresh =>
      rw [hx] at hdom
      obtain ⟨k, hk⟩ := hdom
      exact hf k hk
    | pub =>
      rw [hx] at hdom
      obtain ⟨p, hp'⟩ := hdom
      exact hp p hp'
    | nat => rw [hx] at hs; exact absurd hs.symm hn
  -- the rows
  let dec : TamarinAlgebra.Rewriting.Variant T.Sig → Variable → Var :=
    fun r => rowName vars (qv.map fun v => (v, r.subst.image v))
      (r.values.flatMap TamarinAlgebra.Term.variables)
  have hW : Aligned (fun (r : TamarinAlgebra.Rewriting.Variant T.Sig) (o : List TheoryTerm) =>
      rowChecks (rowAtom consts) (dec r) r.values = true ∧
      o = r.values.map (tterm (e.symbols T) (constText consts) (dec r))) rows' rows := by
    refine aligned_share ?_ hal (Aligned.of_mapM h)
    intro a r o hden hdec
    have hb : (q.flatMap TamarinAlgebra.Term.variables).mapM
          (fun v => (T.denote (a.subst.image v)).map (v, ·)) =
        some ((q.flatMap TamarinAlgebra.Term.variables).map fun v => (v, r.subst.image v)) :=
      mapM_of_forall (fun v => by rw [hden.1 v]; rfl) _
    simp only [decodeRow, hden.2, hb] at hdec
    split at hdec
    · rename_i hc
      exact ⟨hc, (Option.some.inj hdec).symm⟩
    · cases hdec
  have hrows : ∀ r ∈ rows', RowOk (names e T (atomMsg L k0 P p0)) (constText consts)
      (dec r) r.values := by
    intro r hr
    obtain ⟨o, -, hc, -⟩ := hW.mem_right r hr
    exact rowOk_of_checks consts L k0 X p0 _ hc
  obtain ⟨r, hr, σ, hσ, heq⟩ := variants_transfer ok.symbolsInjective
    (atomsInjective e T L k0 P p0) (ok.axiomsExact hax) (ok.typed L k0 P p0) hex
    hbound hlive hcanon hreply.complete (constText consts) (queryName vars) hqa θ hθ hirr hrep
    dec hrows
  obtain ⟨o, ho, -, rfl⟩ := hW.mem_right r hr
  refine ⟨_, ho, σ, hσ, ?_⟩
  rw [← hts]
  exact heq

/-- **Completeness of the variants from a reply of the library**, for a signature that passes
    `sigChecks` and has no natural numbers, and a reply that denotes a complete family of
    variants on a certified theory: for every valuation `θ` that respects sorts and has values
    in normal form modulo the axioms, some row under a valuation `σ` that respects sorts
    gives, term by term, a message over the signature in normal form modulo the axioms that
    is equal modulo the equations of the signature to the value of the term under `θ`. The
    rewrite rules are those of the signature, with those of its built-in theories. -/
theorem termVariantsSig_complete {sig : Signature} {budget : Nat} (hsig : sigChecks sig budget = true)
    (hnat : sig.nat = false) (hci : ConstInj PN) {ts : List TheoryTerm} {rows : List (List TheoryTerm)}
    {call : TamarinAlgebra.Api.Theory → List TamarinAlgebra.Api.Term →
      TamarinAlgebra.Api.Reply (List TamarinAlgebra.Api.Variant)}
    (hcall : ∀ T, TamarinAlgebra.Api.certify T budget = .accepted → VariantCall T (call T))
    (h : (match statedTheory sig with
      | none => none
      | some T => termVariantsOf (Encoding.ofSignature sig []) T ts (call T)) = some rows)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig)
    (hirr : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x)) :
    ∃ vals ∈ rows, ∃ σ : GSubst FN PN, σ.RespectsSorts sig ∧
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vals ts := by
  unfold sigChecks at hsig
  split at hsig
  · cases hsig
  rename_i T hT
  rw [hT] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsig
  obtain ⟨⟨hcert, hsym⟩, hrules⟩ := hsig
  obtain ⟨R, P, hR, hex, hb, hc, hv, -⟩ := rules_of_checks hcert hrules
  obtain ⟨vals, hvals, σ, hσ, hal⟩ :=
    termVariantsOf_complete (hcall T hcert) hR hsym (sigAxioms sig) hex hb hc hv hnat hci h θ hθ hirr
  exact ⟨vals, hvals, σ, hσ, hal.mono fun _ _ h => ⟨h.1, h.2.1, Signature.eqE_iff_completed.2 h.2.2⟩⟩

/-- **Completeness of the computed variants** (`Api.variants`): `termVariantsSig_complete`
    for the rows of `termVariants sig fuel ts`. -/
theorem termVariants_complete {sig : Signature} {budget fuel : Nat} (hsig : sigChecks sig budget = true)
    (hnat : sig.nat = false) (hci : ConstInj PN) {ts : List TheoryTerm} {rows : List (List TheoryTerm)}
    (h : termVariants sig fuel ts = some rows)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig)
    (hirr : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x)) :
    ∃ vals ∈ rows, ∃ σ : GSubst FN PN, σ.RespectsSorts sig ∧
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vals ts :=
  termVariantsSig_complete (call := fun T xs => TamarinAlgebra.Api.variants T xs fuel) hsig hnat hci
    (fun _ hcert _ _ hv => TamarinAlgebra.Api.variants_correct hcert hv) h θ hθ hirr

/-- **Completeness of the checked variants** (`Api.variantsCheck`): `termVariantsSig_complete`
    for the rows of `termVariantsChecked sig fuel ts family`, for every family. -/
theorem termVariantsChecked_complete {sig : Signature} {budget fuel : Nat}
    (hsig : sigChecks sig budget = true)
    (hnat : sig.nat = false) (hci : ConstInj PN) {ts : List TheoryTerm} {rows : List (List TheoryTerm)}
    {family : List TamarinAlgebra.Api.Subst}
    (h : termVariantsChecked sig fuel ts family = some rows)
    (θ : GSubst FN PN) (hθ : θ.RespectsSorts sig)
    (hirr : ∀ x, IrreducibleMod sig.acEquations sig.rewriteRules (θ x)) :
    ∃ vals ∈ rows, ∃ σ : GSubst FN PN, σ.RespectsSorts sig ∧
      Aligned (fun tv tr => (tv.inst σ).Built sig ∧
        IrreducibleMod sig.acEquations sig.rewriteRules (tv.inst σ) ∧
        Semantics.EqE sig.equations (tr.inst θ) (tv.inst σ)) vals ts :=
  termVariantsSig_complete (call := fun T xs => TamarinAlgebra.Api.variantsCheck T xs family fuel)
    hsig hnat hci (fun _ hcert _ _ hv => TamarinAlgebra.Api.variantsCheck_correct hcert hv) h θ hθ hirr

end Tamarin.Cert.Algebra
