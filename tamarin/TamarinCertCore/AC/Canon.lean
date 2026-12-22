/-
  Certifying Tamarin's proofs, theories with C and AC symbols: canonical representatives of
  messages modulo the axioms.

  The equations of a theory are rewrite rules and axioms (`Signature.rewriteRules`,
  `Signature.acEquations`): associativity and commutativity of some binary symbols, and
  commutativity alone of others. Dependency graphs hold syntactic messages, so that the
  checker's model side compares messages with `=`. For that, every class of messages modulo
  the axioms gets one representative, `cn`:

  * `ACSyms`: the AC symbols and the commutative symbols, as data; `sigSyms sig` are those
    of a signature (`acNames`, `cNames`), and `ACAxioms S AC` says that the list `AC` of
    equations is the axioms of `S` (`sigAxioms`: `sig.acEquations` is the axioms of
    `sigSyms sig`).
  * `cn S m` canonicalises the arguments first; an application of an AC symbol `f` to two
    arguments becomes the right-nested application `foldAC f` of a chosen ordering
    (`pickPerm`) of the arguments of the nested applications of `f` (`unfoldAC f`); the two
    arguments of a commutative symbol are put in a chosen order; every other application
    keeps its symbol and takes the canonical arguments. The ordering is chosen by
    `Classical.choice` (the semantics has arbitrary types of fresh values and public
    constants, without an order), so `cn` is not computable: it is used in statements about
    models only, never by the checker.

  **Theorems.** `eqE_cn`: a message equals its representative modulo the axioms.
  `cn_eq_of_eqE`: messages equal modulo the axioms have the same representative; so
  `cn_eq_iff`: `cn S a = cn S b ↔ EqE AC a b`, and `cn_idem`. `cn_app_free`: `cn` commutes
  with every symbol that is neither AC nor commutative, and `cn_eq_self`: without such
  symbols it is the identity, which is how the statements for theories without AC symbols
  are instances of the general ones. `eqE_app_free`, `eqE_fresh`, `eqE_pub`: modulo the
  axioms, an application of another symbol is equal only to applications of the same symbol
  to equal arguments, and a name only to itself.
-/
import TamarinShared.Common
import Tamarin.Proofs.DiffieHellman

namespace Tamarin.Cert

open Tamarin.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## The axioms as data -/

/-- The AC symbols and the commutative symbols of an equational theory. -/
structure ACSyms where
  ac : List FunctionSymbolName := []
  c : List FunctionSymbolName := []

/-- Commutativity of `f`, over the variables `i` and `j`. -/
def commEq (f : FunctionSymbolName) (i j : Nat) : Equation :=
  ⟨.app f [.var i, .var j], .app f [.var j, .var i]⟩

/-- Associativity of `f`, over the variables `i`, `j` and `k`. -/
def assocEq (f : FunctionSymbolName) (i j k : Nat) : Equation :=
  ⟨.app f [.var i, .app f [.var j, .var k]], .app f [.app f [.var i, .var j], .var k]⟩

/-- **The equations `AC` are the axioms of `S`**: each is the commutativity of an AC or
    commutative symbol or the associativity of an AC symbol, and each such axiom is in `AC`,
    over different variables. -/
structure ACAxioms (S : ACSyms) (AC : List Equation) : Prop where
  sound : ∀ e ∈ AC, (∃ f i j, (f ∈ S.ac ∨ f ∈ S.c) ∧ e = commEq f i j) ∨
    (∃ f i j k, f ∈ S.ac ∧ e = assocEq f i j k)
  comm : ∀ f, f ∈ S.ac ∨ f ∈ S.c → ∃ i j, i ≠ j ∧ commEq f i j ∈ AC
  assoc : ∀ f ∈ S.ac, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ assocEq f i j k ∈ AC

/-- The AC symbols of a signature: those of its built-ins and its declared AC symbols. -/
def acNames (sig : Signature) : List FunctionSymbolName :=
  (if sig.multiset then ["union"] else []) ++ (if sig.xor then ["xor"] else []) ++
  (if sig.dh then ["mult"] else []) ++ (if sig.nat then [BuiltinConstant.natPlus] else []) ++
  sig.ac.map (·.name)

/-- The symbols of a signature that are commutative only: the bilinear map `em`. -/
def cNames (sig : Signature) : List FunctionSymbolName :=
  if sig.dh && sig.bp then ["em"] else []

/-- The AC and commutative symbols of a signature. -/
def sigSyms (sig : Signature) : ACSyms := ⟨acNames sig, cNames sig⟩

theorem acEqs_eq (f : FunctionSymbolName) : acEqs f = [assocEq f 0 1 2, commEq f 0 1] := rfl

theorem emCommutativity_eq : emCommutativity = commEq "em" 3 4 := rfl

theorem mem_cond {α : Type} {c : Bool} {l : List α} {e : α} :
    e ∈ (if c = true then l else []) ↔ c = true ∧ e ∈ l := by
  cases c <;> simp

/-- **The axioms of a signature are the axioms of its AC and commutative symbols.** -/
theorem sigAxioms (sig : Signature) : ACAxioms (sigSyms sig) sig.acEquations := by
  have hin : ∀ f, f ∈ acNames sig → ∀ e ∈ acEqs f, e ∈ sig.acEquations := by
    intro f hf e he
    simp only [acNames, List.mem_append, mem_cond, List.mem_singleton, List.mem_map] at hf
    simp only [Signature.acEquations, List.mem_append, mem_cond, List.mem_flatMap, multisetEqs,
      natEqs]
    rcases hf with (((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨s, hs, rfl⟩
    · exact .inl (.inl (.inl (.inl (.inl ⟨h, he⟩))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨h, he⟩))))
    · exact .inl (.inl (.inl (.inr ⟨h, he⟩)))
    · exact .inl (.inr ⟨h, he⟩)
    · exact .inr ⟨s, hs, he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    have key : ∀ f, f ∈ acNames sig → e ∈ acEqs f →
        (∃ f i j, (f ∈ (sigSyms sig).ac ∨ f ∈ (sigSyms sig).c) ∧ e = commEq f i j) ∨
        (∃ f i j k, f ∈ (sigSyms sig).ac ∧ e = assocEq f i j k) := by
      intro f hf h
      rw [acEqs_eq] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact .inr ⟨f, 0, 1, 2, hf, rfl⟩
      · exact .inl ⟨f, 0, 1, .inl hf, rfl⟩
    simp only [Signature.acEquations, List.mem_append, mem_cond, List.mem_flatMap, multisetEqs,
      natEqs, List.mem_singleton] at he
    rcases he with ((((⟨h, he⟩ | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨h, he⟩) | ⟨s, hs, he⟩
    · exact key _ (by simp [acNames, h]) he
    · exact key _ (by simp [acNames, h]) he
    · exact key _ (by simp [acNames, h]) he
    · subst he
      exact .inl ⟨"em", 3, 4, .inr (by simp [sigSyms, cNames, h]), emCommutativity_eq⟩
    · exact key _ (by simp [acNames, h]) he
    · exact key _ (by simp only [acNames, List.mem_append, List.mem_map]; exact .inr ⟨s, hs, rfl⟩) he
  · rintro f (hf | hf)
    · exact ⟨0, 1, by decide, hin f hf _ (by rw [acEqs_eq]; simp)⟩
    · simp only [sigSyms, cNames, mem_cond, List.mem_singleton] at hf
      obtain ⟨h, rfl⟩ := hf
      refine ⟨3, 4, by decide, ?_⟩
      simp only [Signature.acEquations, List.mem_append, mem_cond, List.mem_singleton]
      exact .inl (.inl (.inr ⟨h, emCommutativity_eq.symm⟩))
  · intro f hf
    exact ⟨0, 1, 2, by decide, by decide, by decide, hin f hf _ (by rw [acEqs_eq]; simp)⟩

/-- A signature without AC built-ins and AC symbols has no AC and no commutative symbol. -/
theorem sigSyms_free {sig : Signature} (hms : sig.multiset = false) (hxor : sig.xor = false)
    (hdh : sig.dh = false) (hnat : sig.nat = false) (hac : sig.ac = []) :
    (sigSyms sig).ac = [] ∧ (sigSyms sig).c = [] := by
  simp [sigSyms, acNames, cNames, hms, hxor, hdh, hnat, hac]

variable {FN PN : Type}

/-- Induction on messages (without decidable equality of names). -/
theorem msg_ind {P : Msg FN PN → Prop} (hpub : ∀ s, P (.pub s)) (hfresh : ∀ n, P (.fresh n))
    (happ : ∀ f (args : List (Msg FN PN)), (∀ a ∈ args, P a) → P (.app f args)) : ∀ t, P t
  | .pub s => hpub s
  | .fresh n => hfresh n
  | .app f args => happ f args (fun a _ => msg_ind hpub hfresh happ a)

/-! ## Nested applications of one symbol -/

/-- The right-nested application of `f` to a list of messages; a single message is itself. -/
def foldAC (f : FunctionSymbolName) : List (Msg FN PN) → Msg FN PN
  | [] => .app f []
  | [x] => x
  | x :: y :: r => .app f [x, foldAC f (y :: r)]

mutual
/-- The arguments of the nested applications of `f` to two arguments at the top of a
    message, from left to right. -/
def unfoldAC (f : FunctionSymbolName) : Msg FN PN → List (Msg FN PN)
  | .app g args => if g = f ∧ args.length = 2 then unfoldList f args else [.app g args]
  | .fresh n => [.fresh n]
  | .pub p => [.pub p]
  | .var x => [.var x]
def unfoldList (f : FunctionSymbolName) : List (Msg FN PN) → List (Msg FN PN)
  | [] => []
  | a :: as => unfoldAC f a ++ unfoldList f as
end

/-- Not an application of `f` to two arguments. -/
def NotBin (f : FunctionSymbolName) (m : Msg FN PN) : Prop := ∀ a b, m ≠ .app f [a, b]

theorem unfoldAC_bin (f : FunctionSymbolName) (a b : Msg FN PN) :
    unfoldAC f (.app f [a, b]) = unfoldAC f a ++ unfoldAC f b := by
  simp [unfoldAC, unfoldList]

theorem unfoldAC_of_notBin {f : FunctionSymbolName} {m : Msg FN PN} (h : NotBin f m) :
    unfoldAC f m = [m] := by
  cases m with
  | fresh n => simp [unfoldAC]
  | pub p => simp [unfoldAC]
  | var x => exact x.elim
  | app g args =>
    simp only [unfoldAC]
    split
    · rename_i hc
      obtain ⟨rfl, hl⟩ := hc
      match args, hl with
      | [a, b], _ => exact absurd rfl (h a b)
    · rfl

theorem unfoldAC_notBin (f : FunctionSymbolName) :
    ∀ (m : Msg FN PN), ∀ x ∈ unfoldAC f m, NotBin f x := by
  intro m
  induction m using msg_ind with
  | hpub s => intro x hx; simp only [unfoldAC, List.mem_singleton] at hx; subst hx; intro a b h; cases h
  | hfresh n => intro x hx; simp only [unfoldAC, List.mem_singleton] at hx; subst hx; intro a b h; cases h
  | happ g args ih =>
    intro x hx
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ih a (by simp) x hx
        · exact ih b (by simp) x hx
    · simp only [unfoldAC, hc, ite_false, List.mem_singleton] at hx
      subst hx
      intro a b h
      simp only [Semantics.Term.app.injEq] at h
      exact hc ⟨h.1, by rw [h.2]; rfl⟩

theorem unfoldAC_ne_nil (f : FunctionSymbolName) : ∀ (m : Msg FN PN), unfoldAC f m ≠ [] := by
  intro m
  induction m using msg_ind with
  | hpub s => simp [unfoldAC]
  | hfresh n => simp [unfoldAC]
  | happ g args ih =>
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin]
        intro h
        exact ih a (by simp) (List.append_eq_nil_iff.1 h).1
    · simp [unfoldAC, hc]

/-- The right-nested application of at least two messages is an application to two. -/
theorem foldAC_two (f : FunctionSymbolName) (x y : Msg FN PN) (r : List (Msg FN PN)) :
    foldAC f (x :: y :: r) = .app f [x, foldAC f (y :: r)] := rfl

theorem unfoldAC_foldAC {f : FunctionSymbolName} : ∀ {l : List (Msg FN PN)}, l ≠ [] →
    (∀ x ∈ l, NotBin f x) → unfoldAC f (foldAC f l) = l
  | [], h, _ => absurd rfl h
  | [x], _, hl => by simpa [foldAC] using unfoldAC_of_notBin (hl x (by simp))
  | x :: y :: r, _, hl => by
    rw [foldAC_two, unfoldAC_bin, unfoldAC_of_notBin (hl x (by simp)),
      unfoldAC_foldAC (by simp) (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
    rfl

/-! ## A chosen ordering of a list -/

/-- One list for each class of lists up to permutation. -/
noncomputable def pickClass {α : Type} (q : Quotient (List.isSetoid α)) : List α :=
  Classical.choose (Quotient.exists_rep q)

/-- A chosen ordering of a list, the same for all its permutations. -/
noncomputable def pickPerm {α : Type} (l : List α) : List α :=
  pickClass (Quotient.mk (List.isSetoid α) l)

theorem pickPerm_perm {α : Type} (l : List α) : (pickPerm l).Perm l :=
  Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk (List.isSetoid α) l)))

theorem pickPerm_congr {α : Type} {l l' : List α} (h : l.Perm l') : pickPerm l = pickPerm l' :=
  congrArg pickClass (Quotient.sound h)

theorem perm_pair {α : Type} {l l' : List α} (hp : l.Perm l') :
    ∀ a b, l' = [a, b] → l = [a, b] ∨ l = [b, a] := by
  induction hp with
  | nil => intro a b h; cases h
  | cons x hp _ =>
    intro a b h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.perm_singleton.1 hp]
    exact .inl rfl
  | swap x y l =>
    intro a b h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inr rfl
  | trans _ _ ih1 ih2 =>
    intro a b h
    rcases ih2 a b h with e | e
    · exact ih1 a b e
    · rcases ih1 b a e with e' | e'
      · exact .inr e'
      · exact .inl e'

/-! ## Canonical representatives -/

/-- The canonical application of `f` to canonical arguments. -/
noncomputable def cnApp (S : ACSyms) (f : FunctionSymbolName) (args : List (Msg FN PN)) : Msg FN PN :=
  open Classical in
  match args with
  | [a, b] =>
    if f ∈ S.ac then foldAC f (pickPerm (unfoldAC f a ++ unfoldAC f b))
    else if f ∈ S.c then .app f (pickPerm [a, b])
    else .app f [a, b]
  | _ => .app f args

mutual
/-- **The canonical representative** of a message modulo the axioms of `S`. -/
noncomputable def cn (S : ACSyms) : Msg FN PN → Msg FN PN
  | .app f args => cnApp S f (cnList S args)
  | .fresh n => .fresh n
  | .pub p => .pub p
  | .var x => .var x
noncomputable def cnList (S : ACSyms) : List (Msg FN PN) → List (Msg FN PN)
  | [] => []
  | a :: as => cn S a :: cnList S as
end

theorem cnList_eq (S : ACSyms) : ∀ l : List (Msg FN PN), cnList S l = l.map (cn S)
  | [] => rfl
  | a :: as => by simp [cnList, cnList_eq S as]

theorem cn_app (S : ACSyms) (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    cn S (.app f args) = cnApp S f (args.map (cn S)) := by
  rw [cn, cnList_eq]

@[simp] theorem cn_fresh (S : ACSyms) (n : FN) : cn S (.fresh n : Msg FN PN) = .fresh n := by
  rw [cn]

@[simp] theorem cn_pub (S : ACSyms) (p : PN) : cn S (.pub p : Msg FN PN) = .pub p := by
  rw [cn]

theorem cnApp_free {S : ACSyms} {f : FunctionSymbolName} (hac : f ∉ S.ac) (hc : f ∉ S.c)
    (args : List (Msg FN PN)) : cnApp S f args = .app f args := by
  unfold cnApp
  split
  · simp [hac, hc]
  · rfl

theorem cnApp_ac {S : ACSyms} {f : FunctionSymbolName} (hac : f ∈ S.ac) (a b : Msg FN PN) :
    cnApp S f [a, b] = foldAC f (pickPerm (unfoldAC f a ++ unfoldAC f b)) := by
  simp [cnApp, hac]

theorem cnApp_c {S : ACSyms} {f : FunctionSymbolName} (hac : f ∉ S.ac) (hc : f ∈ S.c)
    (a b : Msg FN PN) : cnApp S f [a, b] = .app f (pickPerm [a, b]) := by
  simp [cnApp, hac, hc]

/-- **`cn` commutes with every symbol that is neither AC nor commutative.** -/
theorem cn_app_free {S : ACSyms} {f : FunctionSymbolName} (hac : f ∉ S.ac) (hc : f ∉ S.c)
    (args : List (Msg FN PN)) : cn S (.app f args) = .app f (args.map (cn S)) := by
  rw [cn_app, cnApp_free hac hc]

/-- **Without AC and commutative symbols the canonical representative is the message.** -/
theorem cn_eq_self {S : ACSyms} (hac : S.ac = []) (hc : S.c = []) :
    ∀ m : Msg FN PN, cn S m = m := by
  intro m
  induction m using msg_ind with
  | hpub s => simp
  | hfresh n => simp
  | happ f args ih =>
    rw [cn_app_free (by simp [hac]) (by simp [hc])]
    congr 1
    conv => rhs; rw [← List.map_id args]
    exact List.map_congr_left (fun a ha => ih a ha)

/-! ## A message equals its representative modulo the axioms -/

section Laws

variable {S : ACSyms} {AC : List Equation}

theorem eqE_bin (f : FunctionSymbolName) {a a' b b' : Msg FN PN} (ha : Semantics.EqE AC a a')
    (hb : Semantics.EqE AC b b') : Semantics.EqE AC (.app f [a, b]) (.app f [a', b']) :=
  .trans (.cong f [] [b] ha) (.cong f [a'] [] hb)

theorem eqE_app_congr (f : FunctionSymbolName) (g : Msg FN PN → Msg FN PN) :
    ∀ (pre args : List (Msg FN PN)), (∀ a ∈ args, Semantics.EqE AC a (g a)) →
      Semantics.EqE AC (.app f (pre ++ args)) (.app f (pre ++ args.map g))
  | pre, [], _ => .refl _
  | pre, a :: rest, h => by
    have h1 : Semantics.EqE AC (.app f (pre ++ a :: rest)) (.app f (pre ++ g a :: rest)) :=
      .cong f pre rest (h a (by simp))
    have h2 := eqE_app_congr f g (pre ++ [g a]) rest (fun x hx => h x (by simp [hx]))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h2
    simpa using h1.trans h2

theorem inst_commEq (f : FunctionSymbolName) (i j : Nat) (θ : Nat → Msg FN PN) :
    (commEq f i j).lhs.inst θ = .app f [θ i, θ j] ∧ (commEq f i j).rhs.inst θ = .app f [θ j, θ i] := by
  simp [commEq, EquationTerm.inst_app, EquationTerm.inst_var]

theorem inst_assocEq (f : FunctionSymbolName) (i j k : Nat) (θ : Nat → Msg FN PN) :
    (assocEq f i j k).lhs.inst θ = .app f [θ i, .app f [θ j, θ k]] ∧
    (assocEq f i j k).rhs.inst θ = .app f [.app f [θ i, θ j], θ k] := by
  simp [assocEq, EquationTerm.inst_app, EquationTerm.inst_var]

theorem ACAxioms.eqE_comm (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac ∨ f ∈ S.c)
    (a b : Msg FN PN) : Semantics.EqE AC (.app f [a, b]) (.app f [b, a]) := by
  obtain ⟨i, j, hij, he⟩ := h.comm f hf
  have := Semantics.EqE.inst he (fun n => if n = i then a else b)
  rw [(inst_commEq f i j _).1, (inst_commEq f i j _).2] at this
  simpa [hij, Ne.symm hij] using this

theorem ACAxioms.eqE_assoc (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac)
    (a b c : Msg FN PN) :
    Semantics.EqE AC (.app f [a, .app f [b, c]]) (.app f [.app f [a, b], c]) := by
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := h.assoc f hf
  have := Semantics.EqE.inst he (fun n => if n = i then a else if n = j then b else c)
  rw [(inst_assocEq f i j k _).1, (inst_assocEq f i j k _).2] at this
  simpa [hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk] using this

theorem foldAC_append (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac) :
    ∀ {l1 l2 : List (Msg FN PN)}, l1 ≠ [] → l2 ≠ [] →
      Semantics.EqE AC (foldAC f (l1 ++ l2)) (.app f [foldAC f l1, foldAC f l2])
  | [], _, h1, _ => absurd rfl h1
  | _, [], _, h2 => absurd rfl h2
  | [x], y :: r, _, _ => .refl _
  | x :: x' :: r, y :: r2, _, _ => by
    have ih := foldAC_append h hf (l1 := x' :: r) (l2 := y :: r2) (by simp) (by simp)
    have e : foldAC f (x :: x' :: r ++ y :: r2) = .app f [x, foldAC f (x' :: r ++ y :: r2)] := rfl
    rw [e, foldAC_two]
    exact .trans (eqE_bin f (.refl x) ih) (h.eqE_assoc hf _ _ _)

theorem foldAC_unfoldAC (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac) :
    ∀ m : Msg FN PN, Semantics.EqE AC (foldAC f (unfoldAC f m)) m := by
  intro m
  induction m using msg_ind with
  | hpub s => simp only [unfoldAC, foldAC]; exact .refl _
  | hfresh n => simp only [unfoldAC, foldAC]; exact .refl _
  | happ g args ih =>
    by_cases hc : g = f ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := hc
      match args, hl, ih with
      | [a, b], _, ih =>
        rw [unfoldAC_bin]
        exact .trans (foldAC_append h hf (unfoldAC_ne_nil _ a) (unfoldAC_ne_nil _ b))
          (eqE_bin _ (ih a (by simp)) (ih b (by simp)))
    · simp only [unfoldAC, hc, ite_false, foldAC]; exact .refl _

theorem foldAC_perm (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac)
    {l l' : List (Msg FN PN)} (hp : l.Perm l') : Semantics.EqE AC (foldAC f l) (foldAC f l') := by
  induction hp with
  | nil => exact .refl _
  | @cons x l1 l2 hp ih =>
    cases l1 with
    | nil => rw [List.perm_nil.1 hp.symm]; exact .refl _
    | cons y r =>
      cases l2 with
      | nil => exact absurd (List.perm_nil.1 hp) (by simp)
      | cons y' r' => exact eqE_bin f (.refl x) ih
  | swap x y l =>
    cases l with
    | nil => exact h.eqE_comm (.inl hf) _ _
    | cons z r =>
      rw [foldAC_two, foldAC_two, foldAC_two, foldAC_two]
      exact .trans (h.eqE_assoc hf _ _ _)
        (.trans (eqE_bin f (h.eqE_comm (.inl hf) _ _) (.refl _)) (.symm (h.eqE_assoc hf _ _ _)))
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem eqE_cnApp (h : ACAxioms S AC) (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    Semantics.EqE AC (.app f args) (cnApp S f args) := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · rename_i hf
      refine .symm (.trans (foldAC_perm h hf (pickPerm_perm _)) ?_)
      exact .trans (foldAC_append h hf (unfoldAC_ne_nil _ a) (unfoldAC_ne_nil _ b))
        (eqE_bin _ (foldAC_unfoldAC h hf a) (foldAC_unfoldAC h hf b))
    · split
      · rename_i hf hc
        have hp := pickPerm_perm [a, b]
        rcases perm_pair hp a b rfl with e | e
        all_goals rw [e]
        · exact .refl _
        · exact h.eqE_comm (.inr hc) _ _
      · exact .refl _
  · exact .refl _

/-- **A message equals its canonical representative modulo the axioms.** -/
theorem eqE_cn (h : ACAxioms S AC) : ∀ m : Msg FN PN, Semantics.EqE AC m (cn S m) := by
  intro m
  induction m using msg_ind with
  | hpub s => rw [cn_pub]; exact .refl _
  | hfresh n => rw [cn_fresh]; exact .refl _
  | happ f args ih =>
    rw [cn_app]
    exact .trans (by simpa using eqE_app_congr (AC := AC) f (cn S) [] args ih) (eqE_cnApp h f _)

/-! ## Messages equal modulo the axioms have the same representative -/

theorem cnApp_comm {f : FunctionSymbolName} (hf : f ∈ S.ac ∨ f ∈ S.c) (a b : Msg FN PN) :
    cnApp S f [a, b] = cnApp S f [b, a] := by
  by_cases hac : f ∈ S.ac
  · rw [cnApp_ac hac, cnApp_ac hac]
    exact congrArg _ (pickPerm_congr List.perm_append_comm)
  · have hc := hf.resolve_left hac
    rw [cnApp_c hac hc, cnApp_c hac hc]
    exact congrArg _ (pickPerm_congr (List.Perm.swap _ _ _))

theorem unfoldAC_cnApp_ac {f : FunctionSymbolName} (hf : f ∈ S.ac) (a b : Msg FN PN) :
    unfoldAC f (cnApp S f [a, b]) = pickPerm (unfoldAC f a ++ unfoldAC f b) := by
  rw [cnApp_ac hf]
  apply unfoldAC_foldAC
  · intro h
    have hp := pickPerm_perm (unfoldAC f a ++ unfoldAC f b)
    rw [h] at hp
    exact unfoldAC_ne_nil f a (List.append_eq_nil_iff.1 (List.perm_nil.1 hp.symm)).1
  · intro x hx
    rcases List.mem_append.1 ((pickPerm_perm _).mem_iff.1 hx) with h | h
    · exact unfoldAC_notBin f a x h
    · exact unfoldAC_notBin f b x h

theorem cnApp_assoc {f : FunctionSymbolName} (hf : f ∈ S.ac) (a b c : Msg FN PN) :
    cnApp S f [a, cnApp S f [b, c]] = cnApp S f [cnApp S f [a, b], c] := by
  rw [cnApp_ac hf a (cnApp S f [b, c]), cnApp_ac hf (cnApp S f [a, b]) c,
    unfoldAC_cnApp_ac hf, unfoldAC_cnApp_ac hf]
  refine congrArg _ (pickPerm_congr ?_)
  refine ((pickPerm_perm _).append_left _).trans ?_
  rw [← List.append_assoc]
  exact (pickPerm_perm _).symm.append_right _

/-- **Messages equal modulo the axioms have the same canonical representative.** -/
theorem cn_eq_of_eqE (h : ACAxioms S AC) {a b : Msg FN PN} (hab : Semantics.EqE AC a b) :
    cn S a = cn S b := by
  induction hab with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong f pre post _ ih =>
    rw [cn_app, cn_app]
    simp only [List.map_append, List.map_cons, ih]
  | @inst e he θ =>
    rcases h.sound e he with ⟨f, i, j, hf, rfl⟩ | ⟨f, i, j, k, hf, rfl⟩
    · rw [(inst_commEq f i j θ).1, (inst_commEq f i j θ).2, cn_app, cn_app]
      exact cnApp_comm hf _ _
    · rw [(inst_assocEq f i j k θ).1, (inst_assocEq f i j k θ).2]
      simp only [cn_app, List.map_cons, List.map_nil]
      exact cnApp_assoc hf _ _ _

/-- **Two messages are equal modulo the axioms iff they have the same canonical
    representative.** -/
theorem cn_eq_iff (h : ACAxioms S AC) {a b : Msg FN PN} :
    cn S a = cn S b ↔ Semantics.EqE AC a b :=
  ⟨fun e => .trans (eqE_cn h a) (e ▸ .symm (eqE_cn h b)), cn_eq_of_eqE h⟩

/-- The canonical representative is its own. -/
theorem cn_idem (h : ACAxioms S AC) (m : Msg FN PN) : cn S (cn S m) = cn S m :=
  cn_eq_of_eqE h (.symm (eqE_cn h m))

/-- **A canonical message that is no application of an AC symbol `f` is not equal to one modulo
    the axioms**: the flattening of the canonical application has at least two elements. -/
theorem not_eqE_bin_of_notBin (h : ACAxioms S AC) {f : FunctionSymbolName} (hf : f ∈ S.ac)
    {m : Msg FN PN} (hc : cn S m = m) (hn : NotBin f m) (x y : Msg FN PN) :
    ¬ Semantics.EqE AC m (.app f [x, y]) := by
  intro he
  have h1 := cn_eq_of_eqE h he
  rw [hc, cn_app] at h1
  have h2 := congrArg (fun t => (unfoldAC f t).length) h1
  simp only [List.map_cons, List.map_nil, unfoldAC_of_notBin hn, unfoldAC_cnApp_ac hf,
    (pickPerm_perm _).length_eq, List.length_append, List.length_singleton] at h2
  have := List.length_pos_iff.2 (unfoldAC_ne_nil f (cn S x))
  have := List.length_pos_iff.2 (unfoldAC_ne_nil f (cn S y))
  omega

/-! ## Roots -/

/-- The canonical application of `f` is an application of `f` to as many arguments. -/
theorem cnApp_root (S : ACSyms) (f : FunctionSymbolName) (args : List (Msg FN PN)) :
    ∃ args', cnApp S f args = .app f args' ∧ args'.length = args.length := by
  classical
  unfold cnApp
  split
  · rename_i a b
    split
    · have hp := (pickPerm_perm (unfoldAC f a ++ unfoldAC f b)).length_eq
      have ha : 0 < (unfoldAC f a).length := List.length_pos_iff.2 (unfoldAC_ne_nil f a)
      have hb : 0 < (unfoldAC f b).length := List.length_pos_iff.2 (unfoldAC_ne_nil f b)
      generalize pickPerm (unfoldAC f a ++ unfoldAC f b) = q at hp
      have hlen : 2 ≤ q.length := by rw [hp, List.length_append]; omega
      match q, hlen with
      | x :: y :: r, _ => exact ⟨[x, foldAC f (y :: r)], rfl, rfl⟩
    · split
      · exact ⟨_, rfl, (pickPerm_perm [a, b]).length_eq⟩
      · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- **Modulo the axioms, an application of a symbol that is neither AC nor commutative is
    equal only to applications of the symbol to equal arguments.** -/
theorem eqE_app_free (h : ACAxioms S AC) {f : FunctionSymbolName} (hac : f ∉ S.ac) (hc : f ∉ S.c)
    {args : List (Msg FN PN)} {m : Msg FN PN} (hm : Semantics.EqE AC (.app f args) m) :
    ∃ args', m = .app f args' ∧ args'.map (cn S) = args.map (cn S) := by
  have e := cn_eq_of_eqE h hm
  rw [cn_app_free hac hc] at e
  cases m with
  | fresh n => rw [cn_fresh] at e; cases e
  | pub p => rw [cn_pub] at e; cases e
  | var x => exact x.elim
  | app g bs =>
    rw [cn_app] at e
    obtain ⟨args', h1, -⟩ := cnApp_root S g (bs.map (cn S))
    rw [h1] at e
    simp only [Semantics.Term.app.injEq] at e
    obtain ⟨hfg, hargs⟩ := e
    subst hfg
    rw [cnApp_free hac hc] at h1
    simp only [Semantics.Term.app.injEq, true_and] at h1
    exact ⟨bs, rfl, by rw [h1, hargs]⟩

/-- Modulo the axioms a fresh name is equal only to itself. -/
theorem eqE_fresh (h : ACAxioms S AC) {n : FN} {m : Msg FN PN}
    (hm : Semantics.EqE AC (.fresh n) m) : m = .fresh n := by
  have e := cn_eq_of_eqE h hm
  rw [cn_fresh] at e
  cases m with
  | fresh n' => rw [cn_fresh] at e; exact e.symm
  | pub p => rw [cn_pub] at e; cases e
  | var x => exact x.elim
  | app g bs =>
    rw [cn_app] at e
    obtain ⟨args', h1, -⟩ := cnApp_root S g (bs.map (cn S))
    rw [h1] at e; cases e

/-- Modulo the axioms a public constant is equal only to itself. -/
theorem eqE_pub (h : ACAxioms S AC) {p : PN} {m : Msg FN PN}
    (hm : Semantics.EqE AC (.pub p) m) : m = .pub p := by
  have e := cn_eq_of_eqE h hm
  rw [cn_pub] at e
  cases m with
  | fresh n => rw [cn_fresh] at e; cases e
  | pub p' => rw [cn_pub] at e; exact e.symm
  | var x => exact x.elim
  | app g bs =>
    rw [cn_app] at e
    obtain ⟨args', h1, -⟩ := cnApp_root S g (bs.map (cn S))
    rw [h1] at e; cases e

/-- **Modulo the axioms an application is equal only to applications of the same symbol to
    as many arguments.** -/
theorem eqE_app_shape (h : ACAxioms S AC) {f : FunctionSymbolName} {args : List (Msg FN PN)}
    {m : Msg FN PN} (hm : Semantics.EqE AC m (.app f args)) :
    ∃ bs, m = .app f bs ∧ bs.length = args.length := by
  cases m with
  | fresh n => cases eqE_fresh h hm
  | pub p => cases eqE_pub h hm
  | var x => exact x.elim
  | app g bs =>
    have e := cn_eq_of_eqE h hm
    rw [cn_app, cn_app] at e
    obtain ⟨as, h1, h1l⟩ := cnApp_root S g (bs.map (cn S))
    obtain ⟨as', h2, h2l⟩ := cnApp_root S f (args.map (cn S))
    rw [h1, h2] at e
    simp only [Semantics.Term.app.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨bs, rfl, by simpa using h1l.symm.trans h2l⟩

end Laws

/-! ## Equality modulo more equations -/

/-- Equality modulo a list of equations is equality modulo a larger one. -/
theorem eqE_mono {E1 E2 : List Equation} (h : ∀ e ∈ E1, e ∈ E2) {a b : Msg FN PN}
    (hab : Semantics.EqE E1 a b) : Semantics.EqE E2 a b := by
  induction hab with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | cong f pre post _ ih => exact .cong f pre post ih
  | inst he θ => exact .inst (h _ he) θ

/-- The axioms are among the equations of the signature. -/
theorem acEquations_sub (sig : Signature) : ∀ e ∈ sig.acEquations, e ∈ sig.equations :=
  fun _ he => Signature.acEquations_sub he

/-- A message and its canonical representative are equal modulo the equations. -/
theorem eqE_cn_sig (sig : Signature) (m : Msg FN PN) :
    Semantics.EqE sig.equations m (cn (sigSyms sig) m) :=
  eqE_mono (acEquations_sub sig) (eqE_cn (sigAxioms sig) m)

/-- A message and its canonical representative have the same class modulo the equations. -/
theorem cls_cn_sig (sig : Signature) (m : Msg FN PN) :
    (cn (sigSyms sig) m).cls sig.equations = m.cls sig.equations :=
  Quotient.sound (.symm (eqE_cn_sig sig m))

end Tamarin.Cert
