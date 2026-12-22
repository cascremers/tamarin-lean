/-
  **The 45 `d_exp` rows of Tamarin's table cover every normal power of a power** (`CoverFact`,
  `coverFact`).

  For `KD(c ^ d)` and `KU(e)` with canonical normal forms, `e` not `one`, write
  `d = P1·P2 / (Q1·Q2)` and `e = Q1·R1 / (P2·R2)`, where `P2` and `Q1` are what cancels
  (`NormalProdFacts.shape`, multiset differences `mdiff`). The normal form of `(c ^ d) ^ e` is
  `c ^ (P1·R1 / (Q2·R2))`, or `c` if that product is `one` (`nfc_exp_exp`). Which of the six
  components are present is one of 57 shapes (`validS`); for each, `witnesses` names a row and
  a substitution of the row's variables by terms over the components' variables, and
  `witnesses_ok` checks, by the kernel (`decide +kernel`, a few seconds), that the row's
  premises and conclusion are then the shape's (`tgt`) modulo the axioms of the product
  (`Term.eqv`). The check carries over to the messages (`Term.eqv_sound`, `cn_mkT`: a
  component's variable takes the product of its factors). The witnesses were found by a search
  with the library's AC matching (as `Builder.libMatches`); only the check is trusted.
-/
import TamarinCertCore.DH.NormalProd
import TamarinCertCore.DH.Spec
import TamarinCertCore.AC.Equal
import TamarinCertCore.Unify

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.DH

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

/-! ## The witness table -/

/-- A message variable of a component. -/
def mv (n : String) : TheoryTerm := .var ⟨n, .msg⟩

/-- The table's variable `x.n` (`x` for `n = 0`). -/
def vv (n : Nat) : Var := ⟨if n = 0 then "x" else s!"x.{n}", .msg⟩

/-- The right-nested product of terms (`one` for none). -/
def prodL : List TheoryTerm → TheoryTerm
  | [] => .app BuiltinConstant.dhOne []
  | [a] => a
  | a :: r => .app "mult" [a, prodL r]

/-- `P * inv(Q)` over terms, as `mkProd` before canonicalisation. -/
def mkT (ps qs : List TheoryTerm) : TheoryTerm :=
  match ps, qs with
  | [], [] => .app BuiltinConstant.dhOne []
  | ps, [] => prodL ps
  | [], qs => .app "inv" [prodL qs]
  | ps, qs => .app "mult" [prodL ps, .app "inv" [prodL qs]]

/-- A component's variable if it is present. -/
def compT (b : Bool) (n : String) : List TheoryTerm := if b then [mv n] else []

/-- The shapes with an exponent `d = P1·P2 / (Q1·Q2)` and a new exponent
    `e = Q1·R1 / (P2·R2)` other than `one`. -/
def validS (s : List Bool) : Bool :=
  let b := fun i => s.getD i false
  (b 0 || b 1 || b 2 || b 3) && (b 2 || b 4 || b 1 || b 5)

/-- The premises' and the conclusion's arguments for a shape: `C ^ d`, `e`, and
    `C ^ (P1·R1 / (Q2·R2))`, or `C` if that product is `one`. -/
def tgt (s : List Bool) : TheoryTerm × TheoryTerm × TheoryTerm :=
  let b := fun i => s.getD i false
  (.app "exp" [mv "C", mkT (compT (b 0) "P1" ++ compT (b 1) "P2") (compT (b 2) "Q1" ++ compT (b 3) "Q2")],
   mkT (compT (b 2) "Q1" ++ compT (b 4) "R1") (compT (b 1) "P2" ++ compT (b 5) "R2"),
   if b 0 || b 4 || b 3 || b 5 then
     .app "exp" [mv "C", mkT (compT (b 0) "P1" ++ compT (b 4) "R1") (compT (b 3) "Q2" ++ compT (b 5) "R2")]
   else mv "C")

/-- The arguments of a `d_exp` row `[ !KD(p), !KU(q) ] --> [ !KD(k) ]`. -/
def rowOf (r : NRule) : Option (TheoryTerm × TheoryTerm × TheoryTerm) :=
  match r with
  | ⟨.destr "_exp", ⟨_, [⟨"KD", true, [p]⟩, ⟨"KU", true, [q]⟩], [], [⟨"KD", true, [k]⟩]⟩⟩ => some (p, q, k)
  | _ => none

mutual
/-- Terms of message variables, products and inverses. -/
def okT : TheoryTerm → Bool
  | .var x => decide (x.sort = .msg)
  | .pub _ => false
  | .app f args => ((f == "mult" && args.length == 2) || (f == "inv" && args.length == 1)) && okTs args
def okTs : List TheoryTerm → Bool
  | [] => true
  | a :: r => okT a && okTs r
end

mutual
/-- Applying a substitution (structurally, so that the kernel computes it). -/
def substT (σ : Subst) : TheoryTerm → TheoryTerm
  | .var x => σ.app x
  | .pub s => .pub s
  | .app f args => .app f (substTs σ args)
def substTs (σ : Subst) : List TheoryTerm → List TheoryTerm
  | [] => []
  | a :: r => substT σ a :: substTs σ r
end

/-- The symbols of the comparison: the product. -/
def S0 : ACSyms := ⟨["mult"], []⟩

/-- A witness: the shape, the row of `dhTable`, the substitution. -/
abbrev Witness := List Bool × Nat × Subst

/-- The check of a witness: the row is a `d_exp` row whose instance is the shape's, modulo
    the axioms of the product, by a substitution of products and inverses. -/
def checkW (w : Witness) : Bool :=
  match (dhTable[w.2.1]?).bind rowOf with
  | some (p, q, k) =>
    validS w.1 && Term.eqv S0 (substT w.2.2 p) (tgt w.1).1 &&
      Term.eqv S0 (substT w.2.2 q) (tgt w.1).2.1 && Term.eqv S0 (substT w.2.2 k) (tgt w.1).2.2 &&
      w.2.2.all (fun b => decide (b.1.sort = .msg) && okT b.2)
  | none => false

/-- **The witnesses**, one per shape (written by a search with the library's AC matching). -/
def witnesses : List Witness := [
  ([false, true, false, false, false, false], 6, [(vv 3, mv "C"), (vv 2, mv "P2")]),
  ([true, true, false, false, false, false], 13, [(vv 3, mv "C"), (vv 2, mv "P2"), (vv 4, mv "P1")]),
  ([false, false, true, false, false, false], 7, [(vv 3, mv "C"), (vv 2, mv "Q1")]),
  ([true, false, true, false, false, false], 14, [(vv 3, mv "C"), (vv 4, mv "P1"), (vv 2, mv "Q1")]),
  ([false, true, true, false, false, false], 24, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 2, mv "Q1")]),
  ([true, true, true, false, false, false], 29, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "P1"), (vv 2, mv "Q1")]),
  ([false, true, false, true, false, false], 13, [(vv 3, mv "C"), (vv 2, mv "P2"), (vv 4, .app "inv" [mv "Q2"])]),
  ([true, true, false, true, false, false], 13, [(vv 3, mv "C"), (vv 2, mv "P2"), (vv 4, .app "mult" [mv "P1", .app "inv" [mv "Q2"]])]),
  ([false, false, true, true, false, false], 12, [(vv 3, mv "C"), (vv 2, mv "Q1"), (vv 4, mv "Q2")]),
  ([true, false, true, true, false, false], 22, [(vv 3, mv "C"), (vv 4, mv "P1"), (vv 2, mv "Q1"), (vv 5, mv "Q2")]),
  ([false, true, true, true, false, false], 33, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 2, mv "Q1"), (vv 5, mv "Q2")]),
  ([true, true, true, true, false, false], 41, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 6, mv "Q2")]),
  ([true, false, false, false, true, false], 5, [(vv 2, mv "C"), (vv 3, mv "P1"), (vv 1, mv "R1")]),
  ([false, true, false, false, true, false], 10, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "R1")]),
  ([true, true, false, false, true, false], 19, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "P1"), (vv 2, mv "R1")]),
  ([false, false, true, false, true, false], 11, [(vv 4, mv "C"), (vv 2, mv "Q1"), (vv 3, mv "R1")]),
  ([true, false, true, false, true, false], 21, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 3, mv "R1")]),
  ([false, true, true, false, true, false], 30, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 2, mv "Q1"), (vv 3, mv "R1")]),
  ([true, true, true, false, true, false], 35, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 6, mv "P1"), (vv 2, mv "Q1"), (vv 3, mv "R1")]),
  ([false, false, false, true, true, false], 5, [(vv 2, mv "C"), (vv 3, .app "inv" [mv "Q2"]), (vv 1, mv "R1")]),
  ([true, false, false, true, true, false], 5, [(vv 2, mv "C"), (vv 3, .app "mult" [mv "P1", .app "inv" [mv "Q2"]]), (vv 1, mv "R1")]),
  ([false, true, false, true, true, false], 19, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, .app "inv" [mv "Q2"]), (vv 2, mv "R1")]),
  ([true, true, false, true, true, false], 19, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, .app "mult" [mv "P1", .app "inv" [mv "Q2"]]), (vv 2, mv "R1")]),
  ([false, false, true, true, true, false], 18, [(vv 4, mv "C"), (vv 2, mv "Q1"), (vv 5, mv "Q2"), (vv 3, mv "R1")]),
  ([true, false, true, true, true, false], 28, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 6, mv "Q2"), (vv 3, mv "R1")]),
  ([false, true, true, true, true, false], 38, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 2, mv "Q1"), (vv 6, mv "Q2"), (vv 3, mv "R1")]),
  ([true, true, true, true, true, false], 45, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 6, mv "P1"), (vv 2, mv "Q1"), (vv 7, mv "Q2"), (vv 3, mv "R1")]),
  ([true, false, false, false, false, true], 5, [(vv 2, mv "C"), (vv 3, mv "P1"), (vv 1, .app "inv" [mv "R2"])]),
  ([false, true, false, false, false, true], 9, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "R2")]),
  ([true, true, false, false, false, true], 20, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "P1"), (vv 2, mv "R2")]),
  ([false, false, true, false, false, true], 11, [(vv 4, mv "C"), (vv 2, mv "Q1"), (vv 3, .app "inv" [mv "R2"])]),
  ([true, false, true, false, false, true], 21, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 3, .app "inv" [mv "R2"])]),
  ([false, true, true, false, false, true], 34, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "Q1"), (vv 5, mv "R2")]),
  ([true, true, true, false, false, true], 39, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 6, mv "P1"), (vv 2, mv "Q1"), (vv 3, mv "R2")]),
  ([false, false, false, true, false, true], 8, [(vv 3, mv "C"), (vv 4, mv "Q2"), (vv 2, mv "R2")]),
  ([true, false, false, true, false, true], 16, [(vv 3, mv "C"), (vv 4, mv "P1"), (vv 5, mv "Q2"), (vv 2, mv "R2")]),
  ([false, true, false, true, false, true], 26, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "Q2"), (vv 2, mv "R2")]),
  ([true, true, false, true, false, true], 32, [(vv 4, mv "C"), (vv 3, mv "P2"), (vv 5, mv "P1"), (vv 6, mv "Q2"), (vv 2, mv "R2")]),
  ([false, false, true, true, false, true], 25, [(vv 4, mv "C"), (vv 2, mv "Q1"), (vv 5, mv "Q2"), (vv 3, mv "R2")]),
  ([true, false, true, true, false, true], 37, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 6, mv "Q2"), (vv 3, mv "R2")]),
  ([false, true, true, true, false, true], 44, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 2, mv "Q1"), (vv 6, mv "Q2"), (vv 3, mv "R2")]),
  ([true, true, true, true, false, true], 48, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 6, mv "P1"), (vv 2, mv "Q1"), (vv 7, mv "Q2"), (vv 3, mv "R2")]),
  ([true, false, false, false, true, true], 5, [(vv 2, mv "C"), (vv 3, mv "P1"), (vv 1, .app "mult" [mv "R1", .app "inv" [mv "R2"]])]),
  ([false, true, false, false, true, true], 17, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "R1"), (vv 5, mv "R2")]),
  ([true, true, false, false, true, true], 27, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "P1"), (vv 5, mv "R1"), (vv 6, mv "R2")]),
  ([false, false, true, false, true, true], 11, [(vv 4, mv "C"), (vv 2, mv "Q1"), (vv 3, .app "mult" [mv "R1", .app "inv" [mv "R2"]])]),
  ([true, false, true, false, true, true], 21, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 2, mv "Q1"), (vv 3, .app "mult" [mv "R1", .app "inv" [mv "R2"]])]),
  ([false, true, true, false, true, true], 40, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "Q1"), (vv 5, mv "R1"), (vv 6, mv "R2")]),
  ([true, true, true, false, true, true], 46, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "P1"), (vv 5, mv "Q1"), (vv 6, mv "R1"), (vv 7, mv "R2")]),
  ([false, false, false, true, true, true], 15, [(vv 2, mv "C"), (vv 3, mv "Q2"), (vv 4, mv "R1"), (vv 5, mv "R2")]),
  ([true, false, false, true, true, true], 23, [(vv 4, mv "C"), (vv 5, mv "P1"), (vv 6, mv "Q2"), (vv 2, mv "R1"), (vv 3, mv "R2")]),
  ([false, true, false, true, true, true], 36, [(vv 2, mv "C"), (vv 3, mv "P2"), (vv 4, mv "Q2"), (vv 5, mv "R1"), (vv 6, mv "R2")]),
  ([true, true, false, true, true, true], 43, [(vv 5, mv "C"), (vv 4, mv "P2"), (vv 6, mv "P1"), (vv 7, mv "Q2"), (vv 2, mv "R1"), (vv 3, mv "R2")]),
  ([false, false, true, true, true, true], 31, [(vv 5, mv "C"), (vv 2, mv "Q1"), (vv 6, mv "Q2"), (vv 3, mv "R1"), (vv 4, mv "R2")]),
  ([true, false, true, true, true, true], 42, [(vv 5, mv "C"), (vv 6, mv "P1"), (vv 2, mv "Q1"), (vv 7, mv "Q2"), (vv 3, mv "R1"), (vv 4, mv "R2")]),
  ([false, true, true, true, true, true], 47, [(vv 6, mv "C"), (vv 5, mv "P2"), (vv 2, mv "Q1"), (vv 7, mv "Q2"), (vv 3, mv "R1"), (vv 4, mv "R2")]),
  ([true, true, true, true, true, true], 49, [(vv 6, mv "C"), (vv 5, mv "P2"), (vv 7, mv "P1"), (vv 2, mv "Q1"), (vv 8, mv "Q2"), (vv 3, mv "R1"), (vv 4, mv "R2")])
]

set_option maxRecDepth 100000 in
theorem witnesses_ok : witnesses.all checkW = true := by decide +kernel

theorem witnesses_cover : ∀ b0 b1 b2 b3 b4 b5 : Bool, validS [b0, b1, b2, b3, b4, b5] = true →
    (witnesses.find? (fun w => w.1 == [b0, b1, b2, b3, b4, b5])).isSome = true := by decide

/-! ## Instances of the table's terms -/

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] {sig : Signature}

theorem substTs_eq (σ : Subst) : ∀ args : List TheoryTerm, substTs σ args = args.map (substT σ)
  | [] => rfl
  | a :: r => by simp only [substTs, List.map_cons, substTs_eq σ r]

/-- The instance of a substituted term is the instance under the composed valuation. -/
theorem substT_inst (σ : Subst) (ρ : Semantics.GSubst FN PN) (t : TheoryTerm) :
    (substT σ t).inst ρ = t.inst (fun x => (σ.app x).inst ρ) := by
  induction t using Term.ind' with
  | hvar x => simp [substT, Term.inst_var]
  | hconst s => simp [substT, Term.inst_pub]
  | happ f args ih =>
    simp only [substT, substTs_eq, Term.inst_app, List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => by simpa using ih a ha)

theorem okTs_iff : ∀ args : List TheoryTerm, okTs args = true ↔ ∀ a ∈ args, okT a = true
  | [] => by simp [okTs]
  | a :: r => by simp [okTs, okTs_iff r]

/-- A term of products and inverses of message variables has built instances. -/
theorem okT_built (hm2 : sig.hasSym "mult" 2 = true)
    (hi1 : sig.hasSym "inv" 1 = true) {ρ : Semantics.GSubst FN PN}
    (hρ : ∀ x : Var, x.sort = .msg → Msg.Built sig (ρ x)) :
    ∀ t : TheoryTerm, okT t = true → Msg.Built sig (t.inst ρ) := by
  intro t
  induction t using Term.ind' with
  | hvar x => intro h; simp only [okT, decide_eq_true_eq] at h; exact hρ x h
  | hconst s => intro h; simp [okT] at h
  | happ f args ih =>
    intro h
    simp only [okT, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, okTs_iff] at h
    rw [Term.inst_app]
    refine .app _ _ ?_ (fun a ha => ?_)
    · rw [List.length_map]
      rcases h.1 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · rw [h2]; exact hm2
      · rw [h2]; exact hi1
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ih b hb (h.2 b hb)

/-- The product's axioms. -/
theorem acAxioms_S0 : ACAxioms S0 (acEqs "mult") where
  sound e he := by
    rw [acEqs_eq] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact .inr ⟨"mult", 0, 1, 2, by simp [S0], rfl⟩
    · exact .inl ⟨"mult", 0, 1, .inl (by simp [S0]), rfl⟩
  comm f hf := by
    have : f = "mult" := by simpa [S0] using hf
    subst this
    exact ⟨0, 1, by decide, by simp [acEqs_eq]⟩
  assoc f hf := by
    have : f = "mult" := by simpa [S0] using hf
    subst this
    exact ⟨0, 1, 2, by decide, by decide, by decide, by simp [acEqs_eq]⟩

theorem eqv_S0 (hD : GraphDH sig) {s t : TheoryTerm} (h : Term.eqv S0 s t = true)
    (ρ : Semantics.GSubst FN PN) : Semantics.EqE sig.acEquations (s.inst ρ) (t.inst ρ) :=
  eqE_mono (fun e he => by simp [Signature.acEquations, hD.dh, he]) (Term.eqv_sound acAxioms_S0 ρ h)

theorem rowOf_spec {r : NRule} {p q k : TheoryTerm} (h : rowOf r = some (p, q, k)) :
    r.ref = .destr "_exp" ∧ r.rule.premises = [kdFact p, kuFact q] ∧ r.rule.actions = [] ∧
      r.rule.conclusions = [kdFact k] := by
  unfold rowOf at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-! ## Products of messages -/

/-- `P * inv(Q)` over messages, before canonicalisation. -/
def mkM (P Q : List (Msg FN PN)) : Msg FN PN :=
  match P, Q with
  | [], [] => .app BuiltinConstant.dhOne []
  | P, [] => prodM P
  | [], Q => .app "inv" [prodM Q]
  | P, Q => .app "mult" [prodM P, .app "inv" [prodM Q]]

theorem mkM_left {F : List (Msg FN PN)} (h : F ≠ []) : mkM F [] = prodM F := by
  match F, h with
  | _ :: _, _ => rfl

theorem mkM_right {G : List (Msg FN PN)} (h : G ≠ []) : mkM [] G = .app "inv" [prodM G] := by
  match G, h with
  | _ :: _, _ => rfl

theorem mkM_both {F G : List (Msg FN PN)} (h1 : F ≠ []) (h2 : G ≠ []) :
    mkM F G = .app "mult" [prodM F, .app "inv" [prodM G]] := by
  match F, G, h1, h2 with
  | _ :: _, _ :: _, _, _ => rfl

theorem mkProd_eq_cn (S : ACSyms) (P Q : List (Msg FN PN)) : mkProd S P Q = cn S (mkM P Q) := by
  match P, Q with
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, _ :: _ => rfl

theorem prodL_inst (ρ : Semantics.GSubst FN PN) :
    ∀ ts : List TheoryTerm, (prodL ts).inst ρ = prodM (ts.map (·.inst ρ))
  | [] => by simp [prodL, prodM, Term.inst_app]
  | [a] => rfl
  | a :: b :: r => by
    rw [show prodL (a :: b :: r) = .app "mult" [a, prodL (b :: r)] from rfl, Term.inst_app,
      List.map_cons, List.map_cons, List.map_nil, prodL_inst ρ (b :: r)]
    rfl

theorem mkT_inst (ρ : Semantics.GSubst FN PN) (ps qs : List TheoryTerm) :
    (mkT ps qs).inst ρ = mkM (ps.map (·.inst ρ)) (qs.map (·.inst ρ)) := by
  match ps, qs with
  | [], [] => simp [mkT, mkM, Term.inst_app]
  | a :: ps, [] =>
    show (prodL (a :: ps)).inst ρ = prodM _
    rw [prodL_inst]
  | [], b :: qs =>
    show (Term.app "inv" [prodL (b :: qs)]).inst ρ = .app "inv" [prodM _]
    rw [Term.inst_app, List.map_cons, List.map_nil, prodL_inst]
  | a :: ps, b :: qs =>
    show (Term.app "mult" [prodL (a :: ps), .app "inv" [prodL (b :: qs)]]).inst ρ =
      .app "mult" [prodM _, .app "inv" [prodM _]]
    simp only [Term.inst_app, List.map_cons, List.map_nil, prodL_inst]

theorem flatten_eq_nil {Ls : List (List (Msg FN PN))} (hne : ∀ L ∈ Ls, L ≠ []) :
    Ls.flatten = [] ↔ Ls = [] := by
  constructor
  · intro h
    cases Ls with
    | nil => rfl
    | cons L r =>
      simp only [List.flatten_cons] at h
      exact absurd (List.append_eq_nil_iff.1 h).1 (hne L (by simp))
  · rintro rfl; rfl

section Algebra

variable {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) (hm : "mult" ∈ S.ac)
include hax hm

theorem prodM_perm {P P' : List (Msg FN PN)} (hp : P.Perm P') (hne : P ≠ []) :
    Semantics.EqE AC (prodM P) (prodM P') := by
  have hne' : P' ≠ [] := fun h => hne (List.Perm.eq_nil (h ▸ hp))
  rw [prodM_eq_foldAC hne, prodM_eq_foldAC hne']
  exact foldAC_perm hax hm hp

theorem mkM_congr {P P' Q Q' : List (Msg FN PN)} (hp : P.Perm P') (hq : Q.Perm Q') :
    Semantics.EqE AC (mkM P Q) (mkM P' Q') := by
  match P, P', Q, Q', hp, hq with
  | [], [], [], [], _, _ => exact .refl _
  | [], _ :: _, _, _, hp, _ => exact absurd hp.length_eq (by simp)
  | _ :: _, [], _, _, hp, _ => exact absurd hp.length_eq (by simp)
  | _, _, [], _ :: _, _, hq => exact absurd hq.length_eq (by simp)
  | _, _, _ :: _, [], _, hq => exact absurd hq.length_eq (by simp)
  | a :: P, a' :: P', [], [], hp, _ => exact prodM_perm hax hm hp (by simp)
  | [], [], b :: Q, b' :: Q', _, hq => exact .cong "inv" [] [] (prodM_perm hax hm hq (by simp))
  | a :: P, a' :: P', b :: Q, b' :: Q', hp, hq =>
    exact eqE_bin "mult" (prodM_perm hax hm hp (by simp))
      (.cong "inv" [] [] (prodM_perm hax hm hq (by simp)))

theorem prodM_flatten : ∀ (Ls : List (List (Msg FN PN))), Ls ≠ [] → (∀ L ∈ Ls, L ≠ []) →
    Semantics.EqE AC (prodM (Ls.map prodM)) (prodM Ls.flatten)
  | [], h, _ => absurd rfl h
  | [L], _, _ => by simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]; exact .refl _
  | L :: L' :: r, _, hne => by
    have hL := hne L (by simp)
    have hr : (L' :: r).flatten ≠ [] := by
      simp only [List.flatten_cons]; intro h
      exact hne L' (by simp) (List.append_eq_nil_iff.1 h).1
    have ih := prodM_flatten (L' :: r) (by simp) (fun M hM => hne M (List.mem_cons_of_mem _ hM))
    show Semantics.EqE AC (.app "mult" [prodM L, prodM ((L' :: r).map prodM)]) (prodM (L ++ (L' :: r).flatten))
    refine (eqE_bin "mult" (.refl _) ih).trans ?_
    rw [prodM_eq_foldAC hL, prodM_eq_foldAC hr,
      prodM_eq_foldAC (fun h => hL (List.append_eq_nil_iff.1 h).1)]
    exact (foldAC_append hax hm hL hr).symm

theorem mkM_flatten {Pl Ql : List (List (Msg FN PN))} (hP : ∀ L ∈ Pl, L ≠ []) (hQ : ∀ L ∈ Ql, L ≠ []) :
    Semantics.EqE AC (mkM (Pl.map prodM) (Ql.map prodM)) (mkM Pl.flatten Ql.flatten) := by
  have fP := flatten_eq_nil hP
  have fQ := flatten_eq_nil hQ
  match Pl, Ql, fP, fQ with
  | [], [], _, _ => exact .refl _
  | L :: Pl, [], fP, _ =>
    have h1 : (L :: Pl).flatten ≠ [] := fun h => by simpa using fP.1 h
    simp only [List.flatten_nil, List.map_nil]
    rw [mkM_left h1, mkM_left (F := List.map prodM (L :: Pl)) (by simp)]
    exact prodM_flatten hax hm (L :: Pl) (by simp) hP
  | [], L :: Ql, _, fQ =>
    have h1 : (L :: Ql).flatten ≠ [] := fun h => by simpa using fQ.1 h
    simp only [List.flatten_nil, List.map_nil]
    rw [mkM_right h1, mkM_right (G := List.map prodM (L :: Ql)) (by simp)]
    exact .cong "inv" [] [] (prodM_flatten hax hm (L :: Ql) (by simp) hQ)
  | L :: Pl, L' :: Ql, fP, fQ =>
    have h1 : (L :: Pl).flatten ≠ [] := fun h => by simpa using fP.1 h
    have h2 : (L' :: Ql).flatten ≠ [] := fun h => by simpa using fQ.1 h
    rw [mkM_both h1 h2, mkM_both (F := List.map prodM (L :: Pl)) (G := List.map prodM (L' :: Ql)) (by simp) (by simp)]
    exact eqE_bin "mult" (prodM_flatten hax hm (L :: Pl) (by simp) hP)
      (.cong "inv" [] [] (prodM_flatten hax hm (L' :: Ql) (by simp) hQ))

end Algebra

theorem mkProd_perm {S : ACSyms} {AC : List Equation} (hax : ACAxioms S AC) (hm : "mult" ∈ S.ac)
    {P P' Q Q' : List (Msg FN PN)} (hp : P.Perm P') (hq : Q.Perm Q') :
    mkProd S P Q = mkProd S P' Q' := by
  rw [mkProd_eq_cn, mkProd_eq_cn]
  exact cn_eq_of_eqE hax (mkM_congr hax hm hp hq)

/-- A component: present (with a nonempty list of factors) or absent (no factors). -/
def cl (b : Bool) (L : List (Msg FN PN)) : List (List (Msg FN PN)) := if b then [L] else []

/-- The instance of `P * inv(Q)` over components' variables, canonical, is the product of their
    factors. -/
theorem cn_mkT (S : ACSyms) {AC : List Equation} (hax : ACAxioms S AC) (hm : "mult" ∈ S.ac)
    (ρ : Semantics.GSubst FN PN) (cs ds : List (Bool × String × List (Msg FN PN)))
    (hρ : ∀ x ∈ cs ++ ds, ρ ⟨x.2.1, .msg⟩ = prodM x.2.2 ∧ (x.1 = true ↔ x.2.2 ≠ [])) :
    cn S ((mkT (cs.flatMap (fun x => compT x.1 x.2.1)) (ds.flatMap (fun x => compT x.1 x.2.1))).inst ρ) =
      mkProd S (cs.flatMap (·.2.2)) (ds.flatMap (·.2.2)) := by
  have key : ∀ xs : List (Bool × String × List (Msg FN PN)),
      (∀ x ∈ xs, ρ ⟨x.2.1, .msg⟩ = prodM x.2.2 ∧ (x.1 = true ↔ x.2.2 ≠ [])) →
      (xs.flatMap (fun x => compT x.1 x.2.1)).map (·.inst ρ) =
        (xs.flatMap (fun x => cl x.1 x.2.2)).map prodM ∧
      (∀ L ∈ xs.flatMap (fun x => cl x.1 x.2.2), L ≠ []) ∧
      (xs.flatMap (fun x => cl x.1 x.2.2)).flatten = xs.flatMap (·.2.2) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨h1, h2, h3⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      obtain ⟨hr, hb⟩ := hxs x (by simp)
      simp only [List.flatMap_cons, List.map_append, List.flatten_append, List.mem_append]
      refine ⟨by rw [h1]; cases hx : x.1 <;> simp [compT, cl, mv, Term.inst_var, hr], ?_, ?_⟩
      · rintro L (hL | hL)
        · cases hx : x.1 <;> simp [cl, hx] at hL; subst hL; exact hb.1 hx
        · exact h2 L hL
      · rw [h3]
        cases hx : x.1
        · have : x.2.2 = [] := by
            cases hL : x.2.2 with
            | nil => rfl
            | cons _ _ => have := hb.2 (by simp [hL]); rw [hx] at this; cases this
          simp [cl, this]
        · simp [cl]
  obtain ⟨c1, c2, c3⟩ := key cs (fun x hx => hρ x (List.mem_append_left _ hx))
  obtain ⟨d1, d2, d3⟩ := key ds (fun x hx => hρ x (List.mem_append_right _ hx))
  rw [mkT_inst, c1, d1, mkProd_eq_cn, ← c3, ← d3]
  exact cn_eq_of_eqE hax (mkM_flatten hax hm c2 d2)

/-! ## Decomposing the exponents -/

theorem count_disj {P Q : List (Msg FN PN)} (h : ∀ t ∈ P, t ∉ Q) (a : Msg FN PN) :
    P.count a = 0 ∨ Q.count a = 0 := by
  rcases Nat.eq_zero_or_pos (P.count a) with h0 | h0
  · exact .inl h0
  · right
    rcases Nat.eq_zero_or_pos (Q.count a) with h1 | h1
    · exact h1
    · exact absurd (List.count_pos_iff.1 h1) (h a (List.count_pos_iff.1 h0))

theorem nil_or_ne {α : Type} (l : List α) : l = [] ∨ l ≠ [] := by
  cases l with
  | nil => exact .inl rfl
  | cons _ _ => exact .inr (by simp)

theorem ne_nil_of_perm {P A B : List (Msg FN PN)} (hp : P.Perm (A ++ B)) (h : P ≠ []) :
    A ≠ [] ∨ B ≠ [] := by
  rcases nil_or_ne A with rfl | hA
  · rcases nil_or_ne B with rfl | hB
    · exact absurd (List.Perm.eq_nil hp) h
    · exact .inr hB
  · exact .inl hA

theorem eq_nil_of_perm {P A B : List (Msg FN PN)} (hp : P.Perm (A ++ B)) (hA : A = []) (hB : B = []) :
    P = [] := by
  subst hA hB; exact List.Perm.eq_nil hp

/-- The valuation of the components' variables: the base `C`, the products of the factors of
    `P1 … R2`, and `θ0` elsewhere. -/
noncomputable def rhoOf (θ0 : Semantics.GSubst FN PN) (c : Msg FN PN)
    (L0 L1 L2 L3 L4 L5 : List (Msg FN PN)) : Semantics.GSubst FN PN := fun x =>
  if x = ⟨"C", .msg⟩ then c else if x = ⟨"P1", .msg⟩ then prodM L0
  else if x = ⟨"P2", .msg⟩ then prodM L1 else if x = ⟨"Q1", .msg⟩ then prodM L2
  else if x = ⟨"Q2", .msg⟩ then prodM L3 else if x = ⟨"R1", .msg⟩ then prodM L4
  else if x = ⟨"R2", .msg⟩ then prodM L5 else θ0 x

section Main

variable (hD : GraphDH sig)
include hD

theorem GraphDH.hasSym_mult : sig.hasSym "mult" 2 = true := by
  have := hD.ctorConds.1; simp only [Bool.and_eq_true] at this; exact hasSym_of_canApply this.1.2

theorem GraphDH.hasSym_inv : sig.hasSym "inv" 1 = true := by
  have := hD.ctorConds.2; simp only [Bool.and_eq_true] at this; exact hasSym_of_canApply this.1.2

theorem mkProd_one : mkProd (sigSyms sig) ([] : List (Msg FN PN)) [] = .app BuiltinConstant.dhOne [] := by
  rw [mkProd_nil_nil, cn_app_free hD.one_free.1 hD.one_free.2]; rfl

theorem built_prodM_basic {L : List (Msg FN PN)} (h : ∀ z ∈ L, Basic sig z) : Msg.Built sig (prodM L) := by
  rcases nil_or_ne L with rfl | hne
  · exact .app _ _ hD.one (by simp)
  · exact built_prodM hD hD.hasSym_mult L hne (fun z hz => (h z hz).1.1)

theorem rhoOf_respects {θ0 : Semantics.GSubst FN PN} (h0 : θ0.RespectsSorts sig) {c : Msg FN PN}
    (hc : Msg.Built sig c) {L0 L1 L2 L3 L4 L5 : List (Msg FN PN)}
    (hL : ∀ L ∈ [L0, L1, L2, L3, L4, L5], ∀ z ∈ L, Basic sig z) :
    (rhoOf θ0 c L0 L1 L2 L3 L4 L5).RespectsSorts sig := by
  intro x
  have hb : ∀ L ∈ [L0, L1, L2, L3, L4, L5], InDomain sig MSort.msg (prodM L) :=
    fun L hL' => built_prodM_basic hD (hL L hL')
  simp only [rhoOf]
  split
  · rename_i h; subst h; exact hc
  split
  · rename_i h; subst h; exact hb _ (by simp)
  split
  · rename_i h; subst h; exact hb _ (by simp)
  split
  · rename_i h; subst h; exact hb _ (by simp)
  split
  · rename_i h; subst h; exact hb _ (by simp)
  split
  · rename_i h; subst h; exact hb _ (by simp)
  split
  · rename_i h; subst h; exact hb _ (by simp)
  exact h0 x

omit hD in
theorem rhoOf_vals (θ0 : Semantics.GSubst FN PN) (c : Msg FN PN) (L0 L1 L2 L3 L4 L5 : List (Msg FN PN)) :
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"C", .msg⟩ = c ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"P1", .msg⟩ = prodM L0 ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"P2", .msg⟩ = prodM L1 ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"Q1", .msg⟩ = prodM L2 ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"Q2", .msg⟩ = prodM L3 ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"R1", .msg⟩ = prodM L4 ∧
    rhoOf θ0 c L0 L1 L2 L3 L4 L5 ⟨"R2", .msg⟩ = prodM L5 := by
  simp [rhoOf]

/-- A product other than `one`. -/
theorem mkProd_ne_one {P Q : List (Msg FN PN)} (hf : FactorPair sig P Q) (hne : P ≠ [] ∨ Q ≠ []) :
    mkProd (sigSyms sig) P Q ≠ .app BuiltinConstant.dhOne [] := by
  have hroot : ∀ args : List (Msg FN PN),
      cn (sigSyms sig) (.app "mult" args) ≠ .app BuiltinConstant.dhOne [] := by
    intro args h
    rw [cn_app] at h
    obtain ⟨as, h1, -⟩ := cnApp_root (sigSyms sig) "mult" (args.map (cn (sigSyms sig)))
    rw [h1] at h
    simp only [Semantics.Term.app.injEq] at h
    exact absurd h.1 (by decide)
  match P, Q, hne with
  | [a], [], _ =>
    rw [mkProd_cons_nil]
    have hb := hf.1 a (by simp)
    show cn _ a ≠ _
    rw [hb.1.2.2]; exact (hb.2 []).2.2
  | a :: b :: P, [], _ => rw [mkProd_cons_nil]; exact hroot _
  | [], b :: Q, _ =>
    rw [mkProd_nil_cons, cn_app_free hD.inv_free.1 hD.inv_free.2]
    intro h; simp only [Semantics.Term.app.injEq] at h; exact absurd h.1 (by decide)
  | a :: P, b :: Q, _ => rw [mkProd_cons_cons]; exact hroot _
  | [], [], hne => simp at hne

variable {hE : EqFacts FN PN sig} (hN : NormalProdFacts sig hE)
include hN

/-- A canonical normal exponent other than `one` is some `P * inv(Q)`. -/
theorem decomp {t : Msg FN PN} (ht : NFm sig t) (h1 : t ≠ .app BuiltinConstant.dhOne []) :
    ∃ P Q, FactorPair sig P Q ∧ (P ≠ [] ∨ Q ≠ []) ∧ t = mkProd (sigSyms sig) P Q := by
  rcases Classical.em (ProdRoot t) with hr | hr
  · obtain ⟨P, Q, hf, rfl⟩ := hN.shape t ht hr
    refine ⟨P, Q, hf, ?_, rfl⟩
    match P, Q with
    | [], [] => exact absurd (mkProd_one hD) h1
    | _ :: _, _ => exact .inl (by simp)
    | [], _ :: _ => exact .inr (by simp)
  · have hb : Basic sig t := ⟨ht, fun args => ⟨fun h => hr ⟨args, .inl h⟩,
      fun h => hr ⟨args, .inr (.inl h)⟩, fun h => hr ⟨args, .inr (.inr h)⟩⟩⟩
    refine ⟨[t], [], ⟨fun x hx => ?_, fun _ _ h => by simp at h⟩, .inl (by simp), ?_⟩
    · simp only [List.append_nil, List.mem_singleton] at hx; subst hx; exact hb
    · rw [mkProd_cons_nil]; exact ht.2.2.symm

/-- **The normal form of a power of a power** `(c ^ d) ^ e`: `c ^ (d * e)`, or `c` if the
    product is `one`. -/
theorem nfc_exp_exp {c : Msg FN PN} (hc : NFm sig c) (hce : ∀ args, c ≠ .app "exp" args)
    (hcn : c ≠ .app BuiltinConstant.dhNeutral []) (hx : sig.hasSym "exp" 2 = true)
    {Pd Qd Pe Qe : List (Msg FN PN)} (hfd : FactorPair sig Pd Qd) (hfe : FactorPair sig Pe Qe) :
    nfc hE (.app "exp" [.app "exp" [c, mkProd (sigSyms sig) Pd Qd], mkProd (sigSyms sig) Pe Qe]) =
      if mdiff (Pd ++ Pe) (Qd ++ Qe) = [] ∧ mdiff (Qd ++ Qe) (Pd ++ Pe) = [] then c
      else .app "exp" [c, mkProd (sigSyms sig) (mdiff (Pd ++ Pe) (Qd ++ Qe)) (mdiff (Qd ++ Qe) (Pd ++ Pe))] := by
  have hax := sigAxioms sig
  have ⟨hx1, hx2⟩ := hD.exp_free
  have hr0 : Semantics.EqE sig.equations
      (.app "exp" [.app "exp" [c, mkProd (sigSyms sig) Pd Qd], mkProd (sigSyms sig) Pe Qe])
      (.app "exp" [c, .app "mult" [mkProd (sigSyms sig) Pd Qd, mkProd (sigSyms sig) Pe Qe]]) :=
    Signature.eqE_iff_completed.2 (by
      simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
        eqD_rule hD 0 (by decide) (fun n => if n = 0 then c else if n = 1 then mkProd (sigSyms sig) Pd Qd
          else mkProd (sigSyms sig) Pe Qe))
  have hm := hN.mult Pd Qd Pe Qe hfd hfe
  have hr1 := (nfc_eqE hE (.app "mult" [mkProd (sigSyms sig) Pd Qd, mkProd (sigSyms sig) Pe Qe])).trans
    (by rw [hm]; exact .refl _)
  rw [nfc_congr hE (hr0.trans (.cong "exp" [c] [] hr1))]
  have hfp : FactorPair sig (mdiff (Pd ++ Pe) (Qd ++ Qe)) (mdiff (Qd ++ Qe) (Pd ++ Pe)) := by
    refine ⟨fun t ht => ?_, fun t ht ht' => disjoint_mdiff ht ht'⟩
    rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 (mem_mdiff ht) with h | h
      · exact hfd.1 t (List.mem_append_left _ h)
      · exact hfe.1 t (List.mem_append_left _ h)
    · rcases List.mem_append.1 (mem_mdiff ht) with h | h
      · exact hfd.1 t (List.mem_append_right _ h)
      · exact hfe.1 t (List.mem_append_right _ h)
  split
  · rename_i h
    rw [h.1, h.2, mkProd_one hD]
    rw [nfc_congr hE (Signature.eqE_iff_completed.2 (by
      simpa [dhRewriteRules_eq, EquationTerm.inst_app, EquationTerm.inst_var] using
        eqD_rule hD 1 (by decide) (fun _ => c))), nfc_of_nfm hE hc]
  · rename_i h
    have hne : mdiff (Pd ++ Pe) (Qd ++ Qe) ≠ [] ∨ mdiff (Qd ++ Qe) (Pd ++ Pe) ≠ [] := by
      rcases nil_or_ne (mdiff (Pd ++ Pe) (Qd ++ Qe)) with h1 | h1
      · exact .inr fun h2 => h ⟨h1, h2⟩
      · exact .inl h1
    have hp := nfm_mkProd hD hE _ _ hfp
    apply nfc_of_nfm hE
    have hb : Msg.Built sig (.app "exp" [c, mkProd (sigSyms sig) (mdiff (Pd ++ Pe) (Qd ++ Qe))
        (mdiff (Qd ++ Qe) (Pd ++ Pe))]) := by
      refine .app _ _ hx (fun a ha => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hc.1
      · exact hp.1
    refine ⟨hb, (hN.exp c _ hc hp).2 ⟨hce, hcn, mkProd_ne_one hD hfp hne⟩, ?_⟩
    rw [cn_app_free hx1 hx2]
    simp [hc.2.2, hp.2.2]

end Main

/-- **The table covers every normal power of a power**, given the normal forms of products,
    inverses and powers. -/
theorem coverFact_of (hD : GraphDH sig) (hE : EqFacts FN PN sig) (hN : NormalProdFacts sig hE) :
    CoverFact sig hE := fun {θ0} h0 c d e hcd he he1 => by
  have hax := sigAxioms sig
  have hmu := hD.mult_ac
  have ⟨hx1, hx2⟩ := hD.exp_free
  have hcn : cn (sigSyms sig) c = c ∧ cn (sigSyms sig) d = d := by
    have := hcd.2.2
    rw [cn_app_free hx1 hx2] at this
    simpa using this
  have hc : NFm sig c := NFm.sub hcd (.arg (by simp) (.refl _)) hcn.1
  have hd : NFm sig d := NFm.sub hcd (.arg (by simp) (.refl _)) hcn.2
  have hx : sig.hasSym "exp" 2 = true := built_head hcd.1
  obtain ⟨hce, hcne, hdo⟩ := (hN.exp c d hc hd).1 hcd.2.1
  obtain ⟨Pd, Qd, hfd, hned, rfl⟩ := decomp hD hN hd hdo
  obtain ⟨Pe, Qe, hfe, hnee, rfl⟩ := decomp hD hN he he1
  rw [nfc_exp_exp hD hN hc hce hcne hx hfd hfe]
  -- the components
  have dd := count_disj hfd.2
  have de := count_disj hfe.2
  have pPd : Pd.Perm (mdiff Pd Qe ++ mdiff Pd (mdiff Pd Qe)) := List.perm_iff_count.2 fun a => by
    simp only [List.count_append, count_mdiff]; omega
  have pQd : Qd.Perm (mdiff Qd (mdiff Qd Pe) ++ mdiff Qd Pe) := List.perm_iff_count.2 fun a => by
    simp only [List.count_append, count_mdiff]; omega
  have pPe : Pe.Perm (mdiff Qd (mdiff Qd Pe) ++ mdiff Pe Qd) := List.perm_iff_count.2 fun a => by
    simp only [List.count_append, count_mdiff]; omega
  have pQe : Qe.Perm (mdiff Pd (mdiff Pd Qe) ++ mdiff Qe Pd) := List.perm_iff_count.2 fun a => by
    simp only [List.count_append, count_mdiff]; omega
  have pM : (mdiff (Pd ++ Pe) (Qd ++ Qe)).Perm (mdiff Pd Qe ++ mdiff Pe Qd) :=
    List.perm_iff_count.2 fun a => by
      have := dd a; have := de a
      simp only [List.count_append, count_mdiff]; omega
  have pN : (mdiff (Qd ++ Qe) (Pd ++ Pe)).Perm (mdiff Qd Pe ++ mdiff Qe Pd) :=
    List.perm_iff_count.2 fun a => by
      have := dd a; have := de a
      simp only [List.count_append, count_mdiff]; omega
  have hbd : ∀ z ∈ Pd ++ Qd, Basic sig z := hfd.1
  have hbe : ∀ z ∈ Pe ++ Qe, Basic sig z := hfe.1
  have hbL : ∀ L ∈ [mdiff Pd Qe, mdiff Pd (mdiff Pd Qe), mdiff Qd (mdiff Qd Pe), mdiff Qd Pe,
      mdiff Pe Qd, mdiff Qe Pd], ∀ z ∈ L, Basic sig z := by
    intro L hL z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hbd z (List.mem_append_left _ (pPd.mem_iff.2 (List.mem_append_left _ hz)))
    · exact hbd z (List.mem_append_left _ (pPd.mem_iff.2 (List.mem_append_right _ hz)))
    · exact hbd z (List.mem_append_right _ (pQd.mem_iff.2 (List.mem_append_left _ hz)))
    · exact hbd z (List.mem_append_right _ (pQd.mem_iff.2 (List.mem_append_right _ hz)))
    · exact hbe z (List.mem_append_left _ (pPe.mem_iff.2 (List.mem_append_right _ hz)))
    · exact hbe z (List.mem_append_right _ (pQe.mem_iff.2 (List.mem_append_right _ hz)))
  rw [mkProd_perm hax hmu pPd pQd, mkProd_perm hax hmu pPe pQe]
  generalize hM : mdiff (Pd ++ Pe) (Qd ++ Qe) = M at pM ⊢
  generalize hN' : mdiff (Qd ++ Qe) (Pd ++ Pe) = N at pN ⊢
  generalize mdiff Pd (mdiff Pd Qe) = L1 at *
  generalize mdiff Qd (mdiff Qd Pe) = L2 at *
  generalize mdiff Pd Qe = L0 at *
  generalize mdiff Qd Pe = L3 at *
  generalize mdiff Pe Qd = L4 at *
  generalize mdiff Qe Pd = L5 at *
  -- the shape and its witness
  have v1 := ne_nil_of_perm pPd
  have v2 := ne_nil_of_perm pQd
  have v3 := ne_nil_of_perm pPe
  have v4 := ne_nil_of_perm pQe
  have hvalid : validS [decide (L0 ≠ []), decide (L1 ≠ []), decide (L2 ≠ []), decide (L3 ≠ []),
      decide (L4 ≠ []), decide (L5 ≠ [])] = true := by
    show ((decide (L0 ≠ []) || decide (L1 ≠ []) || decide (L2 ≠ []) || decide (L3 ≠ [])) &&
      (decide (L2 ≠ []) || decide (L4 ≠ []) || decide (L1 ≠ []) || decide (L5 ≠ []))) = true
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rcases hned with h | h
      · rcases v1 h with h' | h'
        · exact .inl (.inl (.inl h'))
        · exact .inl (.inl (.inr h'))
      · rcases v2 h with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
    · rcases hnee with h | h
      · rcases v3 h with h' | h'
        · exact .inl (.inl (.inl h'))
        · exact .inl (.inl (.inr h'))
      · rcases v4 h with h' | h'
        · exact .inl (.inr h')
        · exact .inr h'
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (witnesses_cover _ _ _ _ _ _ hvalid)
  have hwm := List.mem_of_find?_eq_some hw
  have hws := List.find?_some hw
  simp only [beq_iff_eq] at hws
  have hcw := List.all_eq_true.1 witnesses_ok w hwm
  obtain ⟨s, i, σ⟩ := w
  simp only at hws
  subst hws
  unfold checkW at hcw
  simp only at hcw
  split at hcw
  · rename_i p q k hpk
    simp only [Bool.and_eq_true] at hcw
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, hall⟩ := hcw
    obtain ⟨r, hr, hrow⟩ := Option.bind_eq_some_iff.1 hpk
    obtain ⟨href, hprem, hact, hconc⟩ := rowOf_spec hrow
    let ρ := rhoOf θ0 c L0 L1 L2 L3 L4 L5
    have hρ : ρ.RespectsSorts sig := rhoOf_respects hD h0 hc.1 hbL
    obtain ⟨eC, eP1, eP2, eQ1, eQ2, eR1, eR2⟩ := rhoOf_vals θ0 c L0 L1 L2 L3 L4 L5
    refine ⟨r, ?_, fun x => (σ.app x).inst ρ, ?_, ?_⟩
    · simp only [dhRules, hD.dh, ite_true, List.mem_filter]
      refine ⟨List.mem_of_getElem? hr, ?_⟩
      simp [NRule.isDestr, href]
    · intro x
      show InDomain sig x.sort ((σ.app x).inst ρ)
      unfold Subst.app
      split
      · rename_i b hb
        have hmem := List.mem_of_find?_eq_some hb
        have hx' : b.1 = x := by simpa using List.find?_some hb
        have hb' := List.all_eq_true.1 hall b hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
        rw [← hx', hb'.1]
        exact okT_built hD.hasSym_mult hD.hasSym_inv
          (fun y hy => by have := hρ y; rw [hy] at this; exact this) b.2 hb'.2
      · exact hρ x
    · have hinst : ∀ t : TheoryTerm, t.inst (fun x => (σ.app x).inst ρ) = (substT σ t).inst ρ :=
        fun t => (substT_inst σ ρ t).symm
      have hcmp : ∀ (cs ds : List (Bool × String × List (Msg FN PN))),
          (∀ x ∈ cs ++ ds, x ∈ [(decide (L0 ≠ []), "P1", L0), (decide (L1 ≠ []), "P2", L1),
            (decide (L2 ≠ []), "Q1", L2), (decide (L3 ≠ []), "Q2", L3), (decide (L4 ≠ []), "R1", L4),
            (decide (L5 ≠ []), "R2", L5)]) →
          cn (sigSyms sig) ((mkT (cs.flatMap (fun x => compT x.1 x.2.1))
            (ds.flatMap (fun x => compT x.1 x.2.1))).inst ρ) =
            mkProd (sigSyms sig) (cs.flatMap (·.2.2)) (ds.flatMap (·.2.2)) := by
        intro cs ds hsub
        refine cn_mkT (sigSyms sig) hax hmu ρ cs ds (fun x hx => ?_)
        have := hsub x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨by assumption, decide_eq_true_iff⟩
      have hP : cn (sigSyms sig) (p.inst (fun x => (σ.app x).inst ρ)) =
          .app "exp" [c, mkProd (sigSyms sig) (L0 ++ L1) (L2 ++ L3)] := by
        rw [hinst, cn_eq_of_eqE hax (eqv_S0 hD h1 ρ)]
        have := hcmp [(decide (L0 ≠ []), "P1", L0), (decide (L1 ≠ []), "P2", L1)]
          [(decide (L2 ≠ []), "Q1", L2), (decide (L3 ≠ []), "Q2", L3)] (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with (h | h) | (h | h) <;> subst h <;> simp)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
        show cn (sigSyms sig) (Term.inst ρ (.app "exp" [mv "C", mkT (compT (decide (L0 ≠ [])) "P1" ++ compT (decide (L1 ≠ [])) "P2")
          (compT (decide (L2 ≠ [])) "Q1" ++ compT (decide (L3 ≠ [])) "Q2")])) = _
        rw [Term.inst_app, cn_app_free hx1 hx2]
        simp only [List.map_cons, List.map_nil, this]
        rw [show Term.inst ρ (mv "C") = c from eC, hc.2.2]
      have hQ : cn (sigSyms sig) (q.inst (fun x => (σ.app x).inst ρ)) =
          mkProd (sigSyms sig) (L2 ++ L4) (L1 ++ L5) := by
        rw [hinst, cn_eq_of_eqE hax (eqv_S0 hD h2 ρ)]
        have := hcmp [((decide (L2 ≠ [])), "Q1", L2), ((decide (L4 ≠ [])), "R1", L4)]
          [((decide (L1 ≠ [])), "P2", L1), ((decide (L5 ≠ [])), "R2", L5)] (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with (h | h) | (h | h) <;> subst h <;> simp)
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
        exact this
      have hK : cn (sigSyms sig) (k.inst (fun x => (σ.app x).inst ρ)) =
          if M = [] ∧ N = [] then c else .app "exp" [c, mkProd (sigSyms sig) M N] := by
        rw [hinst, cn_eq_of_eqE hax (eqv_S0 hD h3 ρ)]
        show cn (sigSyms sig) (Term.inst ρ (if ((decide (L0 ≠ [])) || (decide (L4 ≠ [])) || (decide (L3 ≠ [])) || (decide (L5 ≠ []))) = true then
          .app "exp" [mv "C", mkT (compT (decide (L0 ≠ [])) "P1" ++ compT (decide (L4 ≠ [])) "R1")
            (compT (decide (L3 ≠ [])) "Q2" ++ compT (decide (L5 ≠ [])) "R2")] else mv "C")) = _
        cases hb : ((decide (L0 ≠ [])) || (decide (L4 ≠ [])) || (decide (L3 ≠ [])) || (decide (L5 ≠ [])))
        · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Decidable.not_not] at hb
          obtain ⟨⟨⟨e0, e4⟩, e3⟩, e5⟩ := hb
          simp only [eq_nil_of_perm pM e0 e4, eq_nil_of_perm pN e3 e5, and_self, ite_true,
            Bool.false_eq_true, ite_false]
          rw [show Term.inst ρ (mv "C") = c from eC, hc.2.2]
        · have hne : ¬ (M = [] ∧ N = []) := by
            rintro ⟨hM0, hN0⟩
            rw [hM0] at pM; rw [hN0] at pN
            have a1 := List.Perm.eq_nil pM.symm
            have a2 := List.Perm.eq_nil pN.symm
            simp only [List.append_eq_nil_iff] at a1 a2
            simp [a1.1, a1.2, a2.1, a2.2] at hb
          simp only [hne, ite_true, ite_false]
          have := hcmp [((decide (L0 ≠ [])), "P1", L0), ((decide (L4 ≠ [])), "R1", L4)]
            [((decide (L3 ≠ [])), "Q2", L3), ((decide (L5 ≠ [])), "R2", L5)] (by intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with (h | h) | (h | h) <;> subst h <;> simp)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at this
          rw [Term.inst_app, cn_app_free hx1 hx2]
          simp only [List.map_cons, List.map_nil, this]
          rw [show Term.inst ρ (mv "C") = c from eC, hc.2.2, mkProd_perm hax hmu pM pN]
      rw [show r.instC (sigSyms sig) (fun x => (σ.app x).inst ρ) =
        ⟨r.ref, r.rule.premises.map (·.instC (sigSyms sig) (fun x => (σ.app x).inst ρ)),
          r.rule.actions.map (·.instC (sigSyms sig) (fun x => (σ.app x).inst ρ)),
          r.rule.conclusions.map (·.instC (sigSyms sig) (fun x => (σ.app x).inst ρ))⟩ from rfl,
        href, hprem, hact, hconc]
      simp only [List.map_cons, List.map_nil, Fact.instC, kdFact, kuFact, dexpNode, hP, hQ, hK]
  · cases hcw

/-- **The table covers every normal power of a power**. -/
theorem coverFact (hD : GraphDH sig) (hE : EqFacts FN PN sig) : CoverFact sig hE :=
  coverFact_of hD hE (normalProdFacts hD hE)

end Tamarin.Cert.DH
