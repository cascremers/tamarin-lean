/-
  Destructor equations whose result lies deep inside the left-hand side (design document §14
  item 37, D212): the ECC DAA models of `eurosp19-eccDAA`.

  Their seven equations (`verifyMAC`, `calcU`, `verifyCre`, `verifyBlindCre`, `calcR1`, `calcR2`,
  `checkAnon`) are subterm-convergent: each right-hand side is a constant (`accept`, `deanon`) or a
  subterm of the left-hand side, e.g.

      calcR1(minus(multp(s(r, f), J), multp(H4(c, m, J, K, bsn, multp(r, J), R2, nt), K))) = multp(r, J)

  None has a shape of `Equation.userRoles`, so `KnownEqs` fails, and `TamarinDyLean/ProtocolProofs/BlindSig.lean`'s
  equations over generic symbols (D201) do not fit either: the signatures send `multp(~l, B)` with a
  secret credential `B`, so `multp` cannot be a generic node (the meet of its arguments' labels).
  Here `multp` gets the role `recSig` (declared by the proof): `multp(x, y)` has `x`'s label, as
  `revealSign(m, sk)` has `m`'s, and the attacker learns nothing about `y` from it. An equation keeps
  publishability when the attacker applies it to publishable arguments if

  * its right-hand side is reached from an argument of its left-hand side through arguments of
    generic symbols and through the first argument of a symbol with the role `recSig` (`reachM`):
    a publishable generic node has publishable arguments, and a publishable `recSig` node a
    publishable first argument; or
  * its right-hand side has only generic symbols, and each of its variables is reached so
    (`Equation.deepB`): a generic node of publishable arguments is publishable. A constant
    right-hand side (`accept`) needs nothing of the left-hand side.

  This generalises D201 (`Equation.genericB`, `Equation.subtermB`) by the `recSig` arguments, and the
  left-hand side may contain any symbol (`pk(isk)` in `verifyCre`). Nothing in `Labels.lean` or
  `BlindSig.lean` changes: the theory's signature without these equations (`keepDeep`) must be what
  `BlindSig.lean` handles (`KnownEqs` after `keepB`), and the attacker's applications on the full
  signature are those of the reduced one, unless a dropped equation rewrites first (`app_keep`).
-/
import TamarinDyLean.ProtocolProofs.BlindSig

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

section Checks

variable [AppRoles]

/-- A symbol with the label of its first argument (role `recSig`, not a builtin's). -/
def symMsg (f : String) : Bool := !(reserved.contains f) && AppRoles.role f == some .recSig

mutual
/-- `q` is `p`, or a pattern reached from `p` through arguments of generic symbols and the first
    argument of `recSig` symbols. -/
def reachM (q : EquationTerm) : EquationTerm → Bool
  | .var n => EquationTerm.beq (.var n) q
  | .app g ps => EquationTerm.beq (.app g ps) q || (symGeneric g && reachMs q ps) || (symMsg g && reachM2 q ps)
def reachMs (q : EquationTerm) : List EquationTerm → Bool
  | [] => false
  | p :: ps => reachM q p || reachMs q ps
/-- `q` is reached from the first of exactly two arguments. -/
def reachM2 (q : EquationTerm) : List EquationTerm → Bool
  | [] => false
  | p :: ps => reachM q p && ps.length == 1
end

/-- **An equation whose result is reached** (D212): its right-hand side is reached from an argument
    of its left-hand side (`reachM`), or it has only generic symbols and each of its variables is
    reached. -/
def Semantics.Equation.deepB (r : Equation) : Bool :=
  match r.lhs with
  | .app _ ps => reachMs r.rhs ps || (equationTermGeneric r.rhs && (equationTermVars r.rhs).all fun n => reachMs (.var n) ps)
  | .var _ => false

/-- The equations of `Equation.deepB` do not stay in the reduced signature. -/
abbrev keepDeep (r : Equation) : Bool := !r.deepB

end Checks

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- The first argument of a publishable `recSig` node is publishable: it has the node's label, and
    its invariant is among the node's. -/
theorem msg_arg_pub {tr : ProofTrace} {g : String} (hg : symMsg g = true) {a b : Bytes}
    (hp : (node g [a, b]).Publishable tr) : a.Publishable tr := by
  simp only [symMsg, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hg
  obtain ⟨hgr, hrole⟩ := hg
  have hgr' : g ∉ reserved := fun hm => by simp_all
  obtain ⟨hi, hl⟩ := hp
  rw [node_label, labelRule_recSig hrole hgr'] at hl
  exact ⟨((node_Invariant g [a, b] tr).1 hi).1 a (by simp), hl⟩

mutual
theorem reachM_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (p : EquationTerm), reachM q p = true → (instEquationTerm s p).Publishable tr → (instEquationTerm s q).Publishable tr
  | .var n, h, hp => by
    simp only [reachM] at h
    rw [← EquationTerm.eq_of_beq h]; exact hp
  | .app g ps, h, hp => by
    simp only [reachM, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨hg, h⟩) | ⟨hg, h⟩
    · rw [← EquationTerm.eq_of_beq h]; exact hp
    · simp only [instEquationTerm] at hp
      exact reachMs_pub s q ps h (generic_args_pub hg hp)
    · simp only [instEquationTerm] at hp
      exact reachM2_pub s q ps h hg hp
theorem reachMs_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (ps : List EquationTerm), reachMs q ps = true → (∀ a ∈ instEquationTerms s ps, a.Publishable tr) → (instEquationTerm s q).Publishable tr
  | [], h, _ => by simp [reachMs] at h
  | p :: ps, h, hp => by
    simp only [reachMs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact reachM_pub s q p h (hp _ (by simp [instEquationTerms]))
    · exact reachMs_pub s q ps h (fun a ha => hp a (by simp only [instEquationTerms]; exact List.mem_cons_of_mem _ ha))
theorem reachM2_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (ps : List EquationTerm), reachM2 q ps = true → ∀ {g : String}, symMsg g = true →
      (node g (instEquationTerms s ps)).Publishable tr → (instEquationTerm s q).Publishable tr
  | [], h, _, _, _ => by simp [reachM2] at h
  | p :: ps, h, g, hg, hp => by
    simp only [reachM2, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h, hl⟩ := h
    match ps, hl with
    | [p2], _ =>
      simp only [instEquationTerms] at hp
      exact reachM_pub s q p h (msg_arg_pub hg hp)
end

/-- **The rewrite of an equation whose result is reached keeps publishability** (D212). -/
theorem rewrite_deep_pub {tr : ProofTrace} {r : Equation} (hg : r.deepB = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (h : ∀ a ∈ args, a.Publishable tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.deepB] at hg
  | app d ps =>
    simp only [Equation.deepB, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at hg
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    rcases hg with hg | ⟨hrhs, hvars⟩
    · exact reachMs_pub s rhs ps hg h
    · exact generic_inst_pub s rhs hrhs (fun n hn => reachMs_pub s (.var n) ps (hvars n hn) h)

/-- **Applying a function symbol to publishable values gives a publishable value**, for a signature
    whose equations are those of `Equation.deepB` and those that `BlindSig.lean` handles. -/
theorem app_publishable_deep {sig : Signature} (hb : KnownEqs ((sig.keep keepDeep).keep keepB))
    {tr : ProofTrace} (hdropB : ∀ B ∈ (sig.keep keepDeep).blindSyms, BlindDropAt B tr) (f : String)
    (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (hdrop : sig.dh = false ∨ DHDropAt tr) (hpt : AppPreds.ptPub = none ∨ BPDropAt tr) :
    (Tamarin.app sig f args).Publishable tr := by
  rcases app_keep sig keepDeep f args with he | ⟨r, -, hq, hrw⟩
  · rw [he]; exact app_publishable_extra hb hdropB f args h hpriv hdrop hpt
  · have hx : r.deepB = true := by simpa [keepDeep] using hq
    exact rewrite_deep_pub hx hrw h

/-- **The attacker's applications keep publishability**, for a signature with equations whose results
    are reached (D212) besides those of `BlindSig.lean` (D200, D201). -/
theorem App.attackerPublishable_deep [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature}
    (hb : KnownEqs ((sig.keep keepDeep).keep keepB))
    (hdropB : ∀ tr : ProofTrace, tr.Invariant → ∀ B ∈ (sig.keep keepDeep).blindSyms, BlindDropAt B tr)
    (hac : sig.ac = [] := by rfl) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_of_app (fun tr hinv f args hpub hargs =>
    have hpub' : ((sig.keep keepDeep).keep keepB).isPublic f args.length = true := by
      simpa [Signature.isPublic, Signature.keep] using hpub
    app_publishable_deep hb (hdropB tr hinv) f args hargs
      (.inr (hb.priv_of_public hpub')) (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)) hac

/-- **Applying a function symbol to publishable values gives a publishable value**, for a signature whose
    equations that `P` rejects keep publishability by the protocol's proof (`hobl`, D213: equations that no
    label rule covers, such as threshold decryption's combination of shares), and whose other equations are
    those of `Equation.deepB`, of `BlindSig.lean` and of `KnownEqs`. -/
theorem app_publishable_obl {sig : Signature} (P : Equation → Bool)
    (hb : KnownEqs (((sig.keep P).keep keepDeep).keep keepB)) {tr : ProofTrace}
    (hdropB : ∀ B ∈ ((sig.keep P).keep keepDeep).blindSyms, BlindDropAt B tr)
    (hobl : ∀ r ∈ sig.rules, P r = false → ∀ (f : String) (args : List Bytes) (b : Bytes),
      r.rewrite? f args = some b → (∀ a ∈ args, a.Publishable tr) → b.Publishable tr)
    (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (hdrop : sig.dh = false ∨ DHDropAt tr) (hpt : AppPreds.ptPub = none ∨ BPDropAt tr) :
    (Tamarin.app sig f args).Publishable tr := by
  rcases app_keep sig P f args with he | ⟨r, hr, hq, hrw⟩
  · rw [he]; exact app_publishable_deep hb hdropB f args h hpriv hdrop hpt
  · exact hobl r hr hq f args _ hrw h

/-- **The attacker's applications keep publishability**, for a signature with equations that the protocol
    proves to keep publishability (`hobl`, D213), besides those of `Equation.deepB` (D212) and
    `BlindSig.lean` (D200, D201). -/
theorem App.attackerPublishable_obl [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature} (P : Equation → Bool)
    (hb : KnownEqs (((sig.keep P).keep keepDeep).keep keepB))
    (hdropB : ∀ tr : ProofTrace, tr.Invariant → ∀ B ∈ ((sig.keep P).keep keepDeep).blindSyms, BlindDropAt B tr)
    (hobl : ∀ tr : ProofTrace, tr.Invariant → ∀ r ∈ sig.rules, P r = false → ∀ (f : String) (args : List Bytes)
      (b : Bytes), r.rewrite? f args = some b → (∀ a ∈ args, a.Publishable tr) → b.Publishable tr)
    (hac : sig.ac = [] := by rfl) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_of_app (fun tr hinv f args hpub hargs =>
    have hpub' : (((sig.keep P).keep keepDeep).keep keepB).isPublic f args.length = true := by
      simpa [Signature.isPublic, Signature.keep] using hpub
    app_publishable_obl P hb (hdropB tr hinv) (hobl tr hinv) f args hargs
      (.inr (hb.priv_of_public hpub')) (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)) hac

end Attacker

end Tamarin
