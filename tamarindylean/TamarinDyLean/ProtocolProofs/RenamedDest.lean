/-
  A builtin's destructor over a user constructor (design document §14 item 31, D208).

  A theory that declares a function with a builtin's name (`senc`, `aenc`, `sign`, …) and an equation
  over it has that symbol renamed by the converter (`senc` becomes `senc_u`, D72), while the builtin's
  destructor keeps its name. Tamarin's `decwrap-destr-restrict` and `decwrap-destr-manual` models
  declare `encSucc(senc(x, y), y) = true` besides the builtin symmetric encryption, so their
  translations state the builtin's equation as

      sdec(senc_u(x, y), y) = x

  a builtin's destructor (`sdec`, a reserved symbol) over a user constructor (`senc_u`). `KnownEqs`
  rejects it: the label theory's lemmas on the builtins' destructors (`app_adec`, `app_snd`, …, and
  `app_reserved`) assume that only the builtins' equations rewrite them.

  **The rule** (for any theory): an equation whose root `d` is a builtin's symbol and that is otherwise
  a known user equation (`Equation.destB`): of a shape of `Equation.userRoles`, whose constructor `c` is not a
  builtin's symbol, is public and has the role that the equation gives it (for
  `d(c(x, y), y) = x`: `xenc` or `transp`, as for a user destructor, D96, D97); or a test
  `d(…) = true`. Then `c` keeps the label rule of its role, and the equation keeps publishability:
  the attacker's rewrite `d(c(x, y), y) → x` is the rewrite `c(c(x, y), y) → x` of the same equation
  with its root renamed `c`, a user equation that `KnownEqs` accepts and `app_publishable` covers (the
  name of the root plays no part in a role's argument); a test gives the public constant `true`.

  **User projections out of tuples** (D209): PKCS#11's `attdec(<wrap, unwrap, enc, dec, …, ut>) = dec`,
  `key(<k, templ>) = k`, …: a user destructor over the builtin `pair`, which `KnownEqs` rejects as well.
  An equation whose root is not a builtin's symbol and whose right-hand side is reached from an argument
  of its left-hand side through arguments of pairs (or of generic symbols, as D201) keeps publishability:
  the components of a publishable pair are publishable (`Equation.projB`, `rewrite_proj_pub`).

  As in `BlindSig.lean` (D200), nothing in `Labels.lean` changes: the theory's signature without these
  equations (`Signature.keep keepD`) must be known to the label theory (`KnownEqs`), and the attacker's
  applications on the full signature are those of the reduced one, unless a dropped equation rewrites
  first (`app_keep`). `#tamarin_proof_invariant_dest` and `#tamarin_proof_kit_dest` are the proof setup
  commands for such a theory (`#tamarin_proof_invariant` and `#tamarin_proof_kit` need `KnownEqs sig`).
-/
import TamarinDyLean.ProtocolProofs.BlindSig
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option linter.unusedSectionVars false

namespace Tamarin

open Semantics

open DY

/-! ## The equations this module handles -/

section Checks

variable [AppRoles]

/-- **A builtin's destructor over a user constructor** (D208): an equation whose root `d` is a
    builtin's symbol, and that is a user equation of a known shape whose constructor `c` is not a
    builtin's symbol, is public and has the role the equation gives it, or a test `d(…) = true`. -/
def Semantics.Equation.destB (r : Equation) : Bool :=
  match r.lhs with
  | .app d _ => reserved.contains d &&
      ((r.userRoles.any fun (c, d', ρ) => d' == d && AppRoles.role c == some ρ && !(reserved.contains c) &&
          AppRoles.priv c == false && ρ.okB) ||
        EquationTerm.beq r.rhs (.app "true" []))
  | .var _ => false

mutual
/-- `q` is `p`, or a pattern reached from `p` through arguments of pairs and of generic symbols (as
    `reachG` of `BlindSig.lean`, D201, with pairs). -/
def reachT (q : EquationTerm) : EquationTerm → Bool
  | .var n => EquationTerm.beq (.var n) q
  | .app g ps => EquationTerm.beq (.app g ps) q || ((g == "pair" || symGeneric g) && reachTs q ps)
def reachTs (q : EquationTerm) : List EquationTerm → Bool
  | [] => false
  | p :: ps => reachT q p || reachTs q ps
end

/-- **A user projection out of tuples** (D209): an equation whose root is not a builtin's symbol and
    whose right-hand side is reached from an argument of its left-hand side through arguments of
    pairs (and of generic symbols): PKCS#11's `attdec(<wrap, unwrap, enc, dec, …, ut>) = dec` and
    `key(<k, templ>) = k`. -/
def Semantics.Equation.projB (r : Equation) : Bool :=
  match r.lhs with
  | .app d ps => !(reserved.contains d) && reachTs r.rhs ps
  | .var _ => false

/-- The equations that stay in the reduced signature: all but the builtins' destructors over user
    constructors (D208) and the user projections out of tuples (D209). -/
abbrev keepD (r : Equation) : Bool := !(r.destB || r.projB)

end Checks

/-! ## Renaming an equation's root -/

section Rename

variable [Bytes.Def] [Bytes.Has AppF]

/-- The rewrite with `d(ps) = rhs` at `f` is the rewrite with `c(ps) = rhs` at `c`. -/
theorem rewrite_rename {d c f : String} {ps : List EquationTerm} {rhs : EquationTerm} {args : List Bytes} {b : Bytes}
    (h : Equation.rewrite? ⟨.app d ps, rhs⟩ f args = some b) : Equation.rewrite? ⟨.app c ps, rhs⟩ c args = some b := by
  simp only [Equation.rewrite?] at h ⊢
  split at h
  · simpa using h
  · cases h

end Rename

/-- **Renaming a user equation's root keeps its role**: an equation of a shape of `Equation.userRoles`
    with the destructor `d` and the constructor `c ≠ d` has the same shape with its root renamed `c`
    (the destructor's name is a variable of every shape; only `eta`'s root is its constructor). -/
theorem userRoles_rename {r : Equation} {c d : String} {ρ : Role} (h : (c, d, ρ) ∈ r.userRoles) (hcd : c ≠ d) :
    ∃ ps, r.lhs = .app d ps ∧ (c, c, ρ) ∈ (⟨.app c ps, r.rhs⟩ : Equation).userRoles := by
  rcases Equation.userRoles_mem h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨P, M, Q, rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨F, S, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact (hcd rfl).elim
    | exact ⟨_, rfl, by simp [Equation.userRoles]⟩

/-! ## The attacker's applications keep publishability -/

section Attacker

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable [ExecTrace.Def] [ProofTrace.Def] [AppPreds] [AppRoles]
variable [Bytes.Invariants.Def] [Bytes.Invariants.Has App.invariants] [Bytes.Invariants.Lawful]

/-- A symbol that is not a builtin's is applied by the theory's equations only (not the multiset union,
    Diffie-Hellman, bilinear pairing or exclusive or). -/
theorem app_of_not_reserved {sig : Signature} {c : String} (hc : c ∉ reserved) (args : List Bytes) :
    Tamarin.app sig c args =
      match sig.rules.findSome? (fun r => r.rewrite? c args) with
      | some b => b
      | none =>
        match sig.acSym? c with
        | some s => mkAC s args
        | none => node c args := by
  have h1 : c ≠ "union" := fun he => hc (by subst he; simp [reserved])
  have h2 : Signature.dhSyms.contains c = false := by
    cases hd : Signature.dhSyms.contains c
    · rfl
    · exact (hc (List.mem_append_left _ (List.mem_append_right _ (List.contains_iff_mem.1 hd)))).elim
  have h3 : Signature.bpSyms.contains c = false := by
    cases hd : Signature.bpSyms.contains c
    · rfl
    · exact (hc (List.mem_append_right _ (List.contains_iff_mem.1 hd))).elim
  have h4 : c ≠ "xor" := fun he => hc (by subst he; simp [reserved])
  have hu : ¬ (sig.multiset && decide (c = "union")) = true := by simp [h1]
  have hd : (sig.dh && Signature.dhSyms.contains c) = false := by rw [h2, Bool.and_false]
  have hbp : (sig.dh && sig.bp && Signature.bpSyms.contains c) = false := by rw [h3, Bool.and_false]
  have hx : ¬ (sig.xor && decide (c = "xor")) = true := by simp [h4]
  unfold Tamarin.app
  simp only [hu, hd, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The rewrite of a builtin's destructor over a user constructor keeps publishability** (D208): the
    same equation with its root renamed `c` is a user equation that `KnownEqs` accepts. -/
theorem rewrite_dest_pub {sig : Signature} (hb : KnownEqs (sig.keep keepD)) {r : Equation} (hd : r.destB = true)
    {tr : ProofTrace} {f : String} {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b)
    (h : ∀ a ∈ args, a.Publishable tr)
    (hdrop : sig.dh = false ∨ DHDropAt tr) (hpt : AppPreds.ptPub = none ∨ BPDropAt tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.destB] at hd
  | app d ps =>
    simp only [Equation.destB, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
      Bool.not_eq_true', List.contains_iff_mem] at hd
    obtain ⟨hdr, ⟨⟨c, d', ρ⟩, hmem, ⟨⟨⟨⟨rfl, hrole⟩, hcr⟩, hcp⟩, hok⟩⟩ | ht⟩ := hd
    · have hcr' : c ∉ reserved := fun hm => by simp_all
      have hcd : c ≠ d' := fun he => hcr' (he ▸ hdr)
      obtain ⟨ps', hl, hmem'⟩ := userRoles_rename hmem hcd
      simp only [Semantics.Term.app.injEq, true_and] at hl
      subst hl
      -- the equation with its root renamed `c`, alone in a signature
      let sig' : Signature := { sig with rules := [⟨.app c ps, rhs⟩] }
      have hk : KnownEqs sig' := by
        refine ⟨fun r0 hr0 => ?_, hb.privEq, hb.privUnique, hb.noAC⟩
        simp only [sig', List.mem_singleton] at hr0
        subst hr0
        exact .inr (.inl ⟨c, c, ρ, hmem', hrole, .inl hcr', hcr', Role.ok_of_okB hok⟩)
      have hp := app_publishable hk c args h (.inr hcp) hdrop hpt
      rwa [app_of_not_reserved hcr', show sig'.rules = [⟨.app c ps, rhs⟩] from rfl, List.findSome?_cons,
        rewrite_rename hrw] at hp
    · rw [EquationTerm.eq_of_beq ht] at hrw
      rw [rewrite_true hrw]
      exact node_publishable (by simp)

/-- `pair` has the generic shape, for any arguments. -/
theorem shape_pair (args : List Bytes) : shape "pair" args = .other := by
  unfold shape
  split <;> simp_all [reserved]

mutual
theorem reachT_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (p : EquationTerm), reachT q p = true → (instEquationTerm s p).Publishable tr → (instEquationTerm s q).Publishable tr
  | .var n, h, hp => by
    simp only [reachT] at h
    rw [← EquationTerm.eq_of_beq h]; exact hp
  | .app g ps, h, hp => by
    simp only [reachT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨hg, h⟩
    · rw [← EquationTerm.eq_of_beq h]; exact hp
    · simp only [instEquationTerm] at hp
      refine reachTs_pub s q ps h ?_
      rcases hg with rfl | hg
      · exact node_args_publishable (f := "pair") (by decide) (shape_pair _) (by decide) hp
      · exact generic_args_pub hg hp
theorem reachTs_pub {tr : ProofTrace} (s : Subst) (q : EquationTerm) :
    ∀ (ps : List EquationTerm), reachTs q ps = true → (∀ a ∈ instEquationTerms s ps, a.Publishable tr) → (instEquationTerm s q).Publishable tr
  | [], h, _ => by simp [reachTs] at h
  | p :: ps, h, hp => by
    simp only [reachTs, Bool.or_eq_true] at h
    rcases h with h | h
    · exact reachT_pub s q p h (hp _ (by simp [instEquationTerms]))
    · exact reachTs_pub s q ps h (fun a ha => hp a (by simp only [instEquationTerms]; exact List.mem_cons_of_mem _ ha))
end

/-- **The rewrite of a user projection out of tuples keeps publishability** (D209): the arguments of a
    publishable pair are publishable. -/
theorem rewrite_proj_pub {tr : ProofTrace} {r : Equation} (hg : r.projB = true) {f : String}
    {args : List Bytes} {b : Bytes} (hrw : r.rewrite? f args = some b) (h : ∀ a ∈ args, a.Publishable tr) :
    b.Publishable tr := by
  rcases r with ⟨lhs, rhs⟩
  cases lhs using EquationTerm.cases with
  | var n => simp [Equation.projB] at hg
  | app d ps =>
    simp only [Equation.projB, Bool.and_eq_true] at hg
    obtain ⟨-, s, rfl, rfl⟩ := rewrite_sound hrw
    exact reachTs_pub s rhs ps hg.2 h

/-- **Applying a function symbol to publishable values gives a publishable value**, for a signature
    whose equations are known (`KnownEqs`) except for builtins' destructors over user constructors
    (`Equation.destB`) and user projections out of tuples (`Equation.projB`). -/
theorem app_publishable_dest {sig : Signature} (hb : KnownEqs (sig.keep keepD)) {tr : ProofTrace}
    (f : String) (args : List Bytes) (h : ∀ a ∈ args, a.Publishable tr)
    (hpriv : f ∈ reserved ∨ AppRoles.priv f = false)
    (hdrop : sig.dh = false ∨ DHDropAt tr) (hpt : AppPreds.ptPub = none ∨ BPDropAt tr) :
    (Tamarin.app sig f args).Publishable tr := by
  rcases app_keep sig keepD f args with he | ⟨r, -, hq, hrw⟩
  · rw [he]; exact app_publishable hb f args h hpriv hdrop hpt
  · have hx : r.destB = true ∨ r.projB = true := by
      simp only [keepD, Bool.not_eq_false', Bool.or_eq_true] at hq
      exact hq
    rcases hx with hx | hx
    · exact rewrite_dest_pub hb hx hrw h hdrop hpt
    · exact rewrite_proj_pub hx hrw h

/-- **The attacker's applications keep publishability** (DyLean's attacker-knowledge theorem), for a
    signature with builtins' destructors over user constructors (D208) and user projections out of
    tuples (D209). -/
theorem App.attackerPublishable_dest [Trace.Invariant.Def] [DHDrop] [BPDrop] {sig : Signature}
    (hb : KnownEqs (sig.keep keepD)) (hac : sig.ac = [] := by rfl) :
    Bytes.publishable_of_attackerKnows.Part (App.attackerKnows sig) :=
  App.attackerPublishable_of_app (fun tr hinv f args hpub hargs =>
    have hpub' : (sig.keep keepD).isPublic f args.length = true := by
      simpa [Signature.isPublic, Signature.keep] using hpub
    app_publishable_dest hb f args hargs
      (.inr (hb.priv_of_public hpub')) (.inr (DHDrop.pf tr hinv)) (BPDrop.pf tr hinv)) hac

end Attacker

/-! ## The proof setup -/

open Lean Elab Command

set_option hygiene false in
/-- `#tamarin_proof_invariant` for a theory with builtins' destructors over user constructors (D208):
    the trace invariant, `sig_knownD : KnownEqs (sig.keep keepD)` by `decide`, the default public
    Diffie-Hellman powers (D69) and points (D132), and the attacker-knowledge theorem
    `App.attackerPublishable_dest`. -/
elab "#tamarin_proof_invariant_dest" : command => do
  proofInvariant
    (← `(command|
      /-- Without the builtins' destructors over user constructors, the theory's equations are known to
          the label theory (D208). -/
      theorem sig_knownD : Tamarin.KnownEqs (sig.keep Tamarin.keepD) :=
        Tamarin.KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)))
    (← `(Tamarin.App.attackerPublishable_dest sig_knownD))

set_option hygiene false in
/-- `#tamarin_proof_kit` for a theory with builtins' destructors over user constructors (D208): the
    short kit (`proofKit` without the lemmas of the full kit), with `pair_free`, the tuple lemmas from
    `pair` being a free symbol instead of `KnownEqs`, and `tuple_args_pub`. -/
elab "#tamarin_proof_kit_dest" : command => do
  proofKit {
    cons := ← `(Tamarin.tuple_cons_of_free pair_free)
    inj := ← `(Tamarin.tuple_inj_of_free pair_free)
    pub := ← `(Tamarin.tuple_publishable_of_free pair_free)
    full := false
    args := some (← `(Tamarin.tuple_args_publishable_of_free pair_free)) }

end Tamarin
