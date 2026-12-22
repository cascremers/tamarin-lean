/-
  The part of the attacker's invariant that is particular to Diffie-Hellman, `InvDH`.

  * `FactorAvail`: every accessible factor (`afactors`) of an argument of a conclusion has a
    `KU` or a `KD` node (thesis Lemma A.14: the attacker can construct the factors of the
    products that protocols send).
  * `DExpNodes`: every `d_exp` node takes `KD(c ^ d)` and `KU(e)` and concludes the normal form
    of `(c ^ d) ^ e` (`dexpNode`), `e` has a `KU` node and `c ^ d` a `KD` node that is no
    `d_exp` node (`KDSrc`).
  * `Scaled` records the original point and public scalar used by each scaling eliminator.
    Consecutive public scalars can be combined into one application.
  * `dg.NoEdge dhNoEdge` excludes consecutive power eliminations and scaling
    eliminations followed by another scaling or a pairing elimination.

  `InvDH.add` keeps it for a new node; `invDH_other` is `KeptByOther` for the nodes of the
  protocol's rules (factor-restricted variants, `factorRestricted V`, Lemma A.4), Fresh,
  `isend` and `irecv`.
-/
import TamarinCertCore.DH.FactorsM
import TamarinCertCore.DH.Interfaces
import TamarinCertCore.NormalForm.Realisation

set_option autoImplicit false

namespace Tamarin.Cert.DH

set_option linter.unusedSectionVars false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

variable {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]

/-! ## The invariant -/

/-- The attacker has a `KU` or a `KD` node of the message. -/
def Known (dg : DGraph FN PN) (z : Msg FN PN) : Prop := HasKU dg z ∨ HasKD dg z

/-- **Factor knowledge** (thesis Lemma A.14): every accessible factor of an argument of a
    conclusion is known. -/
def FactorAvail (bp : Bool) (dg : DGraph FN PN) : Prop :=
  ∀ c f, dg.conc c = some f → ∀ m ∈ f.args, ∀ z ∈ afactors bp m, Known dg z

/-- A `KD` node of the message that is no `d_exp` node. -/
def KDSrc (dg : DGraph FN PN) (m : Msg FN PN) : Prop :=
  ∃ i0, dg.kdConc i0 m ∧ ∀ g0 : GInst FN PN, dg.nodes[i0]? = some g0 → g0.ref.isDExp = false

theorem KDSrc.prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)}
    (h : dg'.nodes = dg.nodes ++ ns) {m : Msg FN PN} (hk : KDSrc dg m) : KDSrc dg' m := by
  obtain ⟨i0, hkd, hnd⟩ := hk
  have hlt : i0 < dg.nodes.length := by
    obtain ⟨g, hg, -⟩ := hkd; exact (List.getElem?_eq_some_iff.1 hg).1
  refine ⟨i0, kdConc_prefix h hkd, fun g0 hg0 => hnd g0 ?_⟩
  rwa [h, List.getElem?_append_left hlt] at hg0

/-- Every `d_exp` node raises `KD(c ^ d)` to `KU(e)` and concludes the normal form; `e` has a
    `KU` node and `c ^ d` a `KD` node that is no `d_exp` node; the node is no forbidden
    exponentiation (`GInst.ForbiddenExp`). -/
def DExpNodes {sig : Signature} (hE : EqFacts FN PN sig) (dg : DGraph FN PN) : Prop :=
  ∀ g ∈ dg.nodes, g.ref.isDExp = true →
    ∃ c d e, g = dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e])) ∧ HasKU dg e ∧
      KDSrc dg (.app "exp" [c, d]) ∧ ¬ g.ForbiddenExp sig

/-- An acquired point before any known scalar is applied. -/
def PointSrc (dg : DGraph FN PN) (m : Msg FN PN) : Prop :=
  ∃ i, dg.kdConc i m ∧ ∀ g : GInst FN PN, dg.nodes[i]? = some g → g.ref.isDScale = false

theorem PointSrc.prefix {dg dg' : DGraph FN PN} {ns : List (GInst FN PN)}
    (h : dg'.nodes = dg.nodes ++ ns) {m : Msg FN PN} (hk : PointSrc dg m) : PointSrc dg' m := by
  obtain ⟨i,hkd,hnd⟩ := hk
  have hlt : i < dg.nodes.length := by
    obtain ⟨g,hg,-⟩ := hkd; exact (List.getElem?_eq_some_iff.1 hg).1
  refine ⟨i, kdConc_prefix h hkd, fun g hg => hnd g ?_⟩
  rwa [h, List.getElem?_append_left hlt] at hg

/-- An application of a known scalar to an acquired scaled point. -/
def Scaled {sig : Signature} (hE : EqFacts FN PN sig) (dg : DGraph FN PN) (g : GInst FN PN) : Prop :=
  ∃ t s p : Msg FN PN,
    g.conclusions = [⟨"KD", true, [nfc hE (.app "pmult" [t, .app "pmult" [s,p]])]⟩] ∧
    HasKU dg t ∧ PointSrc dg (.app "pmult" [s,p])

theorem Scaled.prefix {sig : Signature} {hE : EqFacts FN PN sig} {dg dg' : DGraph FN PN}
    {ns : List (GInst FN PN)} (h : dg'.nodes = dg.nodes ++ ns) {g : GInst FN PN}
    (hs : Scaled hE dg g) : Scaled hE dg' g := by
  obtain ⟨t,s,p,hc,⟨j,hj⟩,hp⟩ := hs
  exact ⟨t,s,p,hc,⟨j,kuConc_prefix h hj⟩,hp.prefix h⟩

/-- **The attacker's invariant particular to Diffie-Hellman.** -/
structure InvDH {sig : Signature} (hE : EqFacts FN PN sig) (dg : DGraph FN PN) : Prop where
  noEdge : dg.NoEdge dhNoEdge
  avail : FactorAvail sig.bp dg
  dexp : DExpNodes hE dg
  scaled : ∀ g ∈ dg.nodes, g.ref.isDScale = true → Scaled hE dg g
  bp : dg.NormalBP sig

theorem InvDH.empty {sig : Signature} (hE : EqFacts FN PN sig) : InvDH hE (⟨[], []⟩ : DGraph FN PN) :=
  ⟨fun e he => by simp at he, fun c f h => by simp [DGraph.conc] at h, fun g hg => by simp at hg,
    fun g hg => by simp at hg, fun i g hg => by simp at hg⟩

theorem Known.add {dg : DGraph FN PN} {g : GInst FN PN} {src : List (Nat × Nat)}
    {z : Msg FN PN} (h : Known dg z) : Known (addNode dg g src) z := by
  have hpre : (addNode dg g src).nodes = dg.nodes ++ [g] := rfl
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact .inl ⟨i, kuConc_prefix hpre hi⟩
  · exact .inr ⟨i, kdConc_prefix hpre hi⟩

theorem Known.ext {dg dg' : DGraph FN PN} {p p' : List (Nat × Nat)} (h : AExt dg dg' p p')
    {z : Msg FN PN} (hz : Known dg z) : Known dg' z :=
  hz.elim (fun h' => .inl (h.hasKU h')) (fun h' => .inr (h.hasKD h'))

/-- A new node keeps `InvDH` if its power, scaling and pairing eliminations
    have the required origins and all its accessible factors are known. -/
theorem InvDH.add {sig : Signature} {hE : EqFacts FN PN sig} {dg : DGraph FN PN} (hI : InvDH hE dg)
    (hlt : ∀ e ∈ dg.edges, e.1.1 < dg.nodes.length ∧ e.2.1 < dg.nodes.length)
    {g : GInst FN PN} {src : List (Nat × Nat)}
    (hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c.1 < dg.nodes.length)
    (hedge : g.ref.isDExp = true → ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c →
      ∀ g0 : GInst FN PN, dg.nodes[c.1]? = some g0 →
      g0.ref.isDExp = false)
    (havail : ∀ fa ∈ g.conclusions, ∀ m ∈ fa.args, ∀ z ∈ afactors sig.bp m, Known (addNode dg g src) z)
    (hdexp : g.ref.isDExp = true →
      ∃ c d e, g = dexpNode c d e (nfc hE (.app "exp" [.app "exp" [c, d], e])) ∧ HasKU dg e ∧
        KDSrc dg (.app "exp" [c, d]) ∧ ¬ g.ForbiddenExp sig)
    (hbp : g.ref.isDBP = false ∨
      (∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → ∀ g0 : GInst FN PN, dg.nodes[c.1]? = some g0 →
        g0.ref.isDScale = false) ∧
      (g.ref.isDScale = true → Scaled hE dg g))
    (hnf : ¬ dg.ForbiddenBP sig dg.nodes.length g) :
    InvDH hE (addNode dg g src) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he g1 g2 h1 h2
    rcases mem_addNode_edges he with he' | ⟨v, hv, he2⟩
    · obtain ⟨l1, l2⟩ := hlt e he'
      rw [addNode_node_lt dg g src l1] at h1
      rw [addNode_node_lt dg g src l2] at h2
      exact hI.noEdge e he' g1 g2 h1 h2
    · rw [he2] at h2
      have hg2 : g2 = g := by
        rcases addNode_node dg g src h2 with ⟨hl, _⟩ | ⟨_, h⟩
        · exact absurd hl (Nat.lt_irrefl _)
        · exact h
      subst hg2
      have l1 := hsrc v e.1 hv
      rw [addNode_node_lt dg g2 src l1] at h1
      have h1' : (g1.ref.isDExp && g2.ref.isDExp) = false := by
        cases hd : g2.ref.isDExp
        · simp
        · rw [hedge hd v e.1 hv g1 h1]; rfl
      unfold dhNoEdge
      rw [h1']
      rcases hbp with hbp | ⟨hs,-⟩
      · simp [hbp]
      · rw [hs v e.1 hv g1 h1]; rfl
  · intro c f hc m hm z hz
    rw [addNode_conc] at hc
    split at hc
    · exact (hI.avail c f hc m hm z hz).add
    · split at hc
      · exact havail f (List.mem_of_getElem? hc) m hm z hz
      · cases hc
  · intro g' hg' hd
    rcases List.mem_append.1 hg' with h | h
    · obtain ⟨c, d, e, h1, ⟨j, hj⟩, hs, hf⟩ := hI.dexp g' h hd
      exact ⟨c, d, e, h1, ⟨j, kuConc_prefix (rfl : (addNode dg g src).nodes = dg.nodes ++ [g]) hj⟩,
        hs.prefix rfl, hf⟩
    · obtain ⟨c, d, e, h1, ⟨j, hj⟩, hs, hf⟩ := hdexp (List.mem_singleton.1 h ▸ hd)
      rw [List.mem_singleton.1 h]
      exact ⟨c, d, e, h1, ⟨j, kuConc_prefix (rfl : (addNode dg g src).nodes = dg.nodes ++ [g]) hj⟩,
        hs.prefix rfl, hf⟩

  · intro g' hg' hd
    rcases List.mem_append.1 hg' with hm | hm
    · exact (hI.scaled g' hm hd).prefix rfl
    rw [List.mem_singleton.1 hm] at hd ⊢
    rcases hbp with hbp | ⟨-, hs⟩
    · cases h : g.ref <;> simp [RuleRef.isDScale, RuleRef.isDBP, h] at hd hbp
      subst_vars; simp at hbp
    · exact (hs hd).prefix rfl

  · intro i g' hg' hf
    have hp (hi : i ≤ dg.nodes.length) : dg.ForbiddenBP sig i g' := by
      refine hf.mono (fun j hj m hk => ?_)
      obtain ⟨q,hq,hc⟩ := hk
      rw [addNode_node_lt dg g src (Nat.lt_of_lt_of_le hj hi)] at hq
      exact ⟨q,hq,hc⟩
    rcases addNode_node dg g src hg' with ⟨hlt, hg⟩ | ⟨he,he'⟩
    · exact hI.bp i g' hg (hp (Nat.le_of_lt hlt))
    · subst g'; subst i; exact hnf (hp (Nat.le_refl _))

theorem not_forbiddenBP {sig : Signature} {dg : DGraph FN PN} {i : Nat} {g : GInst FN PN}
    (hx : g.ref.isDExp = false) (hp : g.ref.isDBP = false) : ¬ dg.ForbiddenBP sig i g := by
  rintro ⟨_,_,_,_,_,_,_,⟨hr,_⟩ | ⟨hr,_⟩⟩
  · rw [hr] at hp; cases hp
  · rw [hr] at hx; cases hx

/-- **No node of a graph with the invariant is a forbidden exponentiation**: a `d_exp` node is
    none by `DExpNodes`, and another node is no `d_exp` node. -/
theorem InvDH.noForbidden {sig : Signature} {hE : EqFacts FN PN sig} {dg : DGraph FN PN}
    (hI : InvDH hE dg) : ∀ g ∈ dg.nodes, ¬ g.ForbiddenExp sig := by
  intro g hg hf
  have hd : g.ref.isDExp = true := by rw [hf.1]; rfl
  obtain ⟨-, -, -, -, -, -, hnf⟩ := hI.dexp g hg hd
  exact hnf hf

/-! ## The rules of the other nodes are factor-restricted -/

/-- A rule each of whose conclusions' arguments is an argument of a premise is
    factor-restricted. -/
theorem factorRestricted_of_copy {sig : Signature} {r : Semantics.Rule}
    (h : ∀ fa ∈ r.conclusions, ∀ t ∈ fa.args, ∃ fa' ∈ r.premises, t ∈ fa'.args) :
    r.FactorRestricted FN PN sig := by
  intro θ _ fa hfa t ht z hz
  obtain ⟨fa', hfa', ht'⟩ := h fa hfa t ht
  exact ⟨fa', hfa', t, ht', hz⟩

theorem freshRule_factorRestricted {sig : Signature} :
    Semantics.freshRule.FactorRestricted FN PN sig := by
  intro θ hθ fa hfa t ht z hz
  simp only [Semantics.freshRule, List.mem_singleton] at hfa
  subst hfa
  simp only [List.mem_singleton] at ht
  subst ht
  obtain ⟨n, hn⟩ := hθ ⟨"x", .fresh⟩
  rw [Term.inst_var, hn, afactors_fresh] at hz
  cases hz

/-- The destruction rules of an equation are destruction rules. -/
theorem destrRulesAt_destr (sig : Signature) (r : TheoryTerm) :
    ∀ (pos : List Nat) (uprems : List TheoryTerm) (t : TheoryTerm) (pd : String) (fs : List String),
      ∀ d ∈ destrRulesAt sig r uprems t pos pd fs, ∃ nm, d.ref = .destr nm := by
  intro pos
  induction pos with
  | nil => intro uprems t pd fs d hd; simp [destrRulesAt] at hd
  | cons i p ih =>
    intro uprems t pd fs d hd
    cases t with
    | app f as =>
      simp only [destrRulesAt] at hd
      split at hd
      · cases hd
      split at hd
      · cases hd
      rcases List.mem_append.1 hd with h | h
      · split at h
        · rw [List.mem_singleton.1 h]; exact ⟨_, rfl⟩
        · cases h
      · exact ih _ _ _ _ d h
    | var _ => simp [destrRulesAt] at hd
    | pub _ => simp [destrRulesAt] at hd
    | fresh _ => simp [destrRulesAt] at hd

/-- The attacker's rules that are no attacker rules (`AttRef`) are `isend` and `irecv`. -/
theorem ndRules_other {sig : Signature} {r : NRule} (hr : r ∈ ndRules sig) (hatt : ¬ AttRef r.ref) :
    r = isendRule ∨ r = irecvRule := by
  unfold ndRules at hr
  simp only [List.mem_append] at hr
  rcases hr with ((hr | (hr | hr)) | hr) | hr
  · simp only [specialRules, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact absurd trivial hatt
    · exact absurd trivial hatt
    · exact absurd trivial hatt
    · exact .inl rfl
    · exact .inr rfl
  · obtain ⟨f, _, rfl⟩ := List.mem_map.1 hr
    exact absurd trivial hatt
  · split at hr
    · obtain rfl := List.mem_singleton.mp hr
      exact absurd trivial hatt
    · cases hr
  · obtain ⟨e, _, hd⟩ := List.mem_flatMap.1 hr
    unfold destrRules at hd
    dsimp only at hd
    split at hd
    · split at hd
      · cases hd
      · obtain ⟨pos, _, hd⟩ := List.mem_flatMap.1 hd
        obtain ⟨nm, hnm⟩ := destrRulesAt_destr sig _ pos [] _ "" [] r hd
        rw [hnm] at hatt; exact absurd trivial hatt
    · cases hd
  · unfold elemRules at hr
    simp only [List.mem_append, List.mem_filterMap] at hr
    rcases hr with hr | ⟨s, _, hs⟩
    · split at hr
      · rw [List.mem_singleton.1 hr] at hatt; exact absurd trivial hatt
      · cases hr
    · obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact absurd trivial hatt

/-- **The rules of the nodes other than the attacker's are factor-restricted**: the protocol's
    rules (the variants `V`), Fresh, `isend` and `irecv`. -/
theorem factorRestricted_of_other {T : Theory} {V : List Semantics.Rule} (hfac : factorRestricted V T.sig.bp = true)
    {r : NRule} (hr : r ∈ dgRules NDSpec.dh (T.withRules V)) (hatt : ¬ AttRef r.ref) :
    r.rule.FactorRestricted FN PN T.sig := by
  unfold dgRules at hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (hr | rfl) | hr
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact factorRestricted_sound hfac r0 hr0
  · exact freshRule_factorRestricted
  · rw [NDSpec.dh_rules] at hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases ndRules_other hr hatt with rfl | rfl
      · exact factorRestricted_of_copy (by
          simp [isendRule, inFact, kuFact])
      · exact factorRestricted_of_copy (by
          simp [irecvRule, outFact, kdFact])
    rcases List.mem_append.1 hr with hr | hr
    · unfold dhRules at hr
      split at hr
      · have hd := (List.mem_filter.1 hr).2
        unfold NRule.isDestr at hd
        split at hd
        · rename_i nm h; rw [h] at hatt; exact absurd trivial hatt
        · cases hd
      · cases hr
    · rcases BP.mem_rules hr with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact absurd trivial hatt

/-! ## The other nodes keep the invariant -/

theorem not_isDExp_of_not_att {r : RuleRef} (h : ¬ AttRef r) : r.isDExp = false := by
  cases r <;> first | rfl | exact absurd trivial h

/-- **The nodes of the protocol, Fresh, `isend` and `irecv` keep `InvDH`**, for factor-restricted
    variants and a signature where `exp` is neither AC nor commutative and the inverse is not
    AC. -/
theorem invDH_other {T : Theory} {V : List Semantics.Rule} (hE : EqFacts FN PN T.sig)
    (hfac : factorRestricted V T.sig.bp = true)
    (hexp : ∀ f ∈ hiddenScalars T.sig.bp, f ∉ (sigSyms T.sig).ac ∧ f ∉ (sigSyms T.sig).c)
    (hinv : "inv" ∉ (sigSyms T.sig).ac) :
    KeptByOther NDSpec.dh (T.withRules V) (InvDH hE) := by
  intro dg pool g src hi hI ok hatt _ _ _
  have hnd : g.ref.isDExp = false := not_isDExp_of_not_att hatt
  have hsrc : ∀ (v : Nat) (c : Nat × Nat), src[v]? = some c → c.1 < dg.nodes.length := by
    intro v c h
    have hv : v < g.premises.length := by rw [← ok.len]; exact (List.getElem?_eq_some_iff.1 h).1
    have := ok.srcFact v c h
    rw [List.getElem?_eq_getElem hv] at this
    exact conc_lt this
  have hpb : g.ref.isDBP = false := by
    cases h : g.ref <;> first | rfl | exact absurd (h ▸ hatt) (by simp [AttRef])
  refine hI.add (fun e he => ?_) hsrc (fun h => by rw [hnd] at h; cases h) ?_
    (fun h => by rw [hnd] at h; cases h) (.inl hpb) (not_forbiddenBP hnd hpb)
  · obtain ⟨_, f, hc, hp⟩ := hi.normal.dg1 e he
    exact ⟨conc_lt hc, prem_lt hp⟩
  · obtain ⟨r, hr, θ, hθ, rfl⟩ := ok.inst
    have hatt' : ¬ AttRef r.ref := hatt
    have hFR := factorRestricted_of_other (FN := FN) (PN := PN) hfac hr hatt'
    intro fa hfa m hm z hz
    obtain ⟨fa0, hfa0, rfl⟩ := List.mem_map.1 hfa
    obtain ⟨fa', hfa', m', hm', hz'⟩ := hFR.instC hexp hinv hθ fa0 hfa0 m hm z hz
    have hmem : fa'.instC (sigSyms T.sig) θ ∈ (r.instC (sigSyms T.sig) θ).premises :=
      List.mem_map_of_mem hfa'
    obtain ⟨v, hv, hve⟩ := List.getElem_of_mem hmem
    have hvs : v < src.length := by rw [ok.len]; exact hv
    have hsv : src[v]? = some src[v] := List.getElem?_eq_getElem hvs
    have hc : dg.conc src[v] = (r.instC (sigSyms T.sig) θ).premises[v]? := ok.srcFact v _ hsv
    rw [List.getElem?_eq_getElem hv, hve] at hc
    exact (hI.avail _ _ hc m' hm' z hz').add

/-! ## The symbols of the fragment -/

/-- A Diffie-Hellman symbol is no AC symbol of a signature of the fragment. -/
theorem GraphDH.not_ac {sig : Signature} (hD : GraphDH sig) {f : FunctionSymbolName}
    (hf : f ∈ Signature.dhSyms) (hm : f ≠ "mult") : f ∉ (sigSyms sig).ac := by
  intro h
  simp only [sigSyms, acNames, List.mem_append, List.mem_map] at h
  rcases h with (((h | h) | h) | h) | ⟨s, hs, rfl⟩
  · split at h
    · simp only [List.mem_singleton] at h; subst h; simp [Signature.dhSyms] at hf
    · cases h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; simp [Signature.dhSyms] at hf
    · cases h
  · split at h
    · exact hm (List.mem_singleton.1 h)
    · cases h
  · split at h
    · simp only [List.mem_singleton] at h; subst h; simp [Signature.dhSyms] at hf
    · cases h
  · exact hD.acAvoid s hs (List.mem_append_left _ hf)

/-- A Diffie-Hellman symbol is not commutative only. -/
theorem not_c_of_dhSyms {sig : Signature} {f : FunctionSymbolName}
    (hf : f ∈ Signature.dhSyms) : f ∉ (sigSyms sig).c := by
  intro h
  simp only [sigSyms, cNames] at h
  split at h
  · simp only [List.mem_singleton] at h; subst h; simp [Signature.dhSyms] at hf
  · cases h

theorem GraphDH.exp_free {sig : Signature} (hD : GraphDH sig) :
    "exp" ∉ (sigSyms sig).ac ∧ "exp" ∉ (sigSyms sig).c :=
  ⟨hD.not_ac (by simp [Signature.dhSyms]) (by decide), not_c_of_dhSyms (by simp [Signature.dhSyms])⟩

theorem GraphDH.scalar_free {sig : Signature} (hD : GraphDH sig) :
    ∀ f ∈ hiddenScalars sig.bp, f ∉ (sigSyms sig).ac ∧ f ∉ (sigSyms sig).c := by
  intro f hf
  by_cases hf' : f = "exp"
  · subst f; exact hD.exp_free
  · have hbp : sig.bp = true := by
      cases h : sig.bp <;> simp [hiddenScalars,h,hf'] at hf ⊢
    simp [hiddenScalars,hbp,hf'] at hf
    subst f
    have hp : ∀ s ∈ sig.ac, s.name ≠ "pmult" :=
      fun s hs eq => hD.acAvoid s hs (by rw [eq]; simp [active,hbp])
    constructor
    · simpa [sigSyms, acNames] using hp
    · simp [sigSyms, cNames]

theorem GraphDH.inv_not_ac {sig : Signature} (hD : GraphDH sig) : "inv" ∉ (sigSyms sig).ac :=
  hD.not_ac (by simp [Signature.dhSyms]) (by decide)

/-- `invDH_other` for a signature of the fragment. -/
theorem GraphDH.keptByOther {T : Theory} {V : List Semantics.Rule} (hD : GraphDH T.sig)
    (hE : EqFacts FN PN T.sig) (hfac : factorRestricted V T.sig.bp = true) :
    KeptByOther NDSpec.dh (T.withRules V) (InvDH hE) :=
  invDH_other hE hfac hD.scalar_free hD.inv_not_ac

end Tamarin.Cert.DH
