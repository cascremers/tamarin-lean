import TamarinCertCore.Redundant
import TamarinCertCore.GraphWitness

/-! A public construction recipe determines every action of a normal graph.
The witnesses are untrusted. Each KU must be new modulo the axioms, with
all constructor obligations discharged by strictly earlier nodes. -/
namespace Tamarin.Cert.NormalForm.Replay
open Tamarin.Semantics
set_option autoImplicit false

structure Event where
  isSend : Bool
  term : TheoryTerm

def Event.ku (t : TheoryTerm) : Event := ⟨false, t⟩
def Event.send (t : TheoryTerm) : Event := ⟨true, t⟩

def val (t : TheoryTerm) : Msg FV PV := t.inst (atomVal 0)
noncomputable def canon (sig : Signature) (t : TheoryTerm) := cn (sigSyms sig) (val t)
def good (sig : Signature) (t : TheoryTerm) := t.vars.isEmpty && termOk sig t
def apart (U : Unifier) (a b : TheoryTerm) :=
  match U.run (Thunk.mk fun _ => []) [(a, b)] with
  | some [] => true
  | _ => false

variable {sig : Signature} {U : Unifier} {a b : TheoryTerm}
theorem ground {θ : GSubst FV PV} (h : good sig a) : a.inst θ = val a := by
  apply Term.inst_congr_vars
  intro x hx
  simp [good] at h
  simp [h.1] at hx

theorem valid (hs : SigCertB sig) (he : EqFacts FV PV sig) (h : good sig a) :
    (val a).Built sig ∧ IrrM sig (val a) := by
  have ht := (Bool.and_eq_true_iff.mp h).2
  refine ⟨he.declaredBuilt _ (atomVal_respects 0) a (termOk_decl ht), ?_⟩
  rw [← ground (θ := fun _ => .pub ByteArray.empty) h]
  exact he.instNormal _ (fun _ => irrM_pub hs.toAlg.toRewriteRoots _) a (termOk_irr ht)

theorem same (h : Term.eqv (sigSyms sig) a b) : canon sig a = canon sig b :=
  cn_eq_of_eqE (sigAxioms sig) (Term.eqv_sound (sigAxioms sig) (atomVal 0) h)

theorem diff (hu : U.Sound FV PV sig) (h : apart U a b) : canon sig a ≠ canon sig b := by
  intro he
  unfold apart at h
  split at h <;> try contradiction
  rename_i hr
  obtain ⟨_, hh, _⟩ := hu [] [(a, b)] [] hr (atomVal 0) (atomVal_respects 0) (by
    rintro e he'
    simp at he'
    subst e
    exact (cn_eq_iff (sigAxioms sig)).mp he)
  contradiction

def known (sig : Signature) (past : List Event) (t : TheoryTerm) :=
  past.any fun e => !e.isSend && Term.eqv (sigSyms sig) e.term t

def predecessors (past : List Event) (f : FunctionSymbolName) (t : TheoryTerm) :=
  (acPredecessors f (val t)).all fun u =>
    past.any fun e => !e.isSend && decide ((unfoldAC f u).Perm (unfoldAC f (val e.term)))

def step (sig : Signature) (U : Unifier) (past : List Event) (e : Event) :=
  good sig e.term &&
  if e.isSend then known sig past e.term else
    (past.all fun p => p.isSend || apart U p.term e.term) &&
    match e.term with
    | .pub _ => true
    | .app f ts => canApply sig f ts.length && ts.all (known sig past) &&
        (!((sigSyms sig).ac.contains f) || (ts.length == 2 && predecessors past f e.term))
    | _ => false

variable {T : Theory} {dg : DGraph FV PV} {past : List Event}
def Records (sig : Signature) (past : List Event) (dg : DGraph FV PV) :=
  ∀ m, HasKU dg m ↔ ∃ e ∈ past, e.isSend = false ∧ canon sig e.term = m

/-- A binary split can omit many operands. Delete one of them and use
    the normality of the earlier graph for the remaining split. -/
theorem parts (hi : AInvS T dg []) (hr : Records T.sig past dg)
    {f : FunctionSymbolName} (hf : f ∈ (sigSyms T.sig).ac)
    (hc : f ∈ NDSpec.std.ctorOnly T.sig) (hp : predecessors past f a)
    {x y : Msg FV PV} (he : Semantics.EqE T.sig.acEquations (canon T.sig a) (.app f [x, y])) :
    HasKU dg (cn (sigSyms T.sig) x) := by
  obtain ⟨l, r, hl, hr', perm, hx, _⟩ := split_flat (sigAxioms T.sig) hf (cn_idem (sigAxioms T.sig) _) he
  cases r with
  | nil => contradiction
  | cons z r =>
    have hm := perm.trans (unfoldAC_cn_perm hf (val a))
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (hm.subset (show z ∈ l ++ z :: r by simp))
    have len := hm.length_eq
    have pos := List.length_pos_iff.mpr hl
    simp only [List.length_append, List.length_cons, List.length_map] at len
    have pred : foldAC f ((unfoldAC f (val a)).erase w) ∈ acPredecessors f (val a) := by
      rw [acPredecessors, ite_eq_right (by omega)]
      exact List.mem_map.mpr ⟨w, hw, rfl⟩
    obtain ⟨e, he', hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp _ pred)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hh
    have ne : (unfoldAC f (val a)).erase w ≠ [] := by
      have := List.length_erase_of_mem hw
      exact List.length_pos_iff.mp (by omega)
    rw [unfoldAC_foldAC ne (fun _ h => unfoldAC_notBin _ _ _ (List.mem_of_mem_erase h))] at hh
    have hk := (hr _).mpr ⟨e, he', hh.1, rfl⟩
    rw [hx]
    apply closed_of_kuCtor hi.normal hc hf hk hl (R := r)
    exact (List.perm_middle.symm.trans (hm.trans ((List.perm_cons_erase hw).map _))).cons_inv.trans
      ((hh.2.map _).trans (unfoldAC_cn_perm hf _).symm)

def action (sig : Signature) (e : Event) : GFact FV PV sig.equations :=
  ⟨if e.isSend then "K" else "KU", false, [(val e.term).cls sig.equations]⟩

def annotated (sig : Signature) (rows : List Event) : Trace FV PV sig.equations :=
  rows.map fun e f => f = action sig e

def Graph (T : Theory) (past : List Event) :=
  ∃ dg : DGraph FV PV, AInvS T dg [] ∧ Records T.sig past dg ∧
    dg.trace T.sig.equations = annotated T.sig past

theorem appendGraph {dg' : DGraph FV PV} {g : GInst FV PV} (e : Event)
    (hr : Records T.sig past dg) (ht : dg.trace T.sig.equations = annotated T.sig past)
    (hi : AInvS T dg' []) (hn : dg'.nodes = dg.nodes ++ [g])
    (ha : g.actions = [⟨if e.isSend then "K" else "KU", false, [canon T.sig e.term]⟩])
    (hc : g.conclusions = [⟨if e.isSend then "In" else "KU", !e.isSend, [canon T.sig e.term]⟩]) :
    Graph T (past ++ [e]) := by
  refine ⟨dg', hi, ?_, ?_⟩
  · intro m
    have mem (d : DGraph FV PV) : HasKU d m ↔ ∃ g ∈ d.nodes, g.conclusions = [⟨"KU", true, [m]⟩] := by
      constructor
      · rintro ⟨i, g, hg, h⟩
        exact ⟨g, List.mem_of_getElem? hg, h⟩
      · rintro ⟨g, hg, h⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
        exact ⟨i, g, hi, h⟩
    rw [mem, hn]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      ← mem, hc]
    rw [hr m]
    cases h : e.isSend <;> simp
  · unfold DGraph.trace at *
    unfold annotated at *
    simp only [hn, List.map_append, ht, List.map_cons, List.map_nil, ha, List.mem_singleton,
      Fact.cls, canon, cls_cn_sig, action]

/-- Add exactly one step, preserving the complete action list and KU index. -/
theorem extendGraph (hs : SigCertB T.sig) (he : EqFacts FV PV T.sig)
    (hu : U.Sound FV PV T.sig) (pair : pairingOk T.sig) (hg : Graph T past)
    (e : Event) (h : step T.sig U past e) : Graph T (past ++ [e]) := by
  obtain ⟨dg, hi, hr, ht⟩ := hg
  have hk : ∀ t, known T.sig past t → HasKU dg (canon T.sig t) := by
    intro t ht
    obtain ⟨e, hp, hw⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw
    exact (hr _).mpr ⟨e, hp, hw.1, same hw.2⟩
  have hb := StdBase.std (T := T) (FN := FV) (PN := PV) hs.toAlg.toRewriteRoots
  have h0 := atomVal_respects (sig := T.sig) (PN := PV) (0 : FV)
  obtain ⟨s, t⟩ := e
  cases s <;> simp only [step, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
  case true =>
    obtain ⟨i, hk'⟩ := hk t h.2
    have hir := (valid hs he h.1).2.congr (eqE_cn (sigAxioms T.sig) _)
    have ok := sendNodeOk (ND := .std) (T := T) h0 (hi.built i _ (.inl hk')) hir
      (cn_idem (sigAxioms T.sig) _) ⟨i, hk'⟩
    have ha := aInv_add_other hi.toAInv ok (by simp) (by simp) (by simp)
    exact appendGraph ⟨true, t⟩ hr ht
      ⟨ha, hi.shape.add (by simp), fun h => (hi.union h).add (by simp),
        hi.inv.add_other hi.normal ok (overwrite_other (by simp [AttRef]))⟩ rfl rfl rfl
  have hn : ¬ HasKU dg (canon T.sig t) := by
    intro hx
    obtain ⟨e, hm, hf, heq⟩ := (hr _).mp hx
    have hne := List.all_eq_true.mp h.2.1 e hm
    simp [hf] at hne
    exact diff hu hne heq
  have hir := (valid hs he h.1).2
  cases t <;> simp only [Bool.and_eq_true] at h
  case fresh n => cases n
  case var => exact False.elim (Bool.false_ne_true h.2.2)
  case pub s =>
    simp only [canon, val, Semantics.Term.inst_pub, cn_pub] at hn
    obtain ⟨_, hg, g, hg', ha, hc⟩ := add_public_node hb h0 hi (.inl ⟨_,rfl⟩) (cn_pub _ _) hn
    apply appendGraph ⟨false, .pub s⟩ hr ht hg.1 hg'
    · simpa [canon, val, Semantics.Term.inst_pub] using ha
    · simpa [canon, val, Semantics.Term.inst_pub] using hc
  case app f ts =>
    have ax := sigAxioms T.sig
    let ms := ts.map val
    let args := ms.map (cn (sigSyms T.sig))
    have hv : val (.app f ts) = .app f ms := Semantics.Term.inst_app _ _ _
    have heq : cn (sigSyms T.sig) (.app f args) = canon T.sig (.app f ts) := by
      unfold canon
      rw [hv, cn_app_cn ax]
    have ha : ∀ a ∈ args, HasKU dg a := by
      intro a ham
      obtain ⟨u, hu', rfl⟩ := List.mem_map.mp ham
      obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hu'
      exact hk t (List.all_eq_true.mp h.2.2.1.2 t ht')
    rw [hv] at hir
    have hia : IrrM T.sig (.app f args) :=
      hir.congr (eqE_app_congr f (cn (sigSyms T.sig)) [] ms (fun a _ => eqE_cn ax a))
    obtain ⟨_, hg, g, hg', ha', hc⟩ := add_constr_node hb h0 he hi
      (by simpa [args, ms] using h.2.2.1.1 : canApply T.sig f args.length)
      ha hia (by rw [heq]; exact hn) (by
        intro f' hf' as he'
        obtain ⟨rfl, hl⟩ := eqE_cn_root ax he'
        rcases ctorOnly_cases hf' with rfl | ⟨rfl, hm, _⟩
        · obtain ⟨hp1, hp2⟩ := pair_free hs.avoid pair
          have he'' := cn_eq_of_eqE ax he'
          rw [cn_idem ax, cn_app_free hp1 hp2, cn_app_free hp1 hp2] at he''
          intro a ham
          have hh := (Semantics.Term.app.inj he'').2
          have hmem := List.mem_map_of_mem (f := cn (sigSyms T.sig)) ham
          rw [← hh] at hmem
          obtain ⟨b, hb', heq'⟩ := List.mem_map.mp hmem
          rw [← heq']
          obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hb'
          rw [cn_idem ax]
          exact ha _ (List.mem_map_of_mem hu')
        · have hf := union_ac hm
          have hp := h.2.2.2
          simp [hf] at hp
          rw [heq] at he'
          have htwo : as.length = 2 := hl.trans (by simp [args, ms, hp.1])
          match as, htwo, he' with
          | [x, y], _, he' =>
            exact forall_mem_pair ⟨parts hi hr hf hf' hp.2 he',
              parts hi hr hf hf' hp.2 (.trans he' (ax.eqE_comm (.inl hf) _ _))⟩)
    rw [heq] at ha' hc
    exact appendGraph ⟨false, .app f ts⟩ hr ht hg.1 hg' ha' hc

end Tamarin.Cert.NormalForm.Replay
