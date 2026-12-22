/-
  Coverage of scalar cancellation rows for bilinear pairing. Invoke the DH
  coverage theorem at base one. Projection forgets this base and recovers
  exactly the two scalars and their product (or total cancellation).
-/
import TamarinCertCore.BP.Normal
import TamarinCertCore.DH.Cover

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Tamarin.Cert.BP
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH Tamarin.Cert.NormalForm

def Scalars.fresh (t : Scalars) : Bool :=
  (t.left.vars ++ t.right.vars ++ t.out.toList.flatMap Term.vars).all fun w => w != P && w != Q

/- The projected scalar rows have fresh point variables. -/
set_option maxRecDepth 100000 in
theorem scalarRows_fresh : scalarRows.all Scalars.fresh = true := by decide +kernel

/-- Check the projection against the row's base, both inputs and its conclusion. -/
def projectionOk (r : NRule) : Bool :=
  match scalarsOf r, r.rule.premises with
  | some t, [⟨_, _, [.app _ [x, _]]⟩, _] =>
    decide (r.rule.premises = [kd (ex x t.left), ku t.right]) &&
    decide (r.rule.conclusions = [kd (match t.out with | none => x | some u => ex x u)])
  | _, _ => false

set_option maxRecDepth 100000 in
theorem projection_ok : (dhTable.filter NRule.isDestr).all
    (fun r => r.ref != .destr "_exp" || projectionOk r) = true := by decide +kernel

theorem projection {r : NRule} (hr : r ∈ dhTable.filter NRule.isDestr) (href : r.ref = .destr "_exp") :
    ∃ t ∈ scalarRows, ∃ x, r.rule.premises = [kd (ex x t.left), ku t.right] ∧
      r.rule.conclusions = [kd (match t.out with | none => x | some u => ex x u)] := by
  have hl := List.all_eq_true.1 projection_ok r hr
  simp only [href, bne_self_eq_false, Bool.false_or] at hl
  unfold projectionOk at hl
  split at hl
  · rename_i t _ _ _ x _ _ ht _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨t, List.mem_filterMap.2 ⟨r, (List.mem_filter.1 hr).1, ht⟩, x, hl⟩
  · cases hl

variable {sig : Signature} {F Pn : Type} [PubConst Pn] [DecidableEq F] [DecidableEq Pn]

def bindPQ (θ : GSubst F Pn) (p q : Msg F Pn) : GSubst F Pn :=
  fun x => if x = P then p else if x = Q then q else θ x

theorem bindPQ_respects {θ : GSubst F Pn} (hθ : θ.RespectsSorts sig) {p q : Msg F Pn}
    (hp : p.Built sig) (hq : q.Built sig) : (bindPQ θ p q).RespectsSorts sig := by
  intro x
  unfold bindPQ
  split
  · rename_i h; subst h; exact hp
  · split
    · rename_i h; subst h; exact hq
    · exact hθ x

theorem bindPQ_terms {a b : TheoryTerm} {c : Option TheoryTerm}
    (ht : Scalars.mk a b c ∈ scalarRows) (θ : GSubst F Pn) (p q : Msg F Pn) :
    a.inst (bindPQ θ p q) = a.inst θ ∧ b.inst (bindPQ θ p q) = b.inst θ ∧
      ∀ u ∈ c, u.inst (bindPQ θ p q) = u.inst θ := by
  have hf := List.all_eq_true.1 scalarRows_fresh _ ht
  simp only [Scalars.fresh, List.all_eq_true, List.mem_append, List.mem_flatMap,
    Option.mem_toList, Bool.and_eq_true, bne_iff_ne] at hf
  have ht' : ∀ x, (x ∈ a.vars ∨ x ∈ b.vars) ∨ (∃ u ∈ c, x ∈ u.vars) → bindPQ θ p q x = θ x :=
    fun x hx => by simp [bindPQ, (hf x hx).1, (hf x hx).2]
  exact ⟨Term.inst_congr_vars _ (fun x hx => ht' x (.inl (.inl hx))),
    Term.inst_congr_vars _ (fun x hx => ht' x (.inl (.inr hx))),
    fun u hu => Term.inst_congr_vars _ (fun x hx => ht' x (.inr ⟨u, hu, hx⟩))⟩

variable (h : Sig sig) (hE : EqFacts F Pn sig)
include h

theorem base_one {s : Msg F Pn} (hs : NFm sig s) (hs1 : s ≠ oneM) :
    NFm sig (powM oneM s) := by
  have ho : NFm sig (oneM : Msg F Pn) :=
    ⟨.app _ _ h.one (by simp), irrM_one h.toGraphDH,
      by rw [oneM, cn_app_free h.one_free.1 h.one_free.2]; rfl⟩
  refine ⟨.app _ _ (hasSym_of_canApply h.fields.2.2.2.2)
    (forall_mem_pair ⟨ho.1, hs.1⟩), (irrM_exp_iff h.toGraphDH _ _ ho hs).2
    ⟨by simp [oneM], by simp [oneM, BuiltinConstant.dhNeutral], hs1⟩, ?_⟩
  simp [powM, cn_app_free h.exp_free.1 h.exp_free.2, ho.2.2, hs.2.2]

/-- Every pair of non-unit normal scalars is covered with the precise
    result of cancellation. The substitution already binds the base points. -/
theorem scalars_cover {θ0 : GSubst F Pn} (h0 : θ0.RespectsSorts sig)
    {s t p q : Msg F Pn} (hs : NFm sig s) (ht : NFm sig t)
    (hs1 : s ≠ oneM) (ht1 : t ≠ oneM) (hp : p.Built sig) (hq : q.Built sig) :
    ∃ a b c, Scalars.mk a b c ∈ scalarRows ∧ ∃ θ : GSubst F Pn, θ.RespectsSorts sig ∧
      θ P = p ∧ θ Q = q ∧ cn (sigSyms sig) (a.inst θ) = s ∧ cn (sigSyms sig) (b.inst θ) = t ∧
      (match c with
      | none => nfc hE (mulM s t) = oneM
      | some u => nfc hE (mulM s t) ≠ oneM ∧ cn (sigSyms sig) (u.inst θ) = nfc hE (mulM s t)) := by
  have ho : NFm sig (oneM : Msg F Pn) :=
    ⟨.app _ _ h.one (by simp), irrM_one h.toGraphDH,
      by rw [oneM, cn_app_free h.one_free.1 h.one_free.2]; rfl⟩
  obtain ⟨r, hr, θ, hθ, heq⟩ := coverFact h.toGraphDH hE h0 oneM s t (base_one h hs hs1) ht ht1
  have hpow : nfc hE (powM (powM oneM s) t) =
      if nfc hE (mulM s t) = oneM then oneM else powM oneM (nfc hE (mulM s t)) := by
    rw [nfc_congr hE ((eqS_pow h.toGraphDH oneM s t).trans
      (eqE_bin "exp" (.refl _) (nfc_eqE hE _)))]
    exact nfc_power h hE (nfm_mul h hE hs ht) ho (by simp [oneM])
      (by simp [oneM, BuiltinConstant.dhNeutral])
  simp only [dhRules, h.dh, ↓reduceIte] at hr
  obtain ⟨⟨a,b,c⟩, hrow, x, hprem, hconc⟩ := projection hr (congrArg GInst.ref heq)
  have hpre := congrArg GInst.premises heq
  have hcon := congrArg GInst.conclusions heq
  simp only [NRule.instC, hprem, hconc, List.map_cons, List.map_nil, kd, ku, kdFact, kuFact,
    dexpNode, Fact.instC, ex, Term.inst_app, cn_app_free h.exp_free.1 h.exp_free.2, List.cons.injEq,
    Fact.mk.injEq, Term.app.injEq, and_true, true_and] at hpre hcon
  obtain ⟨ha,hb,hc⟩ := bindPQ_terms hrow θ p q
  refine ⟨a, b, c, hrow, bindPQ θ p q, bindPQ_respects hθ hp hq, by simp [bindPQ],
    by simp [bindPQ, P, Q], by rw [ha]; exact hpre.1.2, by rw [hb]; exact hpre.2, ?_⟩
  rw [hpow] at hcon
  cases c with
  | none =>
    change cn (sigSyms sig) (x.inst θ) = _ at hcon
    rw [hpre.1.1] at hcon
    split at hcon
    · assumption
    · simp [powM, oneM] at hcon
  | some u =>
    simp only [Term.inst_app, cn_app_free h.exp_free.1 h.exp_free.2, List.map_cons, List.map_nil,
      hpre.1.1] at hcon
    split at hcon
    · simp [oneM] at hcon
    · simp only [powM, Term.app.injEq, List.cons.injEq, and_true, true_and] at hcon
      exact ⟨by assumption, by rw [hc u (by simp)]; exact hcon⟩


/-! ## Pairing rows up to symmetry -/

/-- For each projected d_exp row, the matching d_em representative,
    whether to exchange its inputs and the renaming of its scalar variables.
    The kernel checks every correspondence below. -/
def representatives : List (Nat × Bool × List (Nat × Nat)) :=
  [
    (0,true,[]), (1,false,[]), (1,true,[]),
    (2,true,[]), (3,false,[]), (4,false,[]),
    (5,false,[]), (3,true,[(3,2)]), (5,true,[(3,4)]),
    (4,true,[(3,2)]), (6,false,[]), (6,true,[(3,2)]),
    (7,false,[]), (8,false,[]), (9,false,[(2,3),(3,5),(5,2)]),
    (8,true,[(2,3),(3,5),(5,2)]), (9,true,[]), (7,true,[(3,2)]),
    (10,true,[]), (11,false,[]), (12,false,[(2,5),(3,2),(5,3)]),
    (12,true,[]), (13,false,[]), (13,true,[(3,2),(4,3)]),
    (14,false,[]), (14,true,[(2,4),(3,2),(5,3)]), (15,false,[(2,6),(3,2),(5,3),(6,4)]),
    (15,true,[]), (16,false,[]), (16,true,[(2,3),(3,4)]),
    (17,true,[]), (18,false,[]), (18,true,[(3,2),(4,3)]),
    (19,false,[]), (19,true,[(2,4),(3,6),(4,2),(6,3)]), (20,true,[]),
    (20,false,[(3,2),(4,3)]), (21,true,[]), (21,false,[(2,4),(3,6),(4,7),(6,2),(7,3)]),
    (22,true,[]), (23,false,[]), (23,true,[(2,3),(3,4),(4,5)]),
    (24,false,[(2,5),(3,7),(4,2),(6,3),(7,4)]), (24,true,[]), (25,true,[])]
/-- The two point arguments are exchanged along with their scalars. -/
def scalarRen (rev : Bool) (ns : List (Nat × Nat)) : Subst :=
  (P, .var (if rev then Q else P)) :: (Q, .var (if rev then P else Q)) ::
    ns.map fun (x,y) => (vv x,v y)

def compares (σ : Subst) (u t : Scalars) : Bool :=
  Term.eqv S0 (substT σ u.left) t.left &&
  Term.eqv S0 (substT σ u.right) t.right &&
  match u.out, t.out with
  | none, none => true
  | some a, some b => Term.eqv S0 (substT σ a) b
  | _, _ => false

def checkRepresentative (t : Scalars) (i : Nat) : Bool := Id.run do
  let some (j,rev,ns) := representatives[i]? | return false
  let some u := pairRows[j]? | return false
  return compares (scalarRen rev ns) u (t.orient rev)

omit h

set_option maxRecDepth 100000 in
theorem representatives_ok : scalarRows.zipIdx.all
    (fun (t,i) => checkRepresentative t i) = true := by decide +kernel

theorem representative {t : Scalars} (ht : t ∈ scalarRows) :
    ∃ u ∈ pairRows, ∃ rev ns, compares (scalarRen rev ns) u (t.orient rev) = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
  have h := List.all_eq_true.1 representatives_ok (t,i) (by
    obtain ⟨hle, he⟩ := List.getElem?_eq_some_iff.1 hi
    exact List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zipIdx, hi]⟩)
  simp only [checkRepresentative, Id.run, pure] at h
  split at h
  · rename_i j rev ns _
    split at h
    · rename_i u hu
      exact ⟨u, List.mem_of_getElem? hu, rev, ns, h⟩
    · cases h
  · cases h

theorem renaming_respects {θ : GSubst F Pn} (hθ : θ.RespectsSorts sig)
    (rev : Bool) (ns : List (Nat × Nat)) :
    GSubst.RespectsSorts (fun x => ((scalarRen rev ns).app x).inst θ) sig := by
  intro x
  change InDomain sig x.sort (((scalarRen rev ns).app x).inst θ)
  unfold Subst.app
  split
  · rename_i b hb
    have hmem := List.mem_of_find?_eq_some hb
    have hx : b.1 = x := by simpa using List.find?_some hb
    rw [← hx]
    simp only [scalarRen, List.mem_cons, List.mem_map] at hmem
    rcases hmem with rfl | rfl | ⟨⟨y,z⟩,-,rfl⟩
    · cases rev
      · exact hθ P
      · exact hθ Q
    · cases rev
      · exact hθ Q
      · exact hθ P
    · exact hθ (vv z)
  · exact hθ x

/-- The two point values, scalars, and product represented by a row. -/
def Realises (sig : Signature) (u : Scalars) (θ : GSubst F Pn) (s t p q r : Msg F Pn) : Prop :=
  θ P = p ∧ θ Q = q ∧
  cn (sigSyms sig) (u.left.inst θ) = s ∧ cn (sigSyms sig) (u.right.inst θ) = t ∧
  match u.out with
  | none => r = oneM
  | some a => r ≠ oneM ∧ cn (sigSyms sig) (a.inst θ) = r

def PairCover (sig : Signature) (s t p q r : Msg F Pn) : Prop :=
  ∃ u ∈ pairRows, ∃ θ : GSubst F Pn, θ.RespectsSorts sig ∧ Realises sig u θ s t p q r

include h
theorem pair_cover {u : Scalars} (hu : u ∈ scalarRows) {θ : GSubst F Pn}
    (hθ : θ.RespectsSorts sig) {s t p q r : Msg F Pn} (hm : Realises sig u θ s t p q r) :
    PairCover sig s t p q r ∨ PairCover sig t s q p r := by
  obtain ⟨v, hv, rev, ns, hc⟩ := representative hu
  let σ := scalarRen rev ns
  let ρ : GSubst F Pn := fun x => (σ.app x).inst θ
  have shift : ∀ a b, Term.eqv S0 (substT σ a) b = true →
      cn (sigSyms sig) (a.inst ρ) = cn (sigSyms sig) (b.inst θ) := by
    intro a b he
    unfold ρ
    rw [← substT_inst]
    exact cn_eq_of_eqE (sigAxioms sig) (eqv_S0 h.toGraphDH he θ)
  obtain ⟨hP,hQ,hs,ht,hr⟩ := hm
  simp only [compares, Bool.and_eq_true] at hc
  obtain ⟨⟨ha,hb⟩,hprod⟩ := hc
  have hresult : match v.out with
      | none => r = oneM
      | some a => r ≠ oneM ∧ cn (sigSyms sig) (a.inst ρ) = r := by
    have hout : (u.orient rev).out = u.out := by cases rev <;> rfl
    rw [hout] at hprod
    cases hvv : v.out <;> cases huu : u.out <;> simp only [hvv,huu] at hprod hr ⊢
    · exact hr
    · cases hprod
    · cases hprod
    · exact ⟨hr.1, (shift _ _ hprod).trans hr.2⟩
  cases rev
  · left
    exact ⟨v,hv,ρ,renaming_respects hθ _ _,hP,hQ,(shift _ _ ha).trans hs,(shift _ _ hb).trans ht,hresult⟩
  · right
    exact ⟨v,hv,ρ,renaming_respects hθ _ _,hQ,hP,(shift _ _ ha).trans ht,(shift _ _ hb).trans hs,hresult⟩

end Tamarin.Cert.BP
