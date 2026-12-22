import TamarinCertCore.StrictSubterm
import Init.Omega.LinearCombo
import Init.Omega.Constraint

/-! # Linear bounds on positive counters

Translate the numeric part of the current system to integer inequalities.
To justify a conclusion, refute its negation by eliminating coordinates.
Every derived bound is a consequence of the original ones. If elimination
leaves a problem undecided the checker cannot use that conclusion. -/

namespace Tamarin.Cert
open Tamarin.Semantics
variable {FN PN : Type} [PubConst PN] {ND : NDSpec}

/-- Recognize sums of ones and variables of the given sorts. -/
def numericFor (accept : MSort → Bool) : TheoryTerm → Bool
  | .var v => accept v.sort
  | .app f [] => f == BuiltinConstant.natOne
  | .app f [a,b] => f == BuiltinConstant.natPlus && numericFor accept a && numericFor accept b
  | _ => false

def numeric := numericFor (· == .nat)

/-- A comparison of canonical terms implies the semantic comparison when
both canonical values are normal representatives. -/
theorem Smaller.subterm {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s u : TheoryTerm} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (hs : normalTerm T Γ s) (hu : normalTerm T Γ u)
    (h : Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (u.inst θ.msg))) :
    Subterm T.sig (s.inst θ.msg) (u.inst θ.msg) := by
  obtain ⟨bs, ns⟩ := normalTerm_sound hM hfr hs
  obtain ⟨bu, nu⟩ := normalTerm_sound hM hfr hu
  exact ⟨_, _, ⟨bs, eqE_cn_sig T.sig _, ns.normal⟩, ⟨bu, eqE_cn_sig T.sig _, nu.normal⟩, h⟩

theorem Smaller.of_subterm {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s t : TheoryTerm} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (hc : Subterm T.sig (s.inst θ.msg) (t.inst θ.msg)) (hs : normalTerm T Γ s) (ht : normalTerm T Γ t) :
    Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (t.inst θ.msg)) := by
  obtain ⟨bs,ns⟩ := normalTerm_sound hM hfr hs
  obtain ⟨bt,nt⟩ := normalTerm_sound hM hfr ht
  obtain ⟨a,b,⟨ba,ea,na⟩,⟨bb,eb,nb⟩,x,y,hx,hy,sub⟩ := hc
  exact ⟨x,y,hx.trans (hfr.uniqueNF_eqs _ _ ba bs (irr_of_normal na) ns
    (ea.symm.trans (eqE_cn_sig T.sig _))),hy.trans (hfr.uniqueNF_eqs _ _ bb bt
    (irr_of_normal nb) nt (eb.symm.trans (eqE_cn_sig T.sig _))),sub⟩

theorem Smaller.of_known {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    {s t : TheoryTerm} (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig)
    (hc : knownSubterm T Γ s t) (hs : normalTerm T Γ s) (ht : normalTerm T Γ t) :
    Smaller T.sig (cn (sigSyms T.sig) (s.inst θ.msg)) (cn (sigSyms T.sig) (t.inst θ.msg)) :=
  Smaller.of_subterm hM hfr (knownSubterm_sound hM hfr hc) hs ht

namespace Counter
open Lean.Omega

private abbrev Row := Constraint × Coeffs
private def Holds (v : Coeffs) (r : Row) := r.1.sat' r.2 v

private def nonneg (p : LinearCombo) : Row :=
  normalize (⟨some (-p.const), none⟩, p.coeffs)

private theorem nonneg_sound {p : LinearCombo} {v : Coeffs} (h : 0 ≤ p.eval v) :
    Holds v (nonneg p) :=
  normalize_sat (Constraint.addInequality_sat h)

/-- Combine opposite bounds to cancel one coordinate. Normalize by the
gcd so integral bounds round inwards even when coefficients exceed one. -/
private def cancel (a b : Row) : Row :=
  let u := -Coeffs.get b.2 0
  let w := Coeffs.get a.2 0
  normalize (Constraint.combo u a.1 w b.1, Coeffs.combo u a.2 w b.2)

private theorem cancel_sound {v : Coeffs} {a b : Row}
    (ha : Holds v a) (hb : Holds v b) : Holds v (cancel a b) :=
  normalize_sat (combo_sat' _ _ _ _ _ _ _ ha hb)

/-- Bounds on the same linear combination compete only on their lower
limit. Keep the strongest before counting pairs for elimination. -/
private def keep (m : Std.HashMap Coeffs Constraint) (r : Row) :=
  if m[r.2]?.any fun c => c.isImpossible ||
      (!r.1.isImpossible && (r.1.lowerBound.all fun b => c.lowerBound.any (· ≥ b)))
  then m else m.insert r.2 r.1

private def strongest (rs : List Row) :=
  (rs.foldl keep ∅).toList.map Prod.swap

private theorem strongest_sound {v : Coeffs} {rs : List Row}
    (ok : ∀ r ∈ rs, Holds v r) : ∀ r ∈ strongest rs, Holds v r := by
  have go (m : Std.HashMap Coeffs Constraint) (hm : ∀ k c, m[k]? = some c → Holds v (c,k)) :
      ∀ k c, (rs.foldl keep m)[k]? = some c → Holds v (c,k) := by
    induction rs generalizing m with
    | nil => exact hm
    | cons r rs ih =>
      apply ih (fun a h => ok a (List.mem_cons_of_mem _ h))
      intro k c h
      unfold keep at h
      split at h
      · exact hm _ _ h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i he
        rw [← beq_iff_eq.mp he, ← Option.some.inj h]
        exact ok r (List.mem_cons_self ..)
      exact hm _ _ h
  intro r hr
  obtain ⟨⟨k,c⟩,h,rfl⟩ := List.mem_map.mp hr
  exact go ∅ (by simp) k c (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h)

/-- Eliminate the first coefficient, then drop that coordinate. Subsequent
passes can inspect heads without repeatedly traversing coefficient lists. -/
private def project (r : Row) : Option Row :=
  if Coeffs.get r.2 0 == 0 then some (r.1,r.2.tail) else none

private theorem project_sound {v : Coeffs} {a b : Row} (ha : Holds v a)
    (h : project a = some b) : Holds v.tail b := by
  rcases a with ⟨c, _ | ⟨x, xs⟩⟩ <;> cases v <;>
    simp [project, Coeffs.get, IntList.get, @eq_comm _ _ b] at h <;>
    simp_all [Holds, Constraint.sat', Coeffs.dot, IntList.dot_cons_cons]

private def extendBounds (limit : Nat) (rs : List Row) : List Row :=
  let lower := rs.filter fun r => Coeffs.get r.2 0 > 0
  let upper := rs.filter fun r => Coeffs.get r.2 0 < 0
  let remaining := rs.length - lower.length - upper.length
  -- Dropping consequences is safe. Avoid quadratic expansion on dense inputs.
  if remaining + lower.length * upper.length > limit then rs else
    rs ++ strongest ((lower.flatMap fun a => upper.map (cancel a)).filter
      (fun r => r.1 != Constraint.trivial))

private theorem extendBounds_sound {v : Coeffs} {rs : List Row} (limit : Nat)
    (ok : ∀ r ∈ rs, Holds v r) : ∀ r ∈ extendBounds limit rs, Holds v r := by
  intro r hr
  simp only [extendBounds] at hr
  split at hr
  · exact ok r hr
  rcases List.mem_append.mp hr with h | h
  · exact ok r h
  refine strongest_sound ?_ r h
  intro r h
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  exact cancel_sound (ok a (List.mem_filter.mp ha).1) (ok b (List.mem_filter.mp hb).1)

-- Keep the limit fixed across elimination rounds. This allows linear
-- growth in the initial problem size even on dense systems.
private def inconsistent (limit : Nat) : Nat → List Row → Bool
  | 0, rs => rs.any (·.1.isImpossible)
  | i+1, rs => rs.any (·.1.isImpossible) ||
      inconsistent limit i ((extendBounds limit rs).filterMap project)

private theorem inconsistent_sound {v : Coeffs} {rs : List Row} {limit n : Nat}
    (ok : ∀ r ∈ rs, Holds v r) (h : inconsistent limit n rs) : False := by
  induction n generalizing rs v with
  | zero =>
    obtain ⟨r,hr,bad⟩ := List.any_eq_true.mp h
    exact Constraint.not_sat'_of_isImpossible bad (ok r hr)
  | succ i ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨r,hr,bad⟩ := List.any_eq_true.mp h
      exact Constraint.not_sat'_of_isImpossible bad (ok r hr)
    refine ih (v := v.tail) ?_ h
    intro r hr
    obtain ⟨a,ha,e⟩ := List.mem_filterMap.mp hr
    exact project_sound (extendBounds_sound limit ok a ha) e

/- Natural messages are nonempty sums of ones. Index them by the number
of *additional* ones to avoid a zero message. This gives totality modulo
AC, so the negation of a < b yields the positive bound b < a + 1. -/
private def numeral : Nat → Msg FN PN
  | 0 => .app BuiltinConstant.natOne []
  | n+1 => .app BuiltinConstant.natPlus [numeral n, .app BuiltinConstant.natOne []]

omit [PubConst PN] in
private theorem numeral_add {sig : Signature} (hn : sig.nat = true) (m n : Nat) :
    Semantics.EqE sig.acEquations (.app BuiltinConstant.natPlus [numeral m, numeral n] : Msg FN PN)
      (numeral (m+n+1)) := by
  have hm : BuiltinConstant.natPlus ∈ (sigSyms sig).ac := by simp [sigSyms, acNames, hn]
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact ((sigAxioms sig).eqE_assoc hm _ _ _).trans (eqE_bin _ ih (.refl (numeral 0)))

omit [PubConst PN] in
private theorem toNumeral {sig : Signature} (hn : sig.nat = true)
    {a : Msg FN PN} (ha : a.IsNat) : ∃ n, Semantics.EqE sig.acEquations a (numeral n) := by
  induction ha with
  | one => exact ⟨0, .refl _⟩
  | plus _ _ ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn'⟩ := jh
    exact ⟨_,(eqE_bin _ hm hn').trans (numeral_add hn m n)⟩

omit [PubConst PN] in
private theorem numeral_lt {sig : Signature} (hn : sig.nat = true) {a b : Msg FN PN} {m n : Nat}
    (ha : Semantics.EqE sig.acEquations a (numeral m))
    (hb : Semantics.EqE sig.acEquations b (numeral n)) (lt : m < n) :
    Smaller sig (cn (sigSyms sig) a) (cn (sigSyms sig) b) := by
  have en := numeral_add (FN := FN) (PN := PN) hn m (n-m-1)
  rw [show m + (n-m-1) + 1 = n by omega] at en
  exact ⟨_,_,ha.symm.trans (eqE_cn (sigAxioms sig) _),
    en.trans (hb.symm.trans (eqE_cn (sigAxioms sig) _)), .arg (by simp)⟩

private def one : LinearCombo := {const := 1}

private def linear (xs : List Var) : TheoryTerm → Option LinearCombo
  | .var x => if x.sort = .nat ∧ x ∈ xs then some (.coordinate (xs.idxOf x) + one) else none
  | .app f [] => if f = BuiltinConstant.natOne then some one else none
  | .app f [a,b] => if f = BuiltinConstant.natPlus then
      return (← linear xs a) + (← linear xs b)
    else none
  | _ => none

private def Values (sig : Signature) (θ : Valuation FN PN) (ρ : Var → Nat) : Prop :=
  ∀ x : Var, x.sort = .nat → Semantics.EqE sig.acEquations (θ.msg x) (numeral (ρ x))

private def assignment (xs : List Var) (ρ : Var → Nat) : Coeffs := xs.map (fun x => (ρ x : Int))

omit [PubConst PN] in
private theorem values {sig : Signature} (hn : sig.nat = true) {θ : Valuation FN PN}
    (hs : θ.RespectsSorts sig) : ∃ ρ, Values sig θ ρ := by
  have h (x : Var) : ∃ n, x.sort = .nat →
      Semantics.EqE sig.acEquations (θ.msg x) (numeral n) := by
    by_cases hx : x.sort = .nat
    · obtain ⟨n,he⟩ := toNumeral hn (a := θ.msg x) (by simpa [hx,InDomain] using hs x)
      exact ⟨n, fun _ => he⟩
    exact ⟨0, fun he => False.elim (hx he)⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

private theorem linear_sound {sig : Signature} (hn : sig.nat = true) {θ : Valuation FN PN}
    {ρ : Var → Nat} (hv : Values sig θ ρ) {xs : List Var} {t : TheoryTerm}
    {p : LinearCombo} (h : linear xs t = some p) :
    ∃ n : Nat, p.eval (assignment xs ρ) = (n:Int) + 1 ∧
      Semantics.EqE sig.acEquations (t.inst θ.msg) (numeral n) := by
  induction t using Term.ind' generalizing p with
  | hconst => contradiction
  | hvar x =>
    simp [linear] at h
    obtain ⟨⟨hs,hx⟩,rfl⟩ := h
    refine ⟨ρ x,?_,hv x hs⟩
    have lt := List.idxOf_lt_length_iff.mpr hx
    rw [LinearCombo.add_eval,LinearCombo.coordinate_eval]
    simp [assignment,Coeffs.get,IntList.get,List.getElem?_map,List.getElem?_eq_getElem lt,
      List.getElem_idxOf lt,one,LinearCombo.eval]
  | happ f args ih =>
    match args with
    | [] =>
      simp [linear] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨0,rfl,.refl _⟩
    | [a,b] =>
      simp [linear, Option.bind_eq_some_iff] at h
      obtain ⟨rfl,x,hx,y,hy,rfl⟩ := h
      obtain ⟨m,hm,em⟩ := ih a (by simp) hx
      obtain ⟨n,hn',en⟩ := ih b (by simp) hy
      refine ⟨m+n+1,?_,?_⟩
      · rw [LinearCombo.add_eval,hm,hn']; omega
      · simp only [Term.inst_app, List.map_cons, List.map_nil]
        exact (eqE_bin _ em en).trans (numeral_add hn m n)
    | [_] | _::_::_::_ => contradiction

private theorem compare_linear {sig : Signature} (hn : sig.nat = true) {θ : Valuation FN PN}
    {ρ : Var → Nat} (hv : Values sig θ ρ) {xs : List Var} {s t : TheoryTerm}
    {p q : LinearCombo} (hp : linear xs s = some p) (hq : linear xs t = some q) :
    (Smaller sig (cn (sigSyms sig) (s.inst θ.msg)) (cn (sigSyms sig) (t.inst θ.msg)) ↔
      p.eval (assignment xs ρ) < q.eval (assignment xs ρ)) ∧
    (p.eval (assignment xs ρ) = q.eval (assignment xs ρ) →
      Semantics.EqE sig.acEquations (s.inst θ.msg) (t.inst θ.msg)) := by
  obtain ⟨m,hm,em⟩ := linear_sound hn hv hp
  obtain ⟨n,he,en⟩ := linear_sound hn hv hq
  rw [hm,he]
  refine ⟨⟨fun h => ?_,fun h => numeral_lt hn em en (by omega)⟩,fun h => ?_⟩
  · by_cases gt : n < m
    · exact False.elim (h.trans (numeral_lt hn en em gt)).irrefl
    by_cases eq : m = n
    · subst n
      rw [cn_eq_of_eqE (sigAxioms sig) (em.trans en.symm)] at h
      exact False.elim h.irrefl
    omega
  · have eq : m = n := by omega
    subst n
    exact em.trans en.symm

-- Equality rules out strict comparison in both directions. Reuse the
-- checks for negated comparisons, including normality of both terms.
private def comparisons : GF → List GF
  | .ato (.eq s t) =>
    if numeric s && numeric t then [gnotAtom (.subterm s t), gnotAtom (.subterm t s)] else []
  | g@(.ato (.subterm ..)) | g@(.guarded .all [] [.subterm ..] (.disj [])) => [g]
  | _ => []

private theorem comparisons_sound {T : Theory} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hfr : EqFacts FN PN T.sig) {g a : GF}
    (h : Sat T.sig (dg.trace T.sig.equations) θ g.toFormula) (ha : a ∈ comparisons g) :
    Sat T.sig (dg.trace T.sig.equations) θ a.toFormula := by
  unfold comparisons at ha
  split at ha
  · split at ha
    · simp only [GF.toFormula, GAtom.toFormula, Sat] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact (sat_gnotAtom _ θ _).2 (not_subterm_of_eq hfr h)
      · exact (sat_gnotAtom _ θ _).2 (not_subterm_of_eq hfr h.symm)
    · contradiction
  · simpa [List.mem_singleton.mp ha] using h
  · simpa [List.mem_singleton.mp ha] using h
  · contradiction

private def boundVars : GF → List Var
  | .ato (.eq s t) => if numeric s && numeric t then s.vars ++ t.vars else []
  | .ato (.subterm s t) | .guarded .all [] [.subterm s t] (.disj []) => s.vars ++ t.vars
  | _ => []

private def bound (T : Theory) (Γ : System) (xs : List Var) : GF → Option Row
  | .ato (.subterm s t) =>
    if normalTerm T Γ s && normalTerm T Γ t then
      return nonneg ((← linear xs t) - (← linear xs s) - one)
    else none
  | .guarded .all [] [.subterm s t] (.disj []) =>
    if normalTerm T Γ s && normalTerm T Γ t then
      return nonneg ((← linear xs s) - (← linear xs t))
    else none
  | _ => none

private theorem bound_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hn : T.sig.nat)
    {ρ : Var → Nat} (hv : Values T.sig θ ρ) {xs : List Var} {g : GF} {r : Row}
    (hg : Sat T.sig (dg.trace T.sig.equations) θ g.toFormula) (h : bound T Γ xs g = some r) : Holds (assignment xs ρ) r := by
  unfold bound at h
  split at h
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨⟨hs,ht⟩,q,hq,p,hp,rfl⟩ := h
    have lt := (compare_linear hn hv hp hq).1.mp
      (Smaller.of_subterm hM hfr (by simpa only [GF.toFormula,GAtom.toFormula,Sat] using hg) hs ht)
    apply nonneg_sound
    rw [LinearCombo.sub_eval, LinearCombo.sub_eval, show one.eval (assignment xs ρ) = 1 by rfl]
    omega
  · simp [Option.bind_eq_some_iff] at h
    obtain ⟨⟨hs,ht⟩,p,hp,q,hq,rfl⟩ := h
    have neg := (sat_gnotAtom _ θ _).1 hg
    have ge := mt (compare_linear hn hv hp hq).1.mpr fun lt => neg (lt.subterm hM hfr hs ht)
    apply nonneg_sound
    rw [LinearCombo.sub_eval]
    omega
  · contradiction

private def bounds (T : Theory) (Γ : System) (xs : List Var) : List Row :=
  strongest ((Γ.formulas.flatMap comparisons).filterMap (bound T Γ xs)) ++ (List.range xs.length).map fun i => nonneg (.coordinate i)

private theorem bounds_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (hn : T.sig.nat)
    {ρ : Var → Nat} (hv : Values T.sig θ ρ) {xs : List Var} :
    ∀ r ∈ bounds T Γ xs, Holds (assignment xs ρ) r := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · refine strongest_sound ?_ r h
    intro r h
    obtain ⟨g,hg,he⟩ := List.mem_filterMap.mp h
    obtain ⟨f,hf,hg⟩ := List.mem_flatMap.mp hg
    exact bound_sound hM hfr hn hv (comparisons_sound hfr (hM.holds.formulas _ hf) hg) he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  apply nonneg_sound
  simp [LinearCombo.coordinate_eval, assignment, Coeffs.get, IntList.get,
    List.getElem?_map, List.getElem?_eq_getElem (List.mem_range.mp hi)]

/-- The comparisons used by formula evaluation and the counter proof step. -/
inductive Comparison where
  | lt | ge | eq

-- Projecting a coordinate with a non-unit equality coefficient can
-- lose divisibility constraints. Prefer unit coefficients, then sparse
-- coordinates to avoid expanding shared bounds.
private def nonUnit (xs : List Var) (m : Std.HashSet String) : GF → Std.HashSet String
  | .ato (.eq s t) => Id.run do
    let some p := linear xs s | return m
    let some q := linear xs t | return m
    let cs := (nonneg (p - q)).2
    return (xs.zip cs).foldl (fun acc (x,c) =>
      if c.natAbs > 1 then acc.insert x.name else acc) m
  | _ => m

private def variables (Γ : System) (extra : List Var) : List Var :=
  let xs := (extra ++ Γ.formulas.flatMap boundVars).filter (·.sort == .nat)
  let counts := xs.foldl (fun (m : Std.HashMap String Nat) x =>
    m.insert x.name (m.getD x.name 0 + 1)) ∅
  let sorted := (counts.toList.mergeSort fun a b => a.2 ≤ b.2).map fun (name, _) => (⟨name, .nat⟩ : Var)
  let delayed := Γ.formulas.foldl (nonUnit sorted) ∅
  if delayed.isEmpty then sorted else
    let (late, early) := sorted.partition fun x => delayed.contains x.name
    early ++ late

def proves (T : Theory) (Γ : System) (c : Comparison) (s t : TheoryTerm) : Bool :=
  T.sig.nat && numeric s && numeric t &&
    let xs := variables Γ (s.vars ++ t.vars)
    (linear xs s).any fun p => (linear xs t).any fun q =>
      let rs := bounds T Γ xs
      let impossible := fun d => inconsistent (4 * rs.length + 1) xs.length (nonneg d :: rs)
      match c with
      | .lt => impossible (p - q)
      | .ge => impossible (q - p - one)
      | .eq => impossible (q - p - one) && impossible (p - q - one)

private theorem ruledOut {v : Coeffs} {rs : List Row} {limit n : Nat} {d : LinearCombo}
    (ok : ∀ r ∈ rs, Holds v r) (h : inconsistent limit n (nonneg d :: rs)) :
    d.eval v < 0 := by
  apply Classical.byContradiction
  intro hn
  refine inconsistent_sound (v := v) ?_ h
  intro r hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact nonneg_sound (by omega)
  exact ok r h

def Comparison.holds (sig : Signature) (s t : Msg FN PN) : Comparison → Prop
  | .lt => Smaller sig (cn (sigSyms sig) s) (cn (sigSyms sig) t)
  | .ge => ¬ Smaller sig (cn (sigSyms sig) s) (cn (sigSyms sig) t)
  | .eq => Semantics.EqE sig.acEquations s t

theorem proves_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s t : TheoryTerm} {c : Comparison}
    (h : proves T Γ c s t) : c.holds T.sig (s.inst θ.msg) (t.inst θ.msg) := by
  simp only [proves, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨⟨⟨hn,_⟩,_⟩,p,hp,q,hq,h⟩ := h
  obtain ⟨ρ,hv⟩ := values hn hM.sorts
  have ok := bounds_sound (xs := variables Γ (s.vars ++ t.vars)) hM hfr hn hv
  obtain ⟨lt,eq⟩ := compare_linear hn hv hp hq
  have e : one.eval (assignment (variables Γ (s.vars ++ t.vars)) ρ) = 1 := rfl
  cases c with
  | lt =>
    have hl := ruledOut ok h
    rw [LinearCombo.sub_eval] at hl
    exact lt.mpr (by omega)
  | ge =>
    have hl := ruledOut ok h
    rw [LinearCombo.sub_eval,LinearCombo.sub_eval,e] at hl
    exact mt lt.mp (by omega)
  | eq =>
    have hl := ruledOut ok (Bool.and_eq_true _ _ |>.mp h).1
    have hr := ruledOut ok (Bool.and_eq_true _ _ |>.mp h).2
    simp only [LinearCombo.sub_eval,e] at hl hr
    exact eq (by omega)

def contradiction (T : Theory) (Γ : System) : Bool :=
  T.sig.nat &&
    let xs := variables Γ []
    let rs := bounds T Γ xs
    inconsistent (4 * rs.length + 1) xs.length rs

theorem contradiction_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) (h : contradiction T Γ) : False := by
  obtain ⟨hn,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ρ,hv⟩ := values hn hM.sorts
  exact inconsistent_sound (bounds_sound hM hfr hn hv) h

end Counter

/-- A comparison in the store, a structural occurrence, or a numeric
consequence of the store. Comparing canonical representatives requires
both expressions to denote normal forms. -/
def provesSubterm (T : Theory) (Γ : System) (s t : TheoryTerm) : Bool :=
  knownSubterm T Γ s t ||
    (normalTerm T Γ s && normalTerm T Γ t && Counter.proves T Γ .lt s t)

theorem provesSubterm_sound {T : Theory} {Γ : System} {dg : DGraph FN PN} {θ : Valuation FN PN}
    (hM : Model ND T Γ dg θ) (hfr : EqFacts FN PN T.sig) {s t : TheoryTerm}
    (h : provesSubterm T Γ s t) : Subterm T.sig (s.inst θ.msg) (t.inst θ.msg) := by
  simp only [provesSubterm, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨hs,ht⟩,hc⟩
  · exact knownSubterm_sound hM hfr h
  exact Smaller.subterm hM hfr hs ht (Counter.proves_sound hM hfr hc)

/-- Close an inconsistent set of bounds or derive an equality required by the proof. -/
def counterStep (T : Theory) (goal : Option (TheoryTerm × TheoryTerm)) (Γ : System) :
    Option (List System) :=
  match goal with
  | none => if Counter.contradiction T Γ then some [] else none
  | some (s,t) =>
    if Counter.proves T Γ .eq s t then some [Γ.addFormulas [.ato (.eq s t)]] else none

theorem counterStep_complete {T : Theory} {goal : Option (TheoryTerm × TheoryTerm)}
    {Γ : System} {Γs : List System} (hfr : EqFacts FN PN T.sig)
    (h : counterStep T goal Γ = some Γs) : Complete FN PN ND T Γ Γs := by
  intro dg θ hM
  match goal with
  | none =>
    simp [counterStep] at h
    exact False.elim (Counter.contradiction_sound hM hfr h.1)
  | some (s,t) =>
    simp [counterStep] at h
    obtain ⟨he,rfl⟩ := h
    refine ⟨_, List.mem_singleton_self _, θ,
      { hM with holds := System.holds_addFormulas hM.holds ?_ }, rfl⟩
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    simp only [GF.toFormula, GAtom.toFormula, Sat]
    exact eqE_mono (acEquations_sub T.sig) (Counter.proves_sound hM hfr he)

end Tamarin.Cert
