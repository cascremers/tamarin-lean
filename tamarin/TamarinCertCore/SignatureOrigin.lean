import TamarinCertCore.FieldOrigin
import TamarinShared.ProtocolProofs.BranchingVerification
import TamarinShared.ProtocolProofs.TupleTags

/-! Find the possible sources of a verified signature. A field can be
tracked when every producer either introduces a signature there or gets
its message variables from visible fields in tracked premises. -/
namespace Tamarin.Cert.SignatureOrigin
open Tamarin.Semantics Exposure BranchingViews
open ConstructorOccurrence (Site SignatureGuard signingGuard)
set_option autoImplicit false

def skip (_ : Semantics.Rule) : Site → Bool
  | .variable v => v.sort != .msg
  | .application _ => false

private def sourced (views : FieldOrigin.Views) (cols : Columns) (r : Semantics.Rule) (t : TheoryTerm) :=
  let visible := (r.premises.flatMap (select cols)).flatMap (fields views (some "sign"))
  (needs views (some "sign") t).all fun s => match s with
    | .variable _ => skip r s || visible.contains s
    | .application _ => true

private def prune (views : FieldOrigin.Views) (rules : List Semantics.Rule) (cols : Columns) : Columns :=
  cols.map fun (name,indices) => (name, indices.filter fun i => rules.all fun r =>
    r.conclusions.all fun f => f.name != name || (f.args[i]?).all (sourced views cols r))

/-- Remove fields with unresolved input variables until the set stabilises.
The proof checks the actual sites independently of this inference. -/
def infer (views : FieldOrigin.Views) (rules : List Semantics.Rule) : Columns :=
  let rec loop (cols : Columns) : Nat → Columns
    | 0 => cols
    | n+1 =>
      let next := prune views rules cols
      if next == cols then cols else loop next n
  let cols := FieldOrigin.allColumns rules
  loop cols (cols.map (·.2.length)).sum

/-- Every residual variable must be accounted for before an origin can
be certified. This also checks proposed columns supplied by a caller. -/
def closed (candidates : List (Semantics.Rule × Site)) : Bool :=
  candidates.all fun entry => match entry.2 with
    | .application _ => true
    | .variable _ => false

variable {E : List Equation}

/-- Search corresponding positions of two messages, including the root.
Descend only when both sides expose a pair. -/
def anyField (p : TheoryTerm → TheoryTerm → Bool) : TheoryTerm → TheoryTerm → Bool
  | x@(.app "pair" [a,b]), y@(.app "pair" [c,d]) =>
    p x y || anyField p a c || anyField p b d
  | x,y => p x y

variable (fstEq : Semantics.Signature.pairing.rules[0] ∈ E)
         (sndEq : Semantics.Signature.pairing.rules[1] ∈ E)
         {σ ρ : GSubst FV PV} {x y : TheoryTerm}

include fstEq sndEq in
private theorem anyField_sound {p : TheoryTerm → TheoryTerm → Bool}
    (h : (x.inst σ).cls E = (y.inst ρ).cls E) (found : anyField p x y) :
    ∃ a b, p a b ∧ (a.inst σ).cls E = (b.inst ρ).cls E := by
  induction x, y using anyField.induct with
  | case1 a b c d ih₁ ih₂ =>
    rw [anyField, Bool.or_eq_true, Bool.or_eq_true] at found
    rcases found with (here | left) | right
    · exact ⟨_,_,here,h⟩
    · apply ih₁ _ left
      simp only [Term.inst_app,List.map_cons,List.map_nil] at h
      simpa only [TupleTags.left_pair fstEq] using
        congrArg (fun v => MsgE.applySym "fst" [v]) h
    · apply ih₂ _ right
      simp only [Term.inst_app,List.map_cons,List.map_nil] at h
      simpa only [TupleTags.right_pair sndEq] using
        congrArg (fun v => MsgE.applySym "snd" [v]) h
  | case2 =>
    rw [anyField] at found <;> first | assumption | exact ⟨_,_,found,h⟩

/-- Equality of signed messages transports to fields selected at a
common position. The caller need not supply tuple indices. -/
def projects (x y a b : TheoryTerm) := anyField (fun u v => a == u && b == v) x y

include fstEq sndEq in
theorem project_eq (h : (x.inst σ).cls E = (y.inst ρ).cls E)
    {a b : TheoryTerm} (found : projects x y a b) :
    (a.inst σ).cls E = (b.inst ρ).cls E := by
  obtain ⟨u,v,hp,eq⟩ := anyField_sound fstEq sndEq h found
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl,rfl⟩ := hp
  exact eq

private def conflict : TheoryTerm → TheoryTerm → Bool
  | .pub a, .pub b => a != b
  | _, _ => false

/-- No public labels disagree at a common position. -/
def compatible (x y : TheoryTerm) := !anyField conflict x y

def matchesBody (body : TheoryTerm) (site : Semantics.Rule × Site) : Bool :=
  match site.2 with
  | .application [m,_] => compatible m body
  | _ => false

include fstEq sndEq in
theorem compatible_of_eq
    (inj : ∀ a b : String, Msg.cls E (.pub a.toUTF8 : Msg FV PV) = Msg.cls E (.pub b.toUTF8) → a = b)
    (h : (x.inst σ).cls E = (y.inst ρ).cls E) : compatible x y := by
  cases found : anyField conflict x y
  · simp [compatible, found]
  exfalso
  obtain ⟨a,b,bad,eq⟩ := anyField_sound fstEq sndEq h found
  unfold conflict at bad
  split at bad
  · exact (bne_iff_ne.mp bad) (inj _ _ eq)
  · contradiction

private noncomputable def target (data key : ConstructorOccurrence.Q E) : SignatureGuard E := by
  classical exact fun m k => decide (m = data ∧ k = key)

variable {T : Theory} {ex : Execution FV PV T.sig.equations}

/-- If a verification succeeds and the signature is visible in an input,
an earlier rule produced a matching signature. The possible sites include
deduction rules. Unresolved message variables are never ignored. -/
theorem origin (ops : Operations T.sig.equations) (cols : Columns)
    (laws : ∀ g, (verification ops g).Respects T.sig.equations)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {i : Nat} {r : Semantics.Rule} {σ : GSubst FV PV}
    (fire : Execution.Fired T ex i r σ) {p : Fact TheoryTerm} (hp : p ∈ r.premises)
    {t : TheoryTerm} (sel : t ∈ select cols p) {v : Var}
    (visible : .variable v ∈ fields ops.alternatives (some "sign") t)
    {data key : Msg FV PV}
    (verified : Msg.cls T.sig.equations (.app "verify" [σ v,data,key]) = Msg.cls _ (.app "true" []))
    (hc : closed (sites ops (some "sign") cols skip (T.protocolAndDeductionRules ++ [freshRule]))) :
    ∃ s m k, (s, Site.application [m,k]) ∈ sites ops (some "sign") cols skip
      (T.protocolAndDeductionRules ++ [freshRule]) ∧
      ∃ τ j, j < i ∧ Execution.Fired T ex j s τ ∧
        (m.inst τ).cls T.sig.equations = data.cls _ ∧
        Msg.cls T.sig.equations (.app "pk" [k.inst τ]) = key.cls _ := by
  classical
  let g := target (data.cls T.sig.equations) (key.cls T.sig.equations)
  have ok : (signatures ops g).Respects T.sig.equations := by
    intro e he ρ
    simpa only [verification_fst] using congrArg Prod.fst (laws g e he ρ)
  have mark := mark_of_verified ops g (laws g) verified (by simp [g,target])
  have bad := dirtyAt ops _ _ _ ok (σ := σ) sel visible
    (fun off => Bool.noConfusion (mark.symm.trans (congrFun off [])))
  have ignored : ∀ {j a ρ}, j < i → Execution.Fired T ex j a ρ →
      a ∈ T.protocolAndDeductionRules ++ [freshRule] → ∀ s, skip a s = true →
      value ops (some "sign") (signingGuard g) (fun _ => clear) ρ s = clear := by
    intro j a ρ _ step _ s h
    cases s with
    | application => contradiction
    | «variable» x =>
      have sort := step.sorted x
      cases hx : x.sort <;> rw [hx] at sort
      all_goals first
        | exact FieldOrigin.natural ops (some "sign") (signingGuard g) (fun _ => clear) (by decide) (by decide) sort
        | obtain ⟨_,eq⟩ := sort; simp only [value,eq]; rfl
        | simp [skip,hx] at h
  obtain ⟨⟨s,site⟩,mem,τ,j,lt,made,hit⟩ := earlier ops _ _ _ ok cols skip valid ignored fire (Nat.le_refl _) p hp bad
  cases site with
  | «variable» x => exact Bool.noConfusion (List.all_eq_true.mp hc _ mem)
  | application args =>
    match args with
    | [m,k] =>
      refine ⟨s,m,k,mem,τ,j,lt,made,?_⟩
      apply Classical.byContradiction
      intro no
      apply hit
      funext path
      apply decide_eq_false
      exact fun ⟨a,b⟩ => no ⟨a,(Msg.cls_app "pk" [k.inst τ]).trans b⟩
    | [] | [_] | _ :: _ :: _ :: _ => exact (hit rfl).elim

end Tamarin.Cert.SignatureOrigin
