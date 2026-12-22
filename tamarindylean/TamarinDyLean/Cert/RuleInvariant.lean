import TamarinDyLean.Cert.SharedPower
import TamarinDyLean.Cert.Derivation
import TamarinDyLean.Cert.BoundedOrigin
import TamarinDyLean.Cert.LinearGrowth
import TamarinDyLean.Cert.FunctionalDependency
import TamarinDyLean.Cert.Antecedent
import TamarinDyLean.Cert.ConstructorFlow
import TamarinCertCore.NatReplay
import TamarinDyLean.Cert.GuardedOrigin
import TamarinDyLean.Cert.ActionProjection
import TamarinCertCore.MessageInvariant
import TamarinCertCore.ActionInvariant
import TamarinDyLean.Cert.FreshTime
import TamarinDyLean.Cert.SubtermInvariant

/-! Direct trace proofs by induction on rule firings. The inference
procedures propose witnesses and state invariants. The soundness argument
checks each proposal against the rules of the original theory. -/
namespace Tamarin.Cert.RuleInvariant
open Tamarin.Semantics DY
set_option autoImplicit false

abbrev Facts := List (Fact TheoryTerm)

def samePair (i j k l : TimepointVar) :=
  (i == k && j == l) || (i == l && j == k)

/-- Collect the actions at the witness time and combine their time bounds.
    A strict bound anywhere in the conjunction requires a strictly earlier witness. -/
def clause (i t : TimepointVar) : Formula → Option (Bool × Facts)
  | .action a j => if i == j then some (false, [a]) else none
  | .and p q => do
    let (s, a) ← clause i t p
    let (r, b) ← clause i t q
    return (s || r, a ++ b)
  | .tless u v => if u == i && v == t then some (true, []) else none
  | .or (.tless u v) (.teq w x) | .or (.teq w x) (.tless u v) =>
    if u == i && v == t && samePair i t w x then some (false, []) else none
  | _ => none

def origins (t : TimepointVar) : Formula → Option (ActionInvariant.Goals TheoryTerm)
  | .or a b => return (← origins t a) ++ (← origins t b)
  | .ex (.time i) p => if i != t then do return [← clause i t p] else none
  | _ => none

def consequence (T : Theory) (a b : Fact TheoryTerm) : Formula → Bool
  | .eq x y => ActionProjection.check T a b x y || ConstructorFlow.check T a b x y ||
    FunctionalDependency.check T a b x y
  | _ => false

def paired (T : Theory) (g p : Formula) :=
  let acts := Antecedent.actions g
  acts.any fun (a,i) => acts.any fun (b,j) =>
    consequence T a b p ||
      ((i == j || FreshTime.check T a b) && NatReplay.start T [[]]
        (fun k => if k = i ∨ k = j then some .here else none) [a,b] p)

def guarded (T : Theory) (g p : Formula) :=
  (NatReplay.anchor g).any fun i => (GuardedOrigin.collect i g).any fun (pos,neg) =>
    (origins i p).any (GuardedOrigin.check T pos neg) || BoundedOrigin.check T i pos p

def check (T : Theory) : Formula → Bool
  | .all _ p => check T p
  | .imp (.action a _) (.subterm x y) => SubtermInvariant.check T a x y false
  | .imp (.action a _) (.or (.subterm x y) (.eq u v)) =>
    (x == u && y == v && SubtermInvariant.check T a x y true) ||
      MessageInvariant.guard T a (.or (.subterm x y) (.eq u v))
  | .imp (.action a i) p => MessageInvariant.guard T a p ||
      guarded T (.action a i) p || Derivation.check T a i p
  | .imp g p => guarded T g p || (LinearGrowth.check T g p || (paired T g p || SharedPower.check T g p))
  | _ => false

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem clause_sat {t i : TimepointVar} {p : Formula} {q : Bool × Facts}
    (h : clause i t p = some q) (θ : Valuation FV PV) {u : Rat} (le : u ≤ θ.time t)
    (lt : q.1 → u < θ.time t) (diff : i ≠ t)
    (seen : ∀ a ∈ q.2, tr.actionOccursAt (a.inst _ θ.msg) u) :
    Sat T.sig tr (θ.updTime i u) p := by
  induction p generalizing q with
  | action a j =>
    simp [clause] at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [Sat, Valuation.updTime] using seen a (by simp)
  | and p r ih jh =>
    cases hp : clause i t p <;> cases hr : clause i t r <;> simp [clause, hp, hr] at h
    subst q
    exact And.intro
      (ih hp (fun hs => lt (by simp [hs])) fun a ha => seen a (List.mem_append_left _ ha))
      (jh hr (fun hs => lt (by simp [hs])) fun a ha => seen a (List.mem_append_right _ ha))
  | tless =>
    simp [clause] at h
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
    simpa [Sat, Valuation.updTime, Ne.symm diff] using lt rfl
  | or a b =>
    unfold clause at h
    split at h <;> try contradiction
    all_goals
      simp [samePair] at h
      rename_i he
      rw [he]
      simp [Sat, Valuation.updTime]
      grind
  | _ => simp [clause] at h

theorem origins_sat {t : TimepointVar} {p : Formula} {fs : ActionInvariant.Goals TheoryTerm}
    (h : origins t p = some fs) (θ : Valuation FV PV)
    (seen : ActionInvariant.Seen tr (ActionInvariant.transform (Fact.inst _ θ.msg) fs) (θ.time t) true) :
    Sat T.sig tr θ p := by
  induction p generalizing fs with
  | or a b ih jh =>
    cases hl : origins t a <;> cases hr : origins t b <;> simp [origins, hl, hr] at h
    subst fs
    obtain ⟨q,hq,w⟩ := seen
    rw [ActionInvariant.transform, List.map_append, List.mem_append] at hq
    exact hq.imp (fun hq => ih hl ⟨q,hq,w⟩) (fun hq => jh hr ⟨q,hq,w⟩)
  | ex v p =>
    cases v with
    | msg => simp [origins] at h
    | time i =>
      cases hc : clause i t p <;> simp [origins, hc] at h
      obtain ⟨diff,rfl⟩ := h
      obtain ⟨q,hq,u,le,lt,acts⟩ := seen
      simp only [ActionInvariant.transform, List.map_cons, List.map_nil, List.mem_singleton] at hq
      subst q
      exact ⟨u,clause_sat hc θ le (fun hs => lt (by simp [hs])) diff
        fun a ha => acts _ (List.mem_map_of_mem ha)⟩
  | _ => simp [origins] at h

variable [Bytes.Def] [Bytes.Has Tamarin.AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem pair (ok : TamarinDyLean.SigOK T.sig)
    (ht : T.IsAdmissibleTrace tr) {θ : Valuation FV PV}
    {a b : Fact TheoryTerm} {i j : TimepointVar} {p : Formula}
    (hθ : θ.RespectsSorts T.sig) (hc : consequence T a b p)
    (hg : Sat T.sig tr θ (.and (.action a i) (.action b j))) : Sat T.sig tr θ p := by
  rw [Sat, Sat, Sat] at hg
  unfold consequence at hc
  split at hc <;> try contradiction
  · exact (Bool.or_eq_true_iff.mp hc).elim (fun h => (Bool.or_eq_true_iff.mp h).elim
      (ActionProjection.sound ok ht.1 hθ hg.1 hg.2)
      (ConstructorFlow.sound ok ht.1 hθ hg.1 hg.2))
      (FunctionalDependency.sound ok ht hθ hg.1 hg.2)

theorem guarded_sound (ok : TamarinDyLean.SigOK T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr) {θ : Valuation FV PV}
    {g p : Formula} (hc : guarded T g p) (h : Sat T.sig tr θ g) : Sat T.sig tr θ p := by
  simp only [guarded,Option.any_eq_true,Bool.or_eq_true] at hc
  obtain ⟨i,_,⟨pos,neg⟩,hg,hc⟩ := hc
  obtain ⟨hpos,hneg⟩ := GuardedOrigin.collect_sound hg h
  rcases hc with ⟨fs,hfs,hs⟩ | hb
  case inr => exact BoundedOrigin.sound ok ht hb hpos
  exact origins_sat hfs θ (GuardedOrigin.sound ok ht hs hpos hneg)

theorem models (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    (hs : TamarinDyLean.NatSyms T.sig) (ht : T.IsAdmissibleTrace tr)
    {p : Formula} (hc : check T p) : ∀ θ, θ.RespectsSorts T.sig → Sat T.sig tr θ p := by
  induction p using check.induct with
  | case1 v p ih =>
    rw [check] at hc
    intro θ hθ
    cases v with
    | msg x =>
      intro u hu
      refine ih hc _ ?_
      intro z
      by_cases h : z = x
      · subst z; simpa [Valuation.updMsg] using hu
      · simpa [Valuation.updMsg, h] using hθ z
    | time => exact fun _ => ih hc _ hθ
  | case2 =>
    intro θ hθ h
    exact (SubtermInvariant.sound ok ht.1 hθ (inclusive := false) hc h).resolve_right
      (fun w => Bool.false_ne_true w.1)
  | case3 =>
    simp only [check, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨rfl,rfl⟩,hc⟩ | hc
    · intro θ hθ h
      exact (SubtermInvariant.sound ok ht.1 hθ hc h).imp_right And.right
    · exact fun _ _ => MessageInvariant.guard_sound hs ht.1 hc
  | case4 =>
    rw [check] at hc <;> try assumption
    intro θ _ h
    rcases Bool.or_eq_true_iff.mp hc with hc | hd
    case inr => exact Derivation.sound ok ht hd h
    exact (Bool.or_eq_true_iff.mp hc).elim
      (fun hm => MessageInvariant.guard_sound hs ht.1 hm h)
      (fun ho => guarded_sound ok ht.1 ho h)
  | case5 =>
    rw [check] at hc <;> try assumption
    intro θ hθ h
    rcases Bool.or_eq_true_iff.mp hc with hg | hc
    · exact guarded_sound ok ht.1 hg h
    rcases Bool.or_eq_true_iff.mp hc with growth | hc
    · exact LinearGrowth.sound ok ht.1 hθ growth h
    rcases Bool.or_eq_true_iff.mp hc with hc | hc
    case inr => exact SharedPower.sound ht.1 hc h
    simp only [paired,List.any_eq_true] at hc
    obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,hc⟩ := hc
    have a' := Antecedent.occurs h ha
    have b' := Antecedent.occurs h hb
    rcases Bool.or_eq_true_iff.mp hc with pairwise | joint
    · exact pair ok ht hθ pairwise ⟨a',b'⟩
    simp only [Bool.and_eq_true] at joint
    obtain ⟨same,start⟩ := joint
    have eq : θ.time i = θ.time j := (Bool.or_eq_true_iff.mp same).elim
      (fun h => congrArg θ.time (beq_iff_eq.mp h))
      (fun fresh => FreshTime.sound ok hn ht.1 fresh a' b')
    refine NatReplay.start_sound hs ht.1 (u := θ.time i) start ?_ ?_
    · intro f hf
      simp at hf
      rcases hf with rfl | rfl
      · exact a'
      · rw [eq]; exact b'
    · intro k w hw
      simp at hw
      obtain ⟨rfl | rfl,rfl⟩ := hw
      · rfl
      · exact eq.symm
  | case6 => simp [check, *] at hc

theorem sound {L : Lemma} (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    (hs : TamarinDyLean.NatSyms T.sig) (hq : L.traceQuantifier = .allTraces)
    (h : check T L.formula) : Semantics.Holds FV PV T L := by
  rw [Semantics.Holds, hq]
  exact fun _ ht => models ok hn hs ht h

end Tamarin.Cert.RuleInvariant
