import TamarinCertCore.ActionInvariant
import TamarinDyLean.Replay.Eval
import TamarinDyLean.Correspondence.Values

/-! An origin may be sought at or before the observation if a negative
guard rules out witnessing it at the observation itself. For each
alternative, one forbidden conjunct suffices to recover strict order. -/
namespace Tamarin.Cert.GuardedOrigin
open Tamarin.Semantics ActionInvariant
set_option autoImplicit false

def relax (neg : List (Fact TheoryTerm)) (fs : Goals TheoryTerm) : Goals TheoryTerm :=
  fs.map fun (strict, gs) => (strict && !(gs.any neg.contains), gs)

abbrev Facts := List (Fact TheoryTerm)

/-- Collect positive and negative action guards at a single observation. -/
def collect (i : TimepointVar) : Formula → Option (Facts × Facts)
  | .action a j => if i == j then some ([a], []) else none
  | .not (.action a j) => if i == j then some ([], [a]) else none
  | .and p q => do
    let (ps, ns) ← collect i p
    let (qs, ms) ← collect i q
    return (ps ++ qs, ns ++ ms)
  | _ => none

open DY TamarinDyLean

/-- Two different free constructors remain distinct after arbitrary
substitution and reduction modulo the signature. -/
def clash (sig : Signature) : TheoryTerm → TheoryTerm → Bool
  | .app f xs, .app g ys =>
    f != g && freeSym sig f && sig.hasSym f xs.length && freeSym sig g && sig.hasSym g ys.length
  | _,_ => false

def incompatible (sig : Signature) (a b : Fact TheoryTerm) :=
  a.name != b.name || a.args.zipIdx.any fun (x,i) => b.args[i]?.any (clash sig x)

/-- If a projected action cannot occur in any target clause, the projected
goals cannot be a subset of the original observation's goals. -/
def excluded (sig : Signature) (target projected : Goals TheoryTerm) :=
  projected.any fun q => q.2.any fun a =>
    target.all fun w => w.2.all (incompatible sig a)

def check (T : Theory) (pos neg : Facts) (fs : Goals TheoryTerm) : Bool :=
  let target := relax neg fs
  joint T pos target (excluded T.sig target)

variable {F P : Type} [PubConst P] {T : Theory} {tr : Trace F P T.sig.equations}
  {neg : Facts} {fs : Goals TheoryTerm}
  {θ : Valuation F P} {i : TimepointVar} {p : Formula}

theorem collect_sound {pos : Facts} (hg : collect i p = some (pos,neg)) (hp : Sat T.sig tr θ p) :
    (∀ f ∈ pos, tr.actionOccursAt (f.inst _ θ.msg) (θ.time i)) ∧
    (∀ f ∈ neg, ¬ tr.actionOccursAt (f.inst _ θ.msg) (θ.time i)) := by
  induction p generalizing pos neg with
  | action a j =>
    simp [collect] at hg
    obtain ⟨rfl,rfl,rfl⟩ := hg
    simpa [Sat] using hp
  | not r =>
    cases r <;> try contradiction
    simp [collect] at hg
    obtain ⟨rfl,rfl,rfl⟩ := hg
    simpa [Sat] using hp
  | and p q ih jh =>
    cases h₁ : collect i p <;> cases h₂ : collect i q <;> simp [collect,h₁,h₂] at hg
    obtain ⟨rfl,rfl⟩ := hg
    rw [Sat] at hp
    obtain ⟨left, nleft⟩ := ih h₁ hp.1
    obtain ⟨right, nright⟩ := jh h₂ hp.2
    exact ⟨fun f hf => (List.mem_append.mp hf).elim (left f) (right f),
      fun f hf => (List.mem_append.mp hf).elim (nleft f) (nright f)⟩
  | _ => simp [collect] at hg

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {sig : Signature} {σ τ : GSubst FV PV}

theorem clash_ne (ok : SigOK sig) {x y : TheoryTerm} (h : clash sig x y) :
    (x.inst σ).cls sig.equations ≠ (y.inst τ).cls sig.equations := by
  unfold clash at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  intro eq
  have v := ok.respects inj_id eq
  rw [Term.inst_app,Term.inst_app,vl_app ok.natsyms (by simpa using h.1.1.2),
    vl_app ok.natsyms (by simpa using h.2), app_of_freeSym sig h.1.1.1.2,
    app_of_freeSym sig h.1.2] at v
  exact h.1.1.1.1 (node_inj v).1

theorem incompatible_ne (ok : SigOK sig) {a b : Fact TheoryTerm} (h : incompatible sig a b) :
    a.inst sig.equations σ ≠ b.inst sig.equations τ := by
  intro eq
  simp only [incompatible, Bool.or_eq_true, List.any_eq_true, Option.any_eq_true, bne_iff_ne] at h
  rcases h with hn | ⟨⟨x,k⟩,hx,y,hy,cl⟩
  · exact hn (congrArg (fun f : GFact FV PV sig.equations => f.name) eq)
  have h1 : a.args[k]? = some x := List.mem_zipIdx_iff_getElem?.mp hx
  apply clash_ne (σ := σ) (τ := τ) ok cl
  simpa [Fact.inst,h1,hy] using congrArg (fun f => f.args[k]?) eq

theorem excludes (ok : SigOK sig) :
    Excludes sig.equations (excluded sig fs) (transform (Fact.inst _ σ) fs) := by
  intro τ gs h sub
  simp only [excluded,List.any_eq_true,List.all_eq_true] at h
  obtain ⟨w,hw,a,ha,apart⟩ := h
  have hm := sub (List.mem_map_of_mem hw)
  obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
  have eq := congrArg Prod.snd he
  change u.2.map (Fact.inst sig.equations σ) = w.2.map (Fact.inst sig.equations τ) at eq
  have mem := List.mem_map_of_mem (f := Fact.inst sig.equations τ) ha
  rw [← eq] at mem
  obtain ⟨b,hb,hb'⟩ := List.mem_map.mp mem
  exact incompatible_ne ok (apart u hu b hb) hb'.symm

theorem sound (ok : SigOK T.sig) {tr : Trace FV PV T.sig.equations} {pos : Facts} {t : Rat}
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (hc : check T pos neg fs)
    (ha : ∀ a ∈ pos, tr.actionOccursAt (a.inst _ σ) t)
    (hn : ∀ f ∈ neg, ¬ tr.actionOccursAt (f.inst _ σ) t) :
    Seen tr (transform (Fact.inst _ σ) fs) t true := by
  obtain ⟨q,hq,u,le,lt,acts⟩ := joint_sound ht (excludes ok) hc ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨strict,gs⟩,hm,rfl⟩ := List.mem_map.mp hx
  refine ⟨_,List.mem_map_of_mem hm,u,le,?_,acts⟩
  intro h
  by_cases hneg : gs.any neg.contains
  · obtain ⟨f,hf,hg⟩ := List.any_eq_true.mp hneg
    have ne : u ≠ t := fun e => hn f (List.contains_iff_mem.mp hg)
      (e ▸ acts _ (List.mem_map_of_mem hf))
    grind
  · apply lt
    simpa [hneg] using h

end Tamarin.Cert.GuardedOrigin
