import TamarinCertCore.Free
import TamarinCertCore.NatReplay
import TamarinDyLean.Cert.FunctionalDependency

/-! Establish a formula piecemeal on a rule and its premises. Equations
can bind witnesses before an earlier event supplies the remaining ones.
A projection of the free variables onto a premise lets a whole derivation
pass unchanged through arbitrarily many intervening state updates. -/
namespace Tamarin.Cert.Derivation
open DY Tamarin.Semantics TamarinDyLean MessageInvariant NatReplay
open ActionInvariant (Slot slot fillArg fillArg_inst)
set_option autoImplicit false

def nearby (T : Theory) (r : Semantics.Rule) (ρ : Env) (ts : Times) (p : Formula) :=
  replay T p 1 ([] :: r.premises.map fun f => [f.name]) r ρ ts

def establish (T : Theory) (r : Semantics.Rule) (ρ : Env) (ts : Times) : Formula → Bool
  | .or a b => establish T r ρ ts a || establish T r ρ ts b
  | .and a b => establish T r ρ ts a && establish T r ρ ts b
  | .not (.eq a (.pub m)) =>
    bound ρ a && FunctionalDependency.distinct T r (a.substF (subst ρ)) m
  | .ex (.msg x) p =>
    match witness ρ x p with
    | some t => NatReplay.sortOk T.sig x.sort t &&
        establish T r (fun y => if x = y then some t else ρ y) ts p
    | none => nearby T r ρ ts (.ex (.msg x) p)
  | p => nearby T r ρ ts p

abbrev Projection := List (Var × Slot)

def project (p : Formula) (xs : List TheoryTerm) (ρ : Env) : Projection :=
  p.freeM.eraseDups.filterMap fun x => (ρ x).map fun t => (x,slot xs t)

def env (m : Projection) (xs : List TheoryTerm) : Env := fun x =>
  (m.lookup x).map (fillArg xs)

def copies (m : Projection) (xs : List TheoryTerm) (ρ : Env) :=
  m.all fun (x,u) => ρ x == some (fillArg xs u)

def closed (T : Theory) (p : Formula) (ts : Times) (name : String) (m : Projection) :=
  (T.producers name).all fun (r,out) =>
    let ρ := env m out.args
    establish T r ρ ts p ||
    r.premises.any fun f => f.name == name && copies m f.args ρ

def now (t : TimepointVar) : Times := fun i => if i = t then some .here else none

def check (T : Theory) (a : FactT) (t : TimepointVar) (p : Formula) :=
  (T.emitters a.name).all fun (r,b) =>
    let ρ := NatReplay.bind a.args b.args
    establish T r ρ (now t) p || r.premises.any fun f =>
      let m := project p f.args ρ
      copies m f.args ρ && closed T p (earlier (now t)) f.name m

variable {T : Theory} {ex : Execution FV PV T.sig.equations} {r : Semantics.Rule}
  {i : Nat} {σ τ : GSubst FV PV} {θ : Valuation FV PV} {ρ : Env} {ts : Times} {p : Formula}

private theorem copy_ok {m : Projection} {xs ys : List TheoryTerm}
    (h : MessageInvariant.Agrees T.sig ρ σ θ.msg) (c : copies m xs ρ)
    (e : ActionInvariant.vals T σ xs = ActionInvariant.vals T τ ys) :
    MessageInvariant.Agrees T.sig (env m ys) τ θ.msg := by
  intro x t ht
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp hu
  have hc := List.all_eq_true.mp c (x,u) (by simp)
  have eq := h x _ (beq_iff_eq.mp hc)
  apply Msg.cls_eq_iff.mp
  rw [Msg.cls_eq_iff.mpr eq, fillArg_inst, fillArg_inst, show xs.map _ = ys.map _ from e]

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

private theorem establish_sound (ok : SigOK T.sig) (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.Admits ex.trace) (fire : Execution.Fired T ex i r σ)
    (h : MessageInvariant.Agrees T.sig ρ σ θ.msg) (ht : TimesOk ↑(i+1) ts θ)
    (hc : establish T r ρ ts p) : Sat T.sig ex.trace θ p := by
  induction ρ,p using establish.induct generalizing θ with
  | case1 ρ a b ia ib => exact (Bool.or_eq_true_iff.mp hc).imp (ia h ht) (ib h ht)
  | case2 ρ a b ia ib =>
    exact And.intro (ia h ht (Bool.and_eq_true_iff.mp hc).1) (ib h ht (Bool.and_eq_true_iff.mp hc).2)
  | case3 ρ a m =>
    obtain ⟨hb,hd⟩ := Bool.and_eq_true_iff.mp hc
    intro eq
    apply FunctionalDependency.distinct_sound ok adm (fire.firingAt hv) hd
    have he := (MessageInvariant.instantiate h hb).symm.trans eq
    simpa [Term.inst_pub,vl_pub] using ok.respects inj_id (Msg.cls_eq_iff.mpr he)
  | case4 ρ x p t he ih =>
    simp only [establish,he,Bool.and_eq_true] at hc
    refine ⟨t.inst σ,sort_ok ok.natsyms fire.sorted hc.1,ih ?_ ht hc.2⟩
    intro y v hy
    by_cases hxy : x = y
    · subst y
      simp at hy
      subst v
      simpa [Valuation.updMsg] using (Semantics.EqE.refl (E := T.sig.equations) (t.inst σ))
    · simpa [Valuation.updMsg,Ne.symm hxy] using h y v (by simpa [hxy] using hy)
  | case5 ρ x p he =>
    rw [establish,he] at hc
    exact replay_sound ok.natsyms hv fire h ht hc
  | case6 => rw [establish] at hc <;> first | assumption | exact replay_sound ok.natsyms hv fire h ht hc

private theorem inherit_sound (ok : SigOK T.sig) (hv : ex.Valid T.sig T.protocolAndDeductionRules)
    (adm : T.Admits ex.trace) {m : Projection} {name : String}
    (all : closed T p (earlier ts) name m)
    (fire : Execution.Fired T ex i r σ) (h : MessageInvariant.Agrees T.sig ρ σ θ.msg)
    (ht : TimesOk ↑(i+1) ts θ) {f : FactT} (hf : f ∈ r.premises)
    (hn : f.name = name) (hc : copies m f.args ρ) : Sat T.sig ex.trace θ p := by
  induction i using Nat.strongRecOn generalizing r σ ρ f ts with
  | ind i ih =>
    obtain ⟨⟨parent,out⟩,mem,τ,j,lt,prior,eq⟩ := fire.origin hv f hf
    have before : ((j+1 : Nat) : Rat) < ↑(i+1) := by exact_mod_cast Nat.succ_lt_succ lt
    have h' := copy_ok h hc (congrArg Semantics.Fact.args eq.symm)
    rw [hn] at mem
    have check := List.all_eq_true.mp all _ mem
    rcases Bool.or_eq_true_iff.mp check with done | more
    · exact establish_sound ok hv adm prior h' (earlier_ok ht before) done
    obtain ⟨g,hg,cp⟩ := List.any_eq_true.mp more
    obtain ⟨hn',hc'⟩ := Bool.and_eq_true_iff.mp cp
    refine ih j lt ?_ prior h' (earlier_ok ht before) hg (beq_iff_eq.mp hn') hc'
    have idem : earlier (earlier ts) = earlier ts := by
      funext k
      simp [earlier,Option.map_map,Function.comp_def]
    rw [idem]; exact all

theorem sound (ok : SigOK T.sig) {tr : Trace FV PV T.sig.equations} (ht : T.IsAdmissibleTrace tr)
    {a : FactT} {t : TimepointVar} (hc : check T a t p)
    (ha : Sat T.sig tr θ (.action a t)) : Sat T.sig tr θ p := by
  obtain ⟨⟨ex,hv,rfl⟩,adm⟩ := ht
  rw [Sat] at ha
  obtain ⟨⟨r,b⟩,hr,σ,i,fire,he,eq⟩ := Execution.fired_of_action (T := T) hv ha
  have h := bind_ok (T := T) (θ := θ) (σ := σ) (ys := b.args) (xs := a.args)
    (congrArg Semantics.Fact.args eq.symm)
  have times : TimesOk ↑(i+1) (now t) θ := by
    intro k w hw
    simp only [now] at hw
    split at hw <;> try contradiction
    subst k
    cases hw
    exact he
  have allow := List.all_eq_true.mp hc _ hr
  rcases Bool.or_eq_true_iff.mp allow with done | more
  · exact establish_sound ok hv adm fire h times done
  obtain ⟨f,hf,step⟩ := List.any_eq_true.mp more
  obtain ⟨copy,all⟩ := Bool.and_eq_true_iff.mp step
  exact inherit_sound ok hv adm all fire h times hf rfl copy

end Tamarin.Cert.Derivation
