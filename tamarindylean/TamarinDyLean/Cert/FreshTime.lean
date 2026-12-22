import TamarinShared.ProtocolProofs.RuleOccurrence
import TamarinShared.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.GeneratorExponent
import TamarinDyLean.ProtocolProofs.NaturalArguments

/-! A guarded action can consume a fresh identifier even when other rules
emit the same action. Rule out incompatible emitters by checking the
guard's counter arguments in the message quotient. -/
namespace Tamarin.Cert.FreshTime
open Tamarin.Semantics
set_option autoImplicit false

def positive : TheoryTerm → Bool
  | .var x => x.sort == .nat
  | .app f [] => f == BuiltinConstant.natOne
  | .app f [x,y] => f == BuiltinConstant.natPlus && positive x && positive y
  | _ => false

variable {T : Theory} {σ : GSubst FV PV}

theorem positive_nat (hs : σ.RespectsSorts T.sig) (t : TheoryTerm)
    (h : positive t) : (t.inst σ).IsNat := by
  induction t using positive.induct with
  | case1 x =>
    have hx : x.sort = .nat := beq_iff_eq.mp h
    have s := hs x
    rw [hx] at s
    exact s
  | case2 f =>
    obtain rfl := beq_iff_eq.mp (show (f == BuiltinConstant.natOne) = true from h)
    exact .one
  | case3 f x y ih jh =>
    simp only [positive, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1]
    exact .plus (ih h.1.2) (jh h.2)
  | case4 => simp [positive, *] at h

def clash : TheoryTerm → TheoryTerm → Bool
  | .app f [], .app g [x,y] => f == BuiltinConstant.natOne && g == BuiltinConstant.natPlus &&
    positive x && positive y
  | _,_ => false

/-- Either observe an allocation directly, or observe its image under
exponentiation with a fixed public generator. In the latter case the
exponent must be a built term for the injectivity theorem to apply. -/
def extract (sig : Signature) (base : Option String) (t : TheoryTerm) : Option TheoryTerm :=
  match base, t with
  | none, x => some x
  | some g, .app f [.pub p, x] =>
    if f == "exp" && p == g && sig.dh && sig.hasSym "exp" 2 && x.declared sig then some x else none
  | _, _ => none

def bases (T : Theory) (a : Fact TheoryTerm) (i : Nat) : List (Option String) :=
  none :: ((T.emitters a.name).filterMap fun (_,p) =>
    match p.args[i]? with
    | some (.app "exp" [.pub g,_]) => some (some g)
    | _ => none).eraseDups

def consumes (T : Theory) (base : Option String) (a : Fact TheoryTerm) (i : Nat) :=
  (T.protocolAndDeductionRules ++ [freshRule]).all fun r =>
    r.actions.all fun p => p.name != a.name ||
      (p.args[i]?).any (fun t => (extract T.sig base t).any fun x => r.premises.contains ⟨"Fr", false, [x]⟩) ||
      a.args.zipIdx.any (fun (x,k) => (p.args[k]?).any (clash x))

def check (T : Theory) (a b : Fact TheoryTerm) :=
  T.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) &&
  a.args.zipIdx.any fun (x,i) => b.args.zipIdx.any fun (y,j) =>
    x == y && (bases T a i).any fun base => consumes T base a i && consumes T base b j

open DY
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem clash_ne (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    (hs : σ.RespectsSorts T.sig) {θ : GSubst FV PV} {x y : TheoryTerm}
    (h : clash x y) : (y.inst σ).cls T.sig.equations ≠ (x.inst θ).cls T.sig.equations := by
  unfold clash at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1.1, h.1.1.2]
  exact TamarinDyLean.natural_sum_ne_one ok hn (positive_nat hs _ h.1.2) (positive_nat hs _ h.2)

open TamarinDyLean

def Identifies (sig : Signature) (base : Option String) (arg key : MsgE FV PV sig.equations) : Prop :=
  match base with
  | none => arg = key
  | some g => sig.dh = true ∧ sig.hasSym "exp" 2 = true ∧
    ∃ e : M, e.Built sig ∧ key = e.cls sig.equations ∧
      arg = Msg.cls sig.equations (.app "exp" [.pub (PubConst.const g), e])

theorem unique (ok : SigOK T.sig) {base : Option String} {arg x y : MsgE FV PV T.sig.equations}
    (hx : Identifies T.sig base arg x) (hy : Identifies T.sig base arg y) : x = y := by
  cases base with
  | none => exact Eq.trans (Eq.symm hx) hy
  | some g =>
    obtain ⟨dh,decl,a,ha,rfl,rfl⟩ := hx
    obtain ⟨_,_,b,hb,rfl,eq⟩ := hy
    exact public_generator_injective ok dh decl _ ha hb eq

theorem identifies_extract (ok : SigOK T.sig) (hs : σ.RespectsSorts T.sig)
    {base : Option String} {v u : TheoryTerm} (h : extract T.sig base v = some u) :
    Identifies T.sig base ((v.inst σ).cls _) ((u.inst σ).cls _) := by
  unfold extract at h
  split at h <;> try contradiction
  · cases h; rfl
  split at h <;> try contradiction
  rename_i cond
  simp only [Bool.and_eq_true,beq_iff_eq] at cond
  obtain ⟨⟨⟨⟨rfl,rfl⟩,dh⟩,decl⟩,hu⟩ := cond
  cases h
  exact ⟨dh,decl,_,Term.inst_built ok.natsyms hs _ hu,rfl,rfl⟩

theorem consumption (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    (θ : GSubst FV PV) {a : Fact TheoryTerm} {i : Nat} {x : TheoryTerm}
    (hx : a.args[i]? = some x) {base : Option String} (hc : consumes T base a i)
    (g : GroundRuleInstance FV PV T.sig.equations)
    (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    (act : a.inst _ θ ∈ g.actions) :
    ∃ key, Identifies T.sig base ((x.inst θ).cls _) key ∧ ⟨"Fr",false,[key]⟩ ∈ g.premises := by
  obtain ⟨r, hr, σ, hs, rfl⟩ := inst
  obtain ⟨p,hp,he⟩ := List.mem_map.mp act
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc r hr) p hp
  have name : p.name = a.name := congrArg (fun f : GFact FV PV T.sig.equations => f.name) he
  have arg {k : Nat} {u v : TheoryTerm} (hu : a.args[k]? = some u) (hv : p.args[k]? = some v) :
      (v.inst σ).cls T.sig.equations = (u.inst θ).cls T.sig.equations := by
    simpa [Fact.inst, hu, hv] using congrArg (fun f => f.args[k]?) he
  simp only [name, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Option.any_eq_true,
    List.contains_iff_mem, List.any_eq_true] at h
  rcases h with ⟨v,hv,u,hu,hpre⟩ | ⟨⟨u,k⟩,hu,v,hv,hc⟩
  · rw [← arg hx hv]
    exact ⟨_,identifies_extract ok hs hu,List.mem_map.mpr ⟨_,hpre,rfl⟩⟩
  · exact (clash_ne ok hn hs hc (arg (List.mem_zipIdx_iff_getElem?.mp hu) hv)).elim

theorem sound (ok : TamarinDyLean.SigOK T.sig) (hn : T.sig.nat = true)
    {tr : Trace FV PV T.sig.equations} (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {a b : Fact TheoryTerm} (h : check T a b) {θ : GSubst FV PV} {i j : Rat}
    (ha : tr.actionOccursAt (a.inst _ θ) i) (hb : tr.actionOccursAt (b.inst _ θ) j) : i = j := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨clean,⟨x,k⟩,hx,⟨y,l⟩,hy,rfl,base,_,hk,hl⟩ := h
  have first := consumption ok hn θ (i := k) (List.mem_zipIdx_iff_getElem?.mp hx) hk
  have second := consumption ok hn θ (i := l) (List.mem_zipIdx_iff_getElem?.mp hy) hl
  obtain ⟨ex,hv,rfl⟩ := ht
  have seen := ha
  obtain ⟨n,_,⟨pos,bound⟩,event⟩ := seen
  have len : n ≤ ex.seq.length := by simpa [Execution.trace,traceOf_length] using bound
  obtain ⟨key,hkey,_⟩ := first _ (followsSteps_instance hv.2.1 (k := n-1) (by omega))
    ((traceOf_at ex.seq pos len _).mp event)
  refine Theory.time_of_fresh_consumption ⟨ex,hv,rfl⟩ clean key ?_ ?_ ha hb
  · intro g inst mem
    obtain ⟨v,he,hv⟩ := first g inst mem
    rwa [unique ok hkey he]
  · intro g inst mem
    obtain ⟨v,he,hv⟩ := second g inst mem
    rwa [unique ok hkey he]

end Tamarin.Cert.FreshTime
