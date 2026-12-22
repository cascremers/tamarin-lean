import TamarinCertCore.AC.Facts
import TamarinCertCore.AC.Unify
import TamarinCertCore.AC.Equal
import TamarinCertCore.MessageInvariant
import TamarinCertCore.ActionInvariant

/-! # Replay of natural-number proofs on rule firings

For a universal implication, start at each possible firing of the guard
actions. A premise path selects earlier firings. Its names are hints and
cannot rule out a producer. An empty path checks the conclusion here.

A binding is an expression in the variables of the current rule. Transfer
along an edge uses equality of the instantiated facts modulo the theory.
In particular, neither cancellation nor injectivity of addition is assumed.
The checker proves the trace statement directly and needs no completeness
assumption about the prover's unification or arithmetic. -/
namespace Tamarin.Cert.NatReplay
open Tamarin.Semantics MessageInvariant
set_option autoImplicit false

abbrev FactT := Semantics.Fact TheoryTerm

/-- A solved action supplies bindings for its variable arguments. -/
def lookup (x : Var) : List TheoryTerm → List TheoryTerm → Option TheoryTerm
  | a :: as, b :: bs => if a == .var x then some b else lookup x as bs
  | _, _ => none

def bind (xs ys : List TheoryTerm) : Env := fun x => lookup x xs ys

/-- Change coordinates from the premise of one firing to the corresponding
conclusion of the preceding firing. Only retain reconstructible bindings. -/
def transfer (xs ys : List TheoryTerm) (ρ : Env) : Env := fun x => do
  let t ← ρ x
  let s := ActionInvariant.slot xs t
  guard (ActionInvariant.fillArg xs s == t)
  return ActionInvariant.fillArg ys s

variable {T : Theory} {r : Semantics.Rule} {σ τ : GSubst FV PV}
  {θ : Valuation FV PV} {ρ : Env} {xs ys : List TheoryTerm}

open ActionInvariant (vals args rows rows_complete)

theorem bind_ok (h : vals T θ.msg xs = vals T σ ys) :
    MessageInvariant.Agrees T.sig (bind xs ys) σ θ.msg := by
  intro x t ht
  unfold bind at ht
  induction xs generalizing ys with
  | nil => simp [lookup] at ht
  | cons a as ih =>
    cases ys with
    | nil => simp [lookup] at ht
    | cons b bs =>
      simp only [vals, List.map_cons, List.cons.injEq] at h
      rw [lookup] at ht
      split at ht
      · rename_i he
        obtain rfl := beq_iff_eq.mp he
        obtain rfl := Option.some.inj ht
        exact Msg.cls_eq_iff.mp h.1
      exact ih h.2 ht

theorem transfer_ok (h : MessageInvariant.Agrees T.sig ρ σ θ.msg)
    (he : vals T σ xs = vals T τ ys) :
    MessageInvariant.Agrees T.sig (transfer xs ys ρ) τ θ.msg := by
  intro x t ht
  simp only [transfer, Option.bind_eq_bind, Option.bind_eq_some_iff, _root_.guard,
    pure, Option.some.injEq] at ht
  obtain ⟨v,hv,_,hguard,rfl⟩ := ht
  have back : ActionInvariant.fillArg xs (ActionInvariant.slot xs v) = v := by
    split at hguard
    · exact beq_iff_eq.mp ‹_›
    contradiction
  apply Semantics.EqE.trans (h _ _ hv)
  apply Msg.cls_eq_iff.mp
  rw [ActionInvariant.fillArg_inst, ← show xs.map _ = ys.map _ from he,
    ← ActionInvariant.fillArg_inst, back]

/-- The producer of an earlier premise has a strictly smaller execution index. -/
inductive When | here | later deriving DecidableEq
abbrev Times := TimepointVar → Option When

def TimesOk (t : Rat) (times : Times) (θ : Valuation FV PV) :=
  ∀ i w, times i = some w → match w with
    | .here => θ.time i = t
    | .later => t < θ.time i

def earlier (times : Times) : Times := fun i => (times i).map fun _ => .later

theorem earlier_ok {u t : Rat} {times : Times} (h : TimesOk t times θ) (lt : u < t) :
    TimesOk u (earlier times) θ := by
  intro i w hw
  obtain ⟨w',hw',rfl⟩ := Option.map_eq_some_iff.mp hw
  have hi := h i w' hw'
  cases w' with
  | here => exact (show θ.time i = t from hi).symm ▸ lt
  | later => exact Std.lt_trans lt hi

def sortOk (sig : Signature) (s : MSort) (t : TheoryTerm) : Bool :=
  match s with
  | .msg => t.declared sig
  | .nat => sig.nat && t.declared sig && t.isNum
  | .pub | .fresh => match t with
    | .var v => v.sort == s
    | .pub _ => s == .pub
    | _ => false

theorem sort_ok {sig : Signature} (hn : TamarinDyLean.NatSyms sig)
    (hσ : σ.RespectsSorts sig) {s : MSort} {t : TheoryTerm} (h : sortOk sig s t) :
    InDomain sig s (t.inst σ) := by
  cases s with
  | msg => exact Semantics.Term.inst_built hn hσ t h
  | nat =>
    simp only [sortOk, Bool.and_eq_true] at h
    refine Semantics.Term.inst_isNat hn h.1.1 t h.1.2 h.2 ?_
    intro x _ hx
    simpa [hx, InDomain] using hσ x
  | fresh | pub =>
    cases t <;> simp [sortOk] at h
    all_goals rename_i v
    all_goals first
      | exact ⟨PubConst.const v, by simp [Term.inst_pub]⟩
      | rw [← h]; exact hσ v

/-- A number is normal when no rewrite rule has a numeric head.
The AC axioms may rearrange summands, including beneath the root. -/
def numericHeadsSafe (sig : Signature) : Bool :=
  sig.redexPatterns.all fun
    | .app f _ => f != BuiltinConstant.natOne && f != BuiltinConstant.natPlus
    | _ => false

theorem number_normal {sig : Signature} (safe : numericHeadsSafe sig)
    {m : Msg FV PV} (hm : m.IsNat) : Semantics.NormalForm sig m := by
  intro m' he u hu p hp δ heq
  have hn := (isNat_of_eqE (sigAxioms sig) he).mp hm
  have hs : Tamarin.Sub u m' := hu.elim (fun h => h ▸ .refl _) sub_of_subSynt
  have head := List.all_eq_true.mp safe p hp
  cases p with
  | var | fresh | pub => contradiction
  | app f args =>
    rw [heq, EquationTerm.inst_app] at hs
    simp only [Bool.and_eq_true, bne_iff_ne] at head
    exact (isNat_sub hn hs).elim head.1 head.2

/-- Suggest the positive difference by removing summands. The equality
check below independently validates the resulting decomposition. -/
def difference (a b : TheoryTerm) : Option TheoryTerm := do
  let parts := Cert.Term.flatN BuiltinConstant.natPlus eqvDepth
  let x :: xs ← (parts a).foldlM (fun rest t => removeBy (· == ·) t rest) (parts b) | none
  return xs.foldl (fun s t => .app BuiltinConstant.natPlus [s,t]) x

def smaller (sig : Signature) (a b : TheoryTerm) : Bool :=
  numericHeadsSafe sig && (difference a b).any fun d =>
    sortOk sig .nat a && sortOk sig .nat d &&
      Cert.Term.eqv (sigSyms sig) b (.app BuiltinConstant.natPlus [a,d])

theorem smaller_sound {sig : Signature} (hn : TamarinDyLean.NatSyms sig)
    (hσ : σ.RespectsSorts sig) {a b : TheoryTerm} {s t : Msg FV PV}
    (hs : Semantics.EqE sig.equations s (a.inst σ))
    (ht : Semantics.EqE sig.equations t (b.inst σ))
    (ok : smaller sig a b) : Subterm sig s t := by
  simp only [smaller, Bool.and_eq_true, Option.any_eq_true] at ok
  obtain ⟨safe,d,_,⟨ha,hd⟩,he⟩ := ok
  have hnat : sig.nat = true := by
    simp only [sortOk, Bool.and_eq_true] at ha
    exact ha.1.1
  have h₁ : (a.inst σ).IsNat := sort_ok hn hσ ha
  have h₂ : (d.inst σ).IsNat := sort_ok hn hσ hd
  have hsum := Msg.IsNat.plus h₁ h₂
  exact ⟨_,_,⟨.nat _ hnat h₁, hs, number_normal safe h₁⟩,
    ⟨.nat _ hnat hsum, ht.trans (Cert.Term.eqv_sig sig σ he), number_normal safe hsum⟩,
    _,_,.refl _,.refl _, .arg (by simp)⟩

/-- Propose witnesses from equations or from argument positions of actions.
    A proposal is useful only if the entire instantiated body checks. -/
def proposals (r : Semantics.Rule) (ρ : Env) (x : Var) : Formula → List TheoryTerm
  | .ex _ p => proposals r ρ x p
  | .and p q | .or p q => proposals r ρ x p ++ proposals r ρ x q
  | .action a _ => r.actions.filterMap fun b =>
    if a.name == b.name then alignArgs x a.args b.args else none
  | p => (witness ρ x p).toList

def holds (sig : Signature) (r : Semantics.Rule) (ρ : Env) (times : Times) : Formula → Bool
  | .true => true
  | .and p q => holds sig r ρ times p && holds sig r ρ times q
  | .or p q => holds sig r ρ times p || holds sig r ρ times q
  | .tless i j => times i == some .here && times j == some .later
  | .teq i j => i == j || (times i == some .here && times j == some .here)
  | .subterm a b => bound ρ a && bound ρ b &&
      smaller sig (a.substF (subst ρ)) (b.substF (subst ρ))
  | .eq a b => bound ρ a && bound ρ b &&
      Cert.Term.eqv (sigSyms sig) (a.substF (subst ρ)) (b.substF (subst ρ))
  | .action a i => times i == some .here && a.args.all (bound ρ) &&
      r.actions.any (Cert.Fact.eqv (sigSyms sig) (a.substF (subst ρ)))
  | .ex (.time i) p => holds sig r ρ (fun j => if i = j then some .here else times j) p
  | .ex (.msg x) p => (proposals r ρ x p).eraseDups.any fun t =>
      sortOk sig x.sort t && holds sig r (fun y => if x = y then some t else ρ y) times p
  | _ => false

variable {tr : Trace FV PV T.sig.equations} {times : Times} {u : Rat}

theorem holds_sound (hn : TamarinDyLean.NatSyms T.sig) (fire : FiringAt T tr u r σ)
    (h : MessageInvariant.Agrees T.sig ρ σ θ.msg) (ht : TimesOk u times θ)
    {p : Formula} (ok : holds T.sig r ρ times p) : Sat T.sig tr θ p := by
  induction p generalizing ρ θ times with
  | true => trivial
  | and a b ia ib =>
    rw [holds, Bool.and_eq_true] at ok
    exact And.intro (ia h ht ok.1) (ib h ht ok.2)
  | or a b ia ib =>
    rw [holds, Bool.or_eq_true] at ok
    exact Or.imp (ia h ht) (ib h ht) ok
  | tless i j =>
    simp only [holds, Bool.and_eq_true, beq_iff_eq] at ok
    rw [Sat, show θ.time i = u from ht _ _ ok.1]
    exact ht _ _ ok.2
  | teq i j =>
    simp only [holds, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with rfl | ⟨a,b⟩
    · exact Eq.refl _
    exact (show θ.time i = u from ht _ _ a).trans (show θ.time j = u from ht _ _ b).symm
  | subterm a b =>
    simp only [holds, Bool.and_eq_true] at ok
    exact smaller_sound hn fire.sorted (MessageInvariant.instantiate h ok.1.1)
      (MessageInvariant.instantiate h ok.1.2) ok.2
  | eq a b =>
    simp only [holds, Bool.and_eq_true] at ok
    exact Semantics.EqE.trans (MessageInvariant.instantiate h ok.1.1)
      ((Cert.Term.eqv_sig T.sig σ ok.2).trans (MessageInvariant.instantiate h ok.1.2).symm)
  | action a i =>
    simp only [holds, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at ok
    obtain ⟨⟨hi,hb⟩,b,mem,eq⟩ := ok
    have ha : a.inst T.sig.equations θ.msg = (a.substF (subst ρ)).inst T.sig.equations σ := by
      simp only [Semantics.Fact.inst, Semantics.Fact.substF, List.map_map]
      congr 1
      exact List.map_congr_left fun t hm =>
        Msg.cls_eq_iff.mpr (MessageInvariant.instantiate h (List.all_eq_true.mp hb t hm))
    rw [Sat, show θ.time i = u from ht _ _ hi, ha, Cert.Fact.eqv_inst T.sig σ eq]
    exact fire.action _ mem
  | ex v p ih =>
    cases v with
    | time i =>
      rw [holds] at ok
      refine ⟨u,ih h ?_ ok⟩
      intro j w h'
      by_cases he : i = j
      · simp [he] at h'
        subst w
        simp [Valuation.updTime, he]
      · simpa [Valuation.updTime, Ne.symm he] using ht j w (by simpa [he] using h')
    | msg x =>
      simp only [holds, List.any_eq_true, Bool.and_eq_true] at ok
      obtain ⟨t,_,hs,hp⟩ := ok
      refine ⟨t.inst σ,sort_ok hn fire.sorted hs,ih ?_ ht hp⟩
      intro y v he
      by_cases hxy : x = y
      · subst y
        simp at he
        subst v
        simpa [Valuation.updMsg] using (Semantics.EqE.refl (E := T.sig.equations) (t.inst σ))
      · simpa [Valuation.updMsg,Ne.symm hxy] using h y v (by simpa [hxy] using he)
  | _ => simp [holds] at ok

/-- Premise resolutions from proof branches and precomputed sources.
Producers come from the checked theory. -/
abbrev Paths := List (List String)

def advance (ps : Paths) (name : String) : Paths :=
  ps.filterMap fun path => match path with
    | [] => none
    | tag :: rest => if name == tag then some rest else none

def replay (T : Theory) (goal : Formula) : Nat → Paths → Semantics.Rule → Env → Times → Bool
  | 0, ps, r, ρ, ts => ps.contains [] && holds T.sig r ρ ts goal
  | fuel+1, ps, r, ρ, ts =>
    (ps.contains [] && holds T.sig r ρ ts goal) ||
    r.premises.any fun f =>
      let rest := advance ps f.name
      !rest.isEmpty && (T.producers f.name).all fun (parent, out) =>
        replay T goal fuel rest parent (transfer f.args out.args ρ) (earlier ts)

variable {ex : Execution FV PV T.sig.equations} {i : Nat} {goal : Formula} {ps : Paths}

theorem replay_sound (hn : TamarinDyLean.NatSyms T.sig)
    (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (fire : Execution.Fired T ex i r σ)
    (h : MessageInvariant.Agrees T.sig ρ σ θ.msg)
    (ht : TimesOk ↑(i + 1) times θ)
    {fuel : Nat} (ok : replay T goal fuel ps r ρ times) :
    Sat T.sig ex.trace θ goal := by
  induction fuel generalizing ps r ρ times i σ with
  | zero =>
    rw [replay, Bool.and_eq_true] at ok
    exact holds_sound hn (fire.firingAt valid) h ht ok.2
  | succ n ih =>
    simp only [replay, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at ok
    rcases ok with done | ⟨p,hp,_,all⟩
    · exact holds_sound hn (fire.firingAt valid) h ht done.2
    obtain ⟨⟨parent,out⟩,mem,τ,j,lt,prior,eq⟩ := fire.origin valid p hp
    have before : ((j+1 : Nat) : Rat) < ↑(i+1) := by exact_mod_cast Nat.succ_lt_succ lt
    exact ih prior (transfer_ok h (congrArg Semantics.Fact.args eq.symm))
      (earlier_ok ht before) (List.all_eq_true.mp all _ mem)

/-- Collect guards referring to one firing, retaining the argument order. -/
def guards (i : TimepointVar) : Formula → Option (List FactT)
  | .action a j => if i == j then some [a] else none
  | .and p q => return (← guards i p) ++ (← guards i q)
  | _ => none

/-- Propose a common timepoint. The guard checker must still validate
every conjunct and its polarity. -/
def anchor : Formula → Option TimepointVar
  | .action _ i | .not (.action _ i) => some i
  | .and p _ => anchor p
  | _ => none

theorem guard_actions {j : TimepointVar} {p : Formula} {as : List FactT}
    (hg : guards j p = some as) (hp : Sat T.sig tr θ p) :
    ∀ a ∈ as, tr.actionOccursAt (a.inst T.sig.equations θ.msg) (θ.time j) := by
  induction p generalizing as with
  | action a i =>
    simp [guards] at hg
    obtain ⟨rfl,rfl⟩ := hg
    simpa [Sat] using hp
  | and p q ih jh =>
    cases h₁ : guards j p <;> cases h₂ : guards j q <;> simp [guards,h₁,h₂] at hg
    subst as
    rw [Sat] at hp
    exact fun a ha => (List.mem_append.mp ha).elim (ih h₁ hp.1 a) (jh h₂ hp.2 a)
  | _ => simp [guards] at hg

def start (T : Theory) (ps : Paths) (ts : Times) (as : List FactT) (q : Formula) : Bool :=
  match as with
  | [] => false
  | a :: _ => (T.emitters a.name).all fun (r,_) =>
    (rows r as).all fun ys =>
      replay T q ((ps.map List.length).max?.getD 0) ps r (bind (args as) ys)
        ts

def check (T : Theory) (ps : Paths) : Formula → Bool
  | .all _ p => check T ps p
  | .imp p q => (anchor p).any fun i => (guards i p).any fun as => start T ps (fun j => if j = i then some .here else none) as q
  | _ => false

/-- A proof of simultaneous occurrence can identify several time variables
before replay starts. Each time binding must hold at the actual firing. -/
theorem start_sound (hn : TamarinDyLean.NatSyms T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {as : List FactT} (hc : start T ps times as goal)
    (acts : ∀ a ∈ as, tr.actionOccursAt (a.inst _ θ.msg) u)
    (ts : TimesOk u times θ) : Sat T.sig tr θ goal := by
  cases as with
  | nil => contradiction
  | cons a as =>
    obtain ⟨ex,hv,rfl⟩ := ht
    obtain ⟨⟨r,b⟩,hr,σ,i,fire,rfl,_⟩ :=
      Execution.fired_of_action (T := T) hv (acts a (by simp))
    obtain ⟨ys,hy,hbind⟩ := rows_complete (θ := θ.msg) (fire.firingAt hv) acts
    rw [start] at hc
    have allow := List.all_eq_true.mp hc _ hr
    exact replay_sound hn hv fire (bind_ok hbind) ts (List.all_eq_true.mp allow _ hy)

theorem models (hn : TamarinDyLean.NatSyms T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {p : Formula} (ok : check T ps p) : ∀ θ, Sat T.sig tr θ p := by
  induction p using check.induct with
  | case1 v p ih =>
    rw [check] at ok
    intro θ
    cases v with
    | msg x => exact fun _ _ => ih ok _
    | time i => exact fun _ => ih ok _
  | case2 p q =>
    simp only [check, Option.any_eq_true] at ok
    obtain ⟨j,_,as,hg,all⟩ := ok
    intro θ h
    refine start_sound hn ht all (guard_actions hg h) ?_
    intro k w hw
    simp at hw
    obtain ⟨rfl,rfl⟩ := hw
    rfl
  | case3 => simp [check] at ok

theorem sound {L : Lemma} (hn : TamarinDyLean.NatSyms T.sig)
    (hq : L.traceQuantifier = .allTraces)
    (ok : check T ps L.formula) : Semantics.Holds FV PV T L := by
  rw [Semantics.Holds,hq]
  exact fun _ ht θ _ => models hn ht.1 ok θ

end Tamarin.Cert.NatReplay
