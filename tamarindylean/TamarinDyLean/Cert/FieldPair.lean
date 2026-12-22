import TamarinCertCore.ActionInvariant
import TamarinCertCore.MessageInvariant
import TamarinDyLean.Replay.Eval
import TamarinDyLean.Correspondence.Values

/-! Induction over pairs of fields. A producer establishes a relation directly
or transports one from a premise. Candidate generation is separate from the
closure check over all rules. -/
namespace Tamarin.Cert.FieldPair
open DY Tamarin.Semantics TamarinDyLean
set_option autoImplicit false

structure Columns where
  name : String
  left : Nat
  right : Nat
  deriving DecidableEq

def read {α : Type} (c : Columns) (f : Fact α) : Option (α × α) :=
  if c.name == f.name then do return (← f.args[c.left]?, ← f.args[c.right]?) else none

structure Test where
  direct : TheoryTerm → TheoryTerm → Bool
  supports : TheoryTerm → TheoryTerm → TheoryTerm → TheoryTerm → Bool

/-- Select two expressions from a fact. A single column is the special
case of a variable. More generally one can rebuild a value from several
fields, e.g. when a rule stores the inputs of a computation separately. -/
structure Selection where
  name : String
  left : ActionInvariant.Slot
  right : ActionInvariant.Slot
  deriving DecidableEq

def Columns.select (c : Columns) : Selection := ⟨c.name,.var c.left,.var c.right⟩

open ActionInvariant (fillArg groundArg fillArg_inst)

def preserves (pat : Test) (src dst : List Selection) (r : Semantics.Rule) :=
  (r.conclusions ++ r.actions).all fun f => dst.all fun c =>
    f.name != c.name ||
    let x := fillArg f.args c.left
    let y := fillArg f.args c.right
    pat.direct x y || r.premises.any fun g => src.any fun d =>
      g.name == d.name && pat.supports x y (fillArg g.args d.left) (fillArg g.args d.right)

/-- By default try every ordered pair of fields of each premise. -/
def pairs (T : Theory) :=
  (premiseFields T).flatMap fun (name, indices) =>
    indices.flatMap fun i => indices.map fun j => (Columns.mk name i j).select

/-- Keep a selection only when every producer establishes the relation
or inherits it from another surviving selection. -/
def checkBy (T : Theory) (pat : Semantics.Rule → Test) (c : Columns) (guesses : List Selection) :=
  let rules := T.protocolAndDeductionRules ++ [freshRule]
  let cs := pruneInvariant (guesses.insert c.select) fun cs d =>
    rules.all fun r => preserves (pat r) cs [d] r
  cs.contains c.select && rules.all fun r => preserves (pat r) cs cs r

def check (T : Theory) (pat : Test) (c : Columns) (guesses := pairs T) :=
  checkBy T (fun _ => pat) c guesses

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {sig : Signature} {σ : GSubst FV PV}

theorem node_value (ok : SigOK sig) {f : String} {xs : List TheoryTerm}
    (h : freeSym sig f && sig.hasSym f xs.length) :
    vl sig id ((Term.app f xs).inst σ) =
      node f (xs.map fun t => vl sig id (t.inst σ)) := by
  obtain ⟨hf,hs⟩ := Bool.and_eq_true_iff.mp h
  rw [Term.inst_app, vl_app ok.natsyms (by simpa using hs), app_of_freeSym sig hf, List.map_map]
  rfl

noncomputable def value (ok : SigOK sig) : MsgE FV PV sig.equations → Bytes :=
  Quotient.lift (vl sig id) (fun _ _ h => ok.respects inj_id (Msg.cls_eq_iff.mpr h))

omit [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] in
theorem read_inst (c : Columns) (f : Fact TheoryTerm) (E : List Equation) :
    read c (f.inst E σ) =
    (read c f).map fun (u,v) => ((u.inst σ).cls E, (v.inst σ).cls E) := by
  simp only [read, Fact.inst, List.getElem?_map]
  split <;> cases f.args[c.left]? <;> cases f.args[c.right]? <;> rfl

def holds (ok : SigOK sig) (R : Bytes → Bytes → Prop) (cols : List Selection)
    (f : GFact FV PV sig.equations) :=
  ∀ c ∈ cols, f.name = c.name →
    R (value ok (groundArg f.args c.left)) (value ok (groundArg f.args c.right))

theorem holds_inst {ok : SigOK sig} {R : Bytes → Bytes → Prop} {cs : List Selection}
    {f : Fact TheoryTerm} :
    holds ok R cs (f.inst _ σ) ↔
    ∀ c ∈ cs, f.name = c.name →
      R (vl sig id ((fillArg f.args c.left).inst σ))
        (vl sig id ((fillArg f.args c.right).inst σ)) := by
  unfold holds
  simp only [Fact.inst, ← fillArg_inst]
  rfl

/-- A rule-specific test may use its actions and trace restrictions.
Its correctness is needed for the actual substitution of the firing. -/
structure ValidAt (sig : Signature) (pat : Test) (R : Bytes → Bytes → Prop)
    (σ : GSubst FV PV) : Prop where
  direct : ∀ {x y}, pat.direct x y →
    R (vl sig id (x.inst σ)) (vl sig id (y.inst σ))
  transfer : ∀ {x y u v}, pat.supports x y u v →
    R (vl sig id (u.inst σ)) (vl sig id (v.inst σ)) →
    R (vl sig id (x.inst σ)) (vl sig id (y.inst σ))

variable {pat : Test} {R : Bytes → Bytes → Prop}

private theorem step (ok : SigOK sig) (sound : ValidAt sig pat R σ) {cols : List Selection}
    {r : Semantics.Rule} (h : preserves pat cols cols r)
    (pre : ∀ f ∈ r.premises, holds ok R cols (f.inst _ σ)) :
    ∀ f ∈ r.conclusions ++ r.actions, holds ok R cols (f.inst _ σ) := by
  intro f hf
  rw [holds_inst]
  intro c hc hn
  have rule := List.all_eq_true.mp (List.all_eq_true.mp h f hf) c hc
  simp only [hn, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at rule
  rcases rule with h | ⟨g,hg,d,hd,hname,hy⟩
  · exact sound.direct h
  · exact sound.transfer hy (holds_inst.mp (pre g hg) d hd hname)

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem soundBy {test : Semantics.Rule → Test} (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (valid : ∀ {i r σ}, FiringAt T tr i r σ → ValidAt T.sig (test r) R σ)
    {a : Fact TheoryTerm} {θ : GSubst FV PV} {i : Rat}
    {k j : Nat} {t u : TheoryTerm} {guesses : List Selection}
    (hk : a.args[k]? = some t) (hj : a.args[j]? = some u)
    (hc : checkBy T test ⟨a.name,k,j⟩ guesses) (ha : tr.actionOccursAt (a.inst _ θ) i) :
    R (vl T.sig id (t.inst θ)) (vl T.sig id (u.inst θ)) := by
  obtain ⟨ex,hv,rfl⟩ := ht
  simp only [checkBy, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at hc
  have inv := Execution.valid_action_invariant (T := T) hv (holds ok R _)
    (fun fire hr => step ok (valid (fire.firingAt hv)) (hc.2 _ hr)) ha
  have h := holds_inst.mp inv _ hc.1 rfl
  simpa only [Columns.select,fillArg,hk,hj,Option.getD_some] using h

theorem sound (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (valid : ∀ {σ}, ValidAt T.sig pat R σ) {a : Fact TheoryTerm} {θ : GSubst FV PV} {i : Rat}
    {k j : Nat} {t u : TheoryTerm} {guesses : List Selection}
    (hk : a.args[k]? = some t) (hj : a.args[j]? = some u)
    (hc : check T pat ⟨a.name,k,j⟩ guesses) (ha : tr.actionOccursAt (a.inst _ θ) i) :
    R (vl T.sig id (t.inst θ)) (vl T.sig id (u.inst θ)) := by
  exact soundBy (test := fun _ => pat) ok ht (fun _ => valid) hk hj hc ha

end Tamarin.Cert.FieldPair
