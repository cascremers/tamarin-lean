import TamarinDyLean.Cert.ActionProjection

/-! A field may determine another through a projection established when
state is created. The consumer need not store both fields verbatim. It can
reconstruct them from the arguments of a premise. -/
namespace Tamarin.Cert.FunctionalDependency
open DY Tamarin.Semantics TamarinDyLean FieldPair
open ActionInvariant (slot fillArg)
set_option autoImplicit false

abbrev Action := Fact TheoryTerm

/-- Reconstruct expressions from a premise. A parent may also be a
single input of the expression used to compute the new key. -/
def selections (T : Theory) (c : Columns) : List Selection :=
  ((T.emitters c.name).flatMap fun (r,a) =>
    match read c a with
    | none => []
    | some (x,y) => r.premises.flatMap fun f =>
        let u := slot f.args x
        let v := slot f.args y
        if fillArg f.args v != y then [] else
        let inputs := (u.vars.filter (· < f.args.length)).map Term.var
        let keys := if fillArg f.args u == x then u :: inputs else inputs
        keys.map fun k => Selection.mk f.name k v).eraseDups

/-- A projection may first become visible either in the action or in a
producer of the state consumed by the action. These examples guide the
search. The final check considers every rule. -/
def examples (T : Theory) (c : Columns) (ss : List Selection) :=
  let direct := (T.emitters c.name).filterMap fun (r,a) =>
    (read c a).map fun xy => (r,xy)
  let inherited := ss.flatMap fun s => (T.producers s.name).map fun (r,f) =>
    (r,fillArg f.args s.left,fillArg f.args s.right)
  direct ++ inherited

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {sig : Signature}

/-! A projection that returns a distinguished constant can instead direct
the reader to a parent. At each leaf the selected value must be different
from that constant, by sort or a checked inequality restriction. -/

def disequality : Formula → Option String
  | .all (.msg a) (.all (.msg b) (.all (.time i)
      (.imp (.action f j) (.not (.eq x y))))) =>
    if a != b && a.sort == .msg && b.sort == .msg && i == j &&
        x == .var a && y == .var b && f == ⟨f.name,false,[x,y]⟩
    then some f.name else none
  | _ => none

def distinct (T : Theory) (r : Semantics.Rule) (y : TheoryTerm) (mark : String) :=
  (match y with | .var a => a.sort == .fresh | _ => false) ||
  (y.declared T.sig && (T.restrictions.filterMap disequality).any fun n =>
    r.actions.contains ⟨n,false,[y,.pub mark]⟩)

variable {T : Theory} {tr : Trace FV PV T.sig.equations}
  {i : Rat} {r : Semantics.Rule} {σ : GSubst FV PV} {mark : String}

omit [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] in
theorem disequality_sound {p : Formula} {n : String} {y : TheoryTerm}
    (fire : FiringAt T tr i r σ) (model : Models T.sig tr p)
    (h : disequality p = some n) (mem : (⟨n,false,[y,.pub mark]⟩ : Action) ∈ r.actions)
    (hy : (y.inst σ).Built T.sig) :
    ¬ Semantics.EqE T.sig.equations (y.inst σ) (.pub (PubConst.const mark)) := by
  unfold disequality at h
  split at h <;> try contradiction
  rename_i a b t f j x z
  split at h <;> try contradiction
  rename_i cond
  cases Option.some.inj h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at cond
  obtain ⟨⟨⟨⟨⟨⟨ne,ha⟩,hb⟩,rfl⟩,rfl⟩,rfl⟩,hf⟩ := cond
  have m := model ⟨σ,fun _ => i⟩ fire.sorted (y.inst σ) (by rw [ha]; exact hy)
    (.pub (PubConst.const mark)) (by rw [hb]; exact Msg.Built.pub _) i
  rw [hf] at m
  simp only [Sat, Fact.inst, Term.inst_var, List.map_cons, List.map_nil,
    Valuation.updTime,Valuation.updMsg,ne,ite_false,ite_true] at m
  apply m
  simpa [Fact.inst,Term.inst_pub] using fire.action _ mem

theorem distinct_sound (ok : SigOK T.sig) (adm : T.Admits tr)
    (fire : FiringAt T tr i r σ) {y : TheoryTerm} (h : distinct T r y mark) :
    vl T.sig id (y.inst σ) ≠ pvOf T.sig (PubConst.const mark) := by
  rcases Bool.or_eq_true_iff.mp h with fresh | guard
  · cases y with
    | var a =>
      have hf := fire.sorted a
      rw [show a.sort = .fresh by simpa using fresh] at hf
      obtain ⟨n,hn⟩ := hf
      obtain ⟨v,hv⟩ := pvOf_lit T.sig (PubConst.const mark)
      rw [Term.inst_var,hn,vl_fresh,hv]
      intro he
      have hm := congrArg (fun b => Literal.bytesToLiteral b : Bytes → Option ByteArray) he
      simp only [fv,ok.bytes.lit_rnd, Literal.bytesToLiteral_literalToBytes] at hm
      contradiction
    | _ => contradiction
  · simp only [Bool.and_eq_true,List.any_eq_true,List.mem_filterMap,List.contains_iff_mem] at guard
    obtain ⟨hd,n,⟨p,hp,he⟩,hm⟩ := guard
    have hy := Term.inst_built ok.natsyms fire.sorted y hd
    intro eq
    exact disequality_sound fire (adm p hp) he hm hy
      (Msg.cls_eq_iff.mp (ok.decides inj_id hy (.pub _) (by rw [vl_pub]; exact eq)))

structure Projection where
  path : List Nat
  fallback : Option (String × List Nat)

/-- Propose a fallback only where the projected value is a public constant
and the output is inherited from a premise. The parent path must recover
the key of that same premise. -/
def projections (T : Theory) (c : Columns) (ss : List Selection) :=
  let rows := examples T c ss
  let paths := (rows.flatMap fun (_,x,y) => ActionProjection.paths y x).eraseDups
  paths.flatMap fun p =>
    let choices := rows.flatMap fun (r,x,y) =>
      match SubtermInvariant.project T.sig p x with
      | some (.pub m) => r.premises.flatMap fun f => ss.flatMap fun s =>
          if f.name == s.name && y == fillArg f.args s.right then
            (ActionProjection.paths (fillArg f.args s.left) x).map (m, ·)
          else []
      | _ => []
    ⟨p,none⟩ :: choices.eraseDups.map fun alt => Projection.mk p (some alt)

def test (T : Theory) (p : Projection) (r : Semantics.Rule) : Test :=
  ⟨fun x y => SubtermInvariant.project T.sig p.path x == some y &&
      p.fallback.all fun (m,_) => distinct T r y m,
   fun x y u v => y == v && (x == u || p.fallback.any fun (m,q) =>
      SubtermInvariant.project T.sig p.path x == some (.pub m) &&
      SubtermInvariant.project T.sig q x == some u)⟩

def check (T : Theory) (a b : Action) (x y : TheoryTerm) :=
  x.declared T.sig && y.declared T.sig && a.name == b.name &&
  a.args.zipIdx.any fun (k,i) => b.args[i]? == some k &&
    a.args.zipIdx.any fun (v,j) => v == x && b.args[j]? == some y &&
      let c := Columns.mk a.name i j
      let ss := selections T c
      (projections T c ss).any fun p => FieldPair.checkBy T (test T p) c ss

/-- This relation is partial. Its two cases are disjoint, and each
recursive step follows a uniquely determined parent. -/
inductive Reads (sig : Signature) (p : Projection) : Bytes → Bytes → Prop
  | result {x y} : proj p.path x = some y →
      (∀ m q, p.fallback = some (m,q) → y ≠ pvOf sig (PubConst.const m)) → Reads sig p x y
  | parent {x y u m q} : p.fallback = some (m,q) →
      proj p.path x = some (pvOf sig (PubConst.const m)) → proj q x = some u →
      Reads sig p u y → Reads sig p x y

omit [Bytes.Has Random.BytesPart.Functor] in
theorem unique {p : Projection} {x y z : Bytes} (a : Reads sig p x y) (b : Reads sig p x z) :
    y = z := by
  induction a generalizing z with
  | result hy ne =>
    cases b with
    | result hz => exact Option.some.inj (hy.symm.trans hz)
    | parent hm hz => exact (ne _ _ hm (Option.some.inj (hy.symm.trans hz))).elim
  | parent hm hy hu _ ih =>
    cases b with
    | result hz ne => exact (ne _ _ hm (Option.some.inj (hz.symm.trans hy))).elim
    | parent hn _ hv prev =>
      cases Option.some.inj (hm.symm.trans hn)
      cases Option.some.inj (hu.symm.trans hv)
      exact ih prev

theorem valid (ok : SigOK T.sig) (adm : T.Admits tr) (p : Projection)
    (fire : FiringAt T tr i r σ) : ValidAt T.sig (test T p r) (Reads T.sig p) σ where
  direct := by
    intro x y h
    obtain ⟨hp,hd⟩ := Bool.and_eq_true_iff.mp h
    refine .result (SubtermInvariant.project_sound ok (beq_iff_eq.mp hp)) ?_
    intro m q hm
    apply distinct_sound ok adm fire
    simpa [hm] using hd
  transfer := by
    intro x y u v h prev
    simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Option.any_eq_true] at h
    obtain ⟨rfl, rfl | ⟨⟨m,q⟩,hnext,hmark,hparent⟩⟩ := h
    · exact prev
    refine .parent hnext ?_ (SubtermInvariant.project_sound ok hparent) prev
    simpa only [Term.inst_pub,vl_pub] using SubtermInvariant.project_sound (σ := σ) ok hmark

theorem sound {T : Theory} {tr : Trace FV PV T.sig.equations}
    (ok : SigOK T.sig) (ht : T.IsAdmissibleTrace tr)
    {θ : GSubst FV PV} (hθ : θ.RespectsSorts T.sig)
    {a b : Action} {i j : Rat} {x y : TheoryTerm}
    (ha : tr.actionOccursAt (a.inst _ θ) i) (hb : tr.actionOccursAt (b.inst _ θ) j)
    (hc : check T a b x y) :
    Semantics.EqE T.sig.equations (x.inst θ) (y.inst θ) := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨hx,hy⟩,hn⟩,⟨k,m⟩,hm,hk,⟨v,n⟩,hv,⟨rfl,hy'⟩,p,_,h⟩ := hc
  have l := FieldPair.soundBy ok ht.1 (valid ok ht.2 p)
    (List.mem_zipIdx_iff_getElem?.mp hm) (List.mem_zipIdx_iff_getElem?.mp hv) h ha
  rw [hn] at h
  have r := FieldPair.soundBy ok ht.1 (valid ok ht.2 p) hk hy' h hb
  exact Msg.cls_eq_iff.mp (ok.decides inj_id (Term.inst_built ok.natsyms hθ _ hx)
    (Term.inst_built ok.natsyms hθ _ hy) (unique l r))


end Tamarin.Cert.FunctionalDependency
