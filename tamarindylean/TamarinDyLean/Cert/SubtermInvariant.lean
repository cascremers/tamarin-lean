import TamarinDyLean.ProtocolProofs.ApplicationOrder
import TamarinDyLean.Cert.FieldPair

/-! Prove strict or inclusive subterm relations between arguments of an action.
A rule can establish the relation directly, copy the arguments from a
premise, or wrap the larger argument in free constructors. A path through
free constructors on the first argument selects the smaller value. -/
namespace Tamarin.Cert.SubtermInvariant
open FieldPair DY Tamarin.Semantics TamarinDyLean
set_option autoImplicit false

/-- Follow a projection only through declared constructors whose evaluation
preserves the node and all its arguments. -/
def project (sig : Signature) : List Nat → TheoryTerm → Option TheoryTerm
  | [], t => some t
  | i :: path, .app f xs =>
    if freeSym sig f && sig.hasSym f xs.length then xs[i]?.bind (project sig path) else none
  | _, _ => none

def below (sig : Signature) (x : TheoryTerm) : TheoryTerm → Bool
  | .app f xs => freeSym sig f && sig.hasSym f xs.length &&
    xs.attach.any fun ⟨y,_⟩ => x == y || below sig x y
  | _ => false

/-- Extract a field along a constructor path, then apply a one-variable
    expression to it. The right field may grow along a premise edge. -/
structure Pattern where
  path : List Nat
  expr : TheoryTerm
  inclusive : Bool

def direct (sig : Signature) (p : Pattern) (x y : TheoryTerm) :=
  (project sig p.path x).any fun t =>
    let u := p.expr.substF (fun _ => t)
    below sig u y || (p.inclusive && u == y)

def supports (sig : Signature) (x y u v : TheoryTerm) :=
  x == u && (y == v || below sig v y)

def test (sig : Signature) (p : Pattern) : Test :=
  ⟨direct sig p, supports sig⟩

/-- A bare variable simply returns its input. To evaluate a compound
expression on an arbitrary projected field we cannot assume that field
is a well-sorted number. -/
def acceptsField : TheoryTerm → Bool
  | .var _ => true
  | t => t.vars.all fun v => v.sort != .nat

def check (T : Theory) (a : Fact TheoryTerm) (lhs y : TheoryTerm) (inclusive : Bool) :=
  subtermInFragment T.sig && Term.declared T.sig lhs && Term.declared T.sig y &&
  lhs.vars.any fun x => acceptsField lhs && lhs.vars.all (· == x) &&
    a.args.zipIdx.any fun (t,i) => (Term.pathTo T.sig x t).any fun path =>
      a.args.zipIdx.any fun (u,j) =>
        u == y && project T.sig path t == some (.var x) &&
          let c : Columns := ⟨a.name,i,j⟩
          let p := Pattern.mk path lhs inclusive
          FieldPair.check T (test T.sig p) c

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {sig : Signature} {σ : GSubst FV PV}

theorem project_sound (ok : SigOK sig) {p : List Nat} {a b : TheoryTerm}
    (h : project sig p a = some b) :
    proj p (vl sig id (a.inst σ)) = some (vl sig id (b.inst σ)) := by
  induction p generalizing a with
  | nil => simp only [project, Option.some.injEq] at h; simp [proj,h]
  | cons i p ih =>
    cases a with
    | app f xs =>
      by_cases hf : (freeSym sig f && sig.hasSym f xs.length) = true
      · cases hi : xs[i]? with
        | none => simp [project, hf, hi] at h
        | some t =>
          simp [project, hf, hi] at h
          rw [node_value ok hf]
          simpa [proj, node_view, hi] using ih h
      · simp [project, hf] at h
    | _ => simp [project] at h

omit [Bytes.Has Random.BytesPart.Functor] in
private theorem trans {x y z : Bytes} (h : subtermOf sig x y) (h' : subtermOf sig y z) :
    subtermOf sig x z := by
  unfold subtermOf at *
  split <;> split <;> rename_i h₁ h₂ <;>
    simp only [h₁,h₂,↓reduceIte] at h h' ⊢ <;> exact .trans h h'

theorem below_order (ok : SigOK sig) {x t : TheoryTerm} (h : below sig x t) :
    ApplicationOrder.Below (vl sig id (x.inst σ)) (vl sig id (t.inst σ)) := by
  induction t using Term.evInd with
  | happ f xs ih =>
    rw [below, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hf, ⟨u,hu⟩, _, he⟩ := h
    rw [node_value ok hf]
    have arg := ApplicationOrder.childOfNode (f := f)
      (List.mem_map_of_mem (f := fun t : TheoryTerm => vl sig id (t.inst σ)) hu)
    rcases Bool.or_eq_true_iff.mp he with hx | hb
    · rw [beq_iff_eq.mp hx]; exact .single arg
    · exact .tail (ih u hu hb) arg
  | _ => simp [below] at h

omit [Bytes.Has Random.BytesPart.Functor] in
theorem of_order {x y : Bytes} (h : ApplicationOrder.Below x y) : subtermOf sig x y := by
  have child : ∀ {a b : Bytes}, ApplicationOrder.Child a b → subtermOf sig a b := by
    rintro a b ⟨v,hv,hm⟩
    rw [eq_node_of_view' hv]
    unfold subtermOf
    split <;> split <;> exact .arg (node_view _ _) hm
  induction h with
  | single h => exact child h
  | tail _ h ih => exact trans ih (child h)

private theorem below_sound (ok : SigOK sig) {x t : TheoryTerm} (h : below sig x t) :
    subtermOf sig (vl sig id (x.inst σ)) (vl sig id (t.inst σ)) :=
  of_order (below_order ok h)

private def related (sig : Signature) (pat : Pattern) (x y : Bytes) :=
  ∃ b, proj pat.path x = some b ∧
    (subtermOf sig (pat.expr.ev sig (fun _ => b)) y ∨
      (pat.inclusive ∧ pat.expr.ev sig (fun _ => b) = y))

private theorem applyField (ok : SigOK sig) (e : TheoryTerm) (hd : e.declared sig)
    (hn : acceptsField e) (u : M) :
    e.ev sig (fun _ => vl sig id u) = vl sig id (e.inst (fun _ => u)) := by
  cases e with
  | var => rfl
  | fresh | pub | app =>
    simp only [acceptsField, List.all_eq_true, bne_iff_ne] at hn
    exact Term.vl_inst ok.natsyms (fun _ => u) _ hd fun v hv h => False.elim (hn v hv h)

private theorem valid (ok : SigOK sig) {pat : Pattern}
    (hd : pat.expr.declared sig) (hn : acceptsField pat.expr) :
    ValidAt sig (test sig pat) (related sig pat) σ where
  direct := by
    intro x y rule
    simp only [test,direct,Option.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at rule
    obtain ⟨t,hp,ht⟩ := rule
    refine ⟨_,project_sound ok hp,?_⟩
    rw [applyField ok _ hd hn (t.inst σ),
        ← Term.inst_comp (s := fun _ => t)]
    rcases ht with lt | ⟨inc,eq⟩
    · exact Or.inl (below_sound ok lt)
    · exact Or.inr ⟨inc,by rw [eq]⟩
  transfer := by
    intro x y u v h prev
    simp only [test,supports,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    obtain ⟨rfl,hy⟩ := h
    obtain ⟨w,hw,hs⟩ := prev
    refine ⟨w,hw,?_⟩
    rcases hy with rfl | below'
    · exact hs
    · left
      rcases hs with lt | ⟨_,eq⟩
      · exact trans lt (below_sound ok below')
      · rw [eq]; exact below_sound ok below'

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem sound (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {a : Fact TheoryTerm} {θ : GSubst FV PV} (hθ : θ.RespectsSorts T.sig)
    {lhs y : TheoryTerm} {inclusive : Bool} {i : Rat}
    (hc : check T a lhs y inclusive) (ha : tr.actionOccursAt (a.inst _ θ) i) :
    Subterm T.sig (lhs.inst θ) (y.inst θ) ∨
      (inclusive ∧ Semantics.EqE T.sig.equations (lhs.inst θ) (y.inst θ)) := by
  simp only [check, Bool.and_eq_true, List.any_eq_true, Option.any_eq_true,
    beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hfrag,hx⟩,hy⟩,x,_,⟨hn,hall⟩,⟨t,k⟩,hk,path,_,⟨u,j⟩,hj,⟨rfl,hproj⟩,hc⟩ := hc
  obtain ⟨v,hv',hs⟩ := FieldPair.sound ok ht (valid ok hx hn)
    (List.mem_zipIdx_iff_getElem?.mp hk) (List.mem_zipIdx_iff_getElem?.mp hj) hc ha
  have eq := project_sound (σ := θ) ok hproj
  change proj path (vl T.sig id (t.inst θ)) = some v at hv'
  rw [hv', Option.some.injEq, Term.inst_var] at eq
  subst v
  have hev : lhs.ev T.sig (fun _ => vl T.sig id (θ x)) = vl T.sig id (lhs.inst θ) := by
    rw [applyField ok lhs hx hn]
    exact congrArg (vl T.sig id) (Term.inst_congr_vars lhs fun v hv => by rw [hall v hv])
  have bl := Term.inst_built ok.natsyms hθ lhs hx
  have br := Term.inst_built ok.natsyms hθ u hy
  rcases hs with lt | ⟨inc,eq⟩
  · left
    apply (ok.subterm hfrag inj_id bl br).mp
    rw [← hev]
    exact lt
  · right
    refine ⟨inc,Msg.cls_eq_iff.mp (ok.decides inj_id bl br ?_)⟩
    rw [← hev]
    exact eq

end Tamarin.Cert.SubtermInvariant
