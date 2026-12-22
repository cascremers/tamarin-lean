import TamarinDyLean.Cert.SubtermInvariant

/-! An action field can determine another field. Look for a common
projection through free constructors, then check every producer on
both sides, even when the actions occur at different times. -/
namespace Tamarin.Cert.ActionProjection
open DY Tamarin.Semantics TamarinDyLean SubtermInvariant
set_option autoImplicit false

abbrev Action := Fact TheoryTerm

def projects (sig : Signature) (path : List Nat) (i j : Nat) (a : Action) : Bool :=
  a.args[i]?.any fun x => a.args[j]?.any fun y => project sig path x == some y

def paths (target : TheoryTerm) (t : TheoryTerm) : List (List Nat) :=
  if t == target then [[]] else
  match t with
  | .app _ xs => xs.attach.zipIdx.flatMap fun (⟨u,_⟩,i) => (paths target u).map (i :: ·)
  | _ => []

def determines (T : Theory) (a : Action) (x k : TheoryTerm) (p : List Nat) :=
  a.args.zipIdx.any fun (v,i) => v == k && a.args.zipIdx.any fun (w,j) =>
    w == x && (T.emitters a.name).all fun e => projects T.sig p i j e.2

/-- One emitter suffices to propose a path. Only `determines` checks it. -/
def candidates (T : Theory) (a b : Action) (x : TheoryTerm) : List (TheoryTerm × List Nat) :=
  (T.emitters a.name).head?.toList.flatMap fun (_,e) =>
    a.args.zipIdx.flatMap fun (k,i) =>
      if !b.args.contains k then [] else
      a.args.zipIdx.flatMap fun (w,j) =>
        if w != x then [] else
        match e.args[i]?, e.args[j]? with
        | some s, some t => (paths t s).map (k, ·)
        | _, _ => []

def check (T : Theory) (a b : Action) (x y : TheoryTerm) : Bool :=
  x.declared T.sig && y.declared T.sig &&
  (candidates T a b x).any fun (k,p) => determines T a x k p && determines T b y k p

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {T : Theory} {tr : Trace FV PV T.sig.equations}
  {θ : GSubst FV PV} {i j : Rat} {a b : Action} {x y k : TheoryTerm} {p : List Nat}

theorem projected (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (ha : tr.actionOccursAt (a.inst _ θ) i) (hc : determines T a x k p) :
    proj p (vl T.sig id (k.inst θ)) = some (vl T.sig id (x.inst θ)) := by
  obtain ⟨ex,hv,rfl⟩ := ht
  obtain ⟨e,he,σ,_,_,_,eq⟩ := Execution.fired_of_action (T := T) hv ha
  simp only [determines,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hc
  obtain ⟨⟨_,m⟩,hm,rfl,⟨_,n⟩,hn,rfl,h⟩ := hc
  have hp := h e he
  simp only [projects, Option.any_eq_true, beq_iff_eq] at hp
  obtain ⟨u,hu,v,hv',hp⟩ := hp
  have arg {q : Nat} {s t : TheoryTerm} (hs : a.args[q]? = some s) (ht : e.2.args[q]? = some t) :
      vl T.sig id (t.inst σ) = vl T.sig id (s.inst θ) := by
    apply ok.respects inj_id
    simpa [Fact.inst,hs,ht] using congrArg (fun f => f.args[q]?) eq
  rw [← arg (List.mem_zipIdx_iff_getElem?.mp hm) hu, ← arg (List.mem_zipIdx_iff_getElem?.mp hn) hv']
  exact project_sound ok hp

theorem sound (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    (hθ : θ.RespectsSorts T.sig) (ha : tr.actionOccursAt (a.inst _ θ) i)
    (hb : tr.actionOccursAt (b.inst _ θ) j) (hc : check T a b x y) :
    Semantics.EqE T.sig.equations (x.inst θ) (y.inst θ) := by
  simp only [check, Bool.and_eq_true, List.any_eq_true] at hc
  obtain ⟨⟨hx,hy⟩,⟨k,p⟩,_,h₁,h₂⟩ := hc
  apply Msg.cls_eq_iff.mp
  apply ok.decides inj_id (Term.inst_built ok.natsyms hθ x hx) (Term.inst_built ok.natsyms hθ y hy)
  exact Option.some.inj ((projected ok ht ha h₁).symm.trans (projected ok ht hb h₂))

end Tamarin.Cert.ActionProjection
