import TamarinDyLean.Cert.FieldPair

/-! Recover a field through an unbounded number of constructor layers.
Two fields may start as distinct constructors on the same arguments.
When one field grows, a fixed argument position carries the old value.
The stopping constructor must be distinct from every traversed layer. -/
namespace Tamarin.Cert.ConstructorFlow
open DY Tamarin.Semantics TamarinDyLean FieldPair
set_option autoImplicit false

structure Path where
  stop : String
  result : String
  index : Nat
  deriving DecidableEq

def base (sig : Signature) (p : Path) (y : TheoryTerm) : TheoryTerm → Bool
  | .app f xs => f == p.stop && freeSym sig f && sig.hasSym f xs.length &&
      freeSym sig p.result && sig.hasSym p.result xs.length && y == .app p.result xs
  | _ => false

def follows (sig : Signature) (p : Path) (here : TheoryTerm → Bool) (t : TheoryTerm) : Bool :=
  here t || match t with
    | .app f xs => f != p.stop && freeSym sig f && sig.hasSym f xs.length &&
      xs.attach.zipIdx.any fun (⟨u,_⟩,i) => i == p.index && follows sig p here u
    | _ => false

def test (sig : Signature) (p : Path) : Test :=
  ⟨fun x y => follows sig p (base sig p y) x,
   fun x y u v => y == v && follows sig p (· == u) x⟩

variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor] {sig : Signature} {p : Path}

inductive Reads (p : Path) : Bytes → Bytes → Prop
  | root (xs : List Bytes) : Reads p (node p.stop xs) (node p.result xs)
  | wrap {f : String} {xs : List Bytes} {u y : Bytes} :
      f ≠ p.stop → xs[p.index]? = some u → Reads p u y → Reads p (node f xs) y

omit [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor] in
theorem unique {x y z : Bytes} (a : Reads p x y) (b : Reads p x z) : y = z := by
  induction a generalizing z with
  | root xs =>
    generalize he : node p.stop xs = k at b
    cases b with
    | root => rw [(node_inj he).2]
    | wrap h => exact (h (node_inj he).1.symm).elim
  | @wrap f xs u y ne hu _ ih =>
    generalize he : node f xs = k at b
    cases b with
    | root => exact (ne (node_inj he).1).elim
    | wrap _ hv r =>
      rw [← (node_inj he).2,hu] at hv
      cases Option.some.inj hv
      exact ih r

theorem follows_sound (ok : SigOK sig) {σ : GSubst FV PV} {y : Bytes}
    {here : TheoryTerm → Bool}
    (leaf : ∀ t, here t → Reads p (vl sig id (t.inst σ)) y)
    {t : TheoryTerm} (h : follows sig p here t) : Reads p (vl sig id (t.inst σ)) y := by
  induction t using Term.evInd with
  | happ f xs ih =>
    rw [follows, Bool.or_eq_true] at h
    rcases h with h | h
    · exact leaf _ h
    simp only [Bool.and_eq_true,bne_iff_ne,List.any_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨ne,hf⟩,ha⟩,⟨⟨u,hu⟩,i⟩,mem,rfl,h⟩ := h
    rw [node_value ok (Bool.and_eq_true_iff.mpr ⟨hf,ha⟩)]
    refine Reads.wrap ne ?_ (ih u hu h)
    have hm := List.mem_zipIdx_iff_getElem?.mp mem
    have eq : (xs.attach.map Subtype.val)[p.index]? = some u := by
      rw [List.getElem?_map]; exact congrArg (Option.map Subtype.val) hm
    have hu' : xs[p.index]? = some u := by simpa using eq
    simp [hu']
  | _ => apply leaf; simpa [follows] using h

theorem valid (ok : SigOK sig) (p : Path) {σ : GSubst FV PV} :
    ValidAt sig (test sig p) (Reads p) σ where
  direct := by
    intro x y h
    refine follows_sound ok ?_ h
    intro t ht
    cases t with
    | app f xs =>
      simp only [base,Bool.and_eq_true,beq_iff_eq] at ht
      obtain ⟨⟨⟨⟨⟨rfl,hf⟩,ha⟩,hg⟩,hb⟩,rfl⟩ := ht
      rw [node_value ok (Bool.and_eq_true_iff.mpr ⟨hf,ha⟩),
          node_value ok (Bool.and_eq_true_iff.mpr ⟨hg,hb⟩)]
      exact .root _
    | _ => contradiction
  transfer := by
    intro x y u v h prev
    obtain ⟨rfl,hw⟩ := show y = v ∧ follows sig p (· == u) x by simpa [test] using h
    exact follows_sound ok (fun t ht => by rw [beq_iff_eq.mp ht]; exact prev) hw

abbrev Action := Fact TheoryTerm

/-- Only emitters with common argument lists suggest constructors. All
producers of each inferred column pair must pass the independent check. -/
def proposals (T : Theory) (c : Columns) : List Path :=
  let width := T.sig.funs.foldl (fun n f => max n f.arity) 0
  ((T.emitters c.name).flatMap fun (_,f) =>
    match read c f with
    | some (.app a xs,.app b ys) =>
      if xs == ys then (List.range width).map (Path.mk a b) else []
    | _ => []).eraseDups

def check (T : Theory) (a b : Action) (x y : TheoryTerm) :=
  x.declared T.sig && y.declared T.sig && a.name == b.name &&
  a.args.zipIdx.any fun (k,i) => b.args[i]? == some k &&
    a.args.zipIdx.any fun (v,j) => v == x && b.args[j]? == some y &&
      let c := Columns.mk a.name i j
      (proposals T c).any fun p => FieldPair.check T (test T.sig p) c

theorem sound {T : Theory} {tr : Trace FV PV T.sig.equations}
    (ok : SigOK T.sig) (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {θ : GSubst FV PV} (hθ : θ.RespectsSorts T.sig)
    {a b : Action} {i j : Rat} {x y : TheoryTerm}
    (ha : tr.actionOccursAt (a.inst _ θ) i) (hb : tr.actionOccursAt (b.inst _ θ) j)
    (hc : check T a b x y) :
    Semantics.EqE T.sig.equations (x.inst θ) (y.inst θ) := by
  simp only [check,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨hx,hy⟩,hn⟩,⟨k,m⟩,hm,hk,⟨v,n⟩,hv,⟨rfl,hy'⟩,p,_,h⟩ := hc
  have l := FieldPair.sound ok ht (valid ok p)
    (List.mem_zipIdx_iff_getElem?.mp hm) (List.mem_zipIdx_iff_getElem?.mp hv) h ha
  rw [hn] at h
  have r := FieldPair.sound ok ht (valid ok p) hk hy' h hb
  exact Msg.cls_eq_iff.mp (ok.decides inj_id (Term.inst_built ok.natsyms hθ _ hx)
    (Term.inst_built ok.natsyms hθ _ hy) (unique l r))

end Tamarin.Cert.ConstructorFlow
