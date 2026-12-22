import TamarinDyLean.ProtocolProofs.Transcript
import TamarinDyLean.ProtocolProofs.NamedInvariant
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace TamarinDyLean.Transcript
open DY Tamarin Tamarin.Semantics GroundExecution TaggedColumns
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A rule may name several tagged slots and leave the rest in one variable. -/
inductive Pattern where
  | field (key : String) (data : TheoryTerm)
  | rest (term : TheoryTerm)
  | add (a b : Pattern)

namespace Pattern
def read : TheoryTerm → Pattern
  | .app "union" [a,b] => .add (read a) (read b)
  | .app "pair" [.pub k,v] => .field k v
  | t => .rest t

def source : Pattern → TheoryTerm
  | .field k v => .app "pair" [.pub k,v]
  | .rest t => t
  | .add a b => .app "union" [a.source,b.source]

def fields : Pattern → List (String × TheoryTerm)
  | .field k v => [(k,v)]
  | .rest _ => []
  | .add a b => a.fields ++ b.fields

def residual : Pattern → List TheoryTerm
  | .field .. => []
  | .rest t => [t]
  | .add a b => a.residual ++ b.residual

def rooted : Pattern → Bool | .add .. => true | _ => false

def declared (sig : Signature) : Pattern → Bool
  | .field _ t | .rest t => t.declared sig
  | .add a b => a.declared sig && b.declared sig

variable {T : Theory}

private def env (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (t : TheoryTerm) :
    Value T.sig :=
  if h : t.declared T.sig then ⟨t.inst σ,T.built_term L.ok.natsyms hσ t h⟩ else .pub ""

def eval (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) : Pattern → Value T.sig
  | .field k v => pair L k (env L σ hσ v)
  | .rest t => env L σ hσ t
  | .add a b => join L (eval L σ hσ a) (eval L σ hσ b)

private theorem agrees (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (p : Pattern)
    (ok : p.declared T.sig = true) : (p.eval L σ hσ).term = p.source.inst σ := by
  induction p with
  | rest t => simp [eval,source,env,declared] at ok ⊢; simp [ok]
  | field k t =>
    change Term.app "pair" [.pub k.toUTF8,(env L σ hσ t).term] = .app "pair" [.pub k.toUTF8,t.inst σ]
    simp [env,show t.declared T.sig = true from ok]
  | add a b ia ib =>
    change Term.app "union" [(a.eval L σ hσ).term,(b.eval L σ hσ).term] =
      .app "union" [a.source.inst σ,b.source.inst σ]
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    rw [ia ha,ib hb]

private abbrev pack (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig)
    (v : String × TheoryTerm) := (codec T.sig).pack v.1 (env L σ hσ v.2)

private theorem ordered_parts (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (p : Pattern) :
    Parts L (p.eval L σ hσ) ((p.fields.map (pack L σ hσ)) ++
      p.residual.flatMap (fun t => flat L ((env L σ hσ t).term.cls T.sig.equations))) := by
  induction p with
  | field k v => exact Parts.field L k _
  | rest t => simpa [eval,fields,residual] using Parts.rest L (env L σ hσ t)
  | add a b ia ib =>
    have h := (Parts.add L ia ib).perm
    constructor
    simp only [fields,residual,List.map_append,List.flatMap_append,List.append_assoc]
    simp only [List.append_assoc] at h
    exact h.trans ((List.perm_append_comm_assoc ..).append_left _)

private theorem root (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) {p : Pattern}
    (h : p.rooted = true) : Root L ((p.eval L σ hσ).term.cls T.sig.equations) := by
  cases p <;> first | contradiction | exact root_join L _ _

private theorem formed (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (p : Pattern) :
    ∀ x ∈ p.fields.map (pack L σ hσ), (codec T.sig).present x := by
  rintro _ hx
  obtain ⟨⟨k,v⟩,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨k,env L σ hσ v,rfl⟩

private theorem keys (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (p : Pattern) :
    (p.fields.map (pack L σ hσ)).map (codec T.sig).key = (p.fields.map Prod.fst).map some := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  exact Codec.key_pack ..

/-- Recover a named field in the flattened multiset of a concrete source term. -/
theorem field_mem (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig)
    (t : TheoryTerm) (reconstruct : (read t).source = t) (dec : (read t).declared T.sig = true)
    (k : String) (v : TheoryTerm) (declared : v.declared T.sig = true) (mem : (k,v) ∈ (read t).fields) :
    (codec T.sig).pack k ⟨v.inst σ,T.built_term L.ok.natsyms hσ v declared⟩ ∈ flat L ((t.inst σ).cls T.sig.equations) := by
  let p := read t
  have eq := (agrees L σ hσ p dec).trans (congrArg (Term.inst σ) reconstruct)
  rw [← eq]
  apply (ordered_parts L σ hσ p).perm.mem_iff.mpr
  apply List.mem_append_left
  have hit := List.mem_map_of_mem (f := pack L σ hσ) mem
  simpa only [pack,env,declared,dif_pos] using hit

/-- A tagged payload in the residual multiset survives an update of other fields. -/
theorem carry_field (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) {a b : TheoryTerm}
    (asrc : (read a).source = a) (bsrc : (read b).source = b)
    (ad : (read a).declared T.sig = true) (bd : (read b).declared T.sig = true)
    (same : (read a).residual = (read b).residual)
    (k : String) (v : Value T.sig) (untouched : k ∉ (read a).fields.map Prod.fst)
    (old : (codec T.sig).pack k v ∈ flat L ((a.inst σ).cls T.sig.equations)) :
    (codec T.sig).pack k v ∈ flat L ((b.inst σ).cls T.sig.equations) := by
  have ea := (agrees L σ hσ (read a) ad).trans (congrArg (Term.inst σ) asrc)
  have eb := (agrees L σ hσ (read b) bd).trans (congrArg (Term.inst σ) bsrc)
  rw [← ea] at old
  rw [← eb]
  rcases List.mem_append.mp ((ordered_parts L σ hσ (read a)).perm.mem_iff.mp old) with localField | residual
  · obtain ⟨⟨label,payload⟩,mem,equal⟩ := List.mem_map.mp localField
    have name := (codec T.sig).distinguish equal
    exact False.elim (untouched (name ▸ List.mem_map_of_mem (f := Prod.fst) mem))
  · apply (ordered_parts L σ hσ (read b)).perm.mem_iff.mpr
    exact List.mem_append_right _ (same ▸ residual)

/-- Two occurrences with the same tag in one well-formed multiset record carry equivalent payloads. -/
theorem field_eq (L : Laws T.sig) {tags : List String} (unique : tags.Nodup) {q : Q T.sig}
    (record : Record L tags q) {k : String} {x y : Value T.sig}
    (hx : (codec T.sig).pack k x ∈ flat L q) (hy : (codec T.sig).pack k y ∈ flat L q) :
    x.term.cls T.sig.equations = y.term.cls T.sig.equations := by
  have same := record.1.packed_unique unique hx hy
  exact L.ok.decides inj_id x.built y.built (List.cons.inj (List.cons.inj (node_inj same).2).2).1

def base (sig : Signature) (tags : List String) (t : TheoryTerm) : Bool :=
  let p := read t
  p.source == t && p.declared sig && p.rooted && p.residual.isEmpty && decide ((p.fields.map Prod.fst).Perm tags)

theorem base_sound (L : Laws T.sig) {tags t} (ok : base T.sig tags t = true)
    (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) : Record L tags ((t.inst σ).cls T.sig.equations) := by
  let p := read t
  change ((((_ && _) && _) && _) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨src,dec⟩,rt⟩,empty⟩,perm⟩ := ok
  have eq := agrees L σ hσ p dec
  rw [show p.source = t from src] at eq
  rw [← eq]
  have parts := ordered_parts L σ hσ p
  rw [show p.residual = [] from empty] at parts
  simp only [List.flatMap_nil,List.append_nil] at parts
  apply record_of_parts L parts _ (root L σ hσ rt)
  exact ⟨(keys L σ hσ p) ▸ perm.map some,formed L σ hσ p⟩

def replace (sig : Signature) (a b : TheoryTerm) : Bool :=
  let p := read a
  let q := read b
  p.source == a && q.source == b && p.declared sig && q.declared sig && q.rooted &&
    p.residual == q.residual && decide ((q.fields.map Prod.fst).Perm (p.fields.map Prod.fst))

theorem replace_sound (L : Laws T.sig) {tags a b} (ok : replace T.sig a b = true)
    (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig) (h : Record L tags ((a.inst σ).cls T.sig.equations)) :
    Record L tags ((b.inst σ).cls T.sig.equations) := by
  let p := read a
  let q := read b
  change ((((((_ && _) && _) && _) && _) && _) && _) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨asrc,bsrc⟩,ad⟩,bd⟩,rt⟩,same⟩,perm⟩ := ok
  have ea := agrees L σ hσ p ad
  have eb := agrees L σ hσ q bd
  rw [show p.source = a from asrc] at ea
  rw [show q.source = b from bsrc] at eb
  rw [← ea] at h
  rw [← eb]
  have pa := ordered_parts L σ hσ p
  rw [show p.residual = q.residual from same] at pa
  exact update L h pa (ordered_parts L σ hσ q) (by rw [keys,keys]; exact perm.map some)
    (formed L σ hσ q) (root L σ hσ rt)

/-- The two source records differ at one known slot. The remaining explicit
fields may be listed in different orders, as may the unions themselves. -/
def edits (sig : Signature) (a b : TheoryTerm) (k : String) (x y : TheoryTerm) : Bool :=
  let p := read a
  let q := read b
  let rest := p.fields.erase (k,x)
  decide (p.source = a ∧ q.source = b ∧ p.declared sig = true ∧ q.declared sig = true ∧
    q.rooted = true ∧ p.residual = q.residual ∧ p.fields.Perm ((k,x) :: rest) ∧
    q.fields.Perm ((k,y) :: rest))

private theorem split_edit (L : Laws T.sig) (σ : GSubst FV PV) (hσ : σ.RespectsSorts T.sig)
    {a b k x y} (check : edits T.sig a b k x y = true) :
    Root L ((b.inst σ).cls T.sig.equations) ∧ ∃ rest,
      (flat L ((a.inst σ).cls T.sig.equations)).Perm (pack L σ hσ (k,x) :: rest) ∧
      (flat L ((b.inst σ).cls T.sig.equations)).Perm (pack L σ hσ (k,y) :: rest) := by
  obtain ⟨asrc,bsrc,ad,bd,rt,res,old,new⟩ := of_decide_eq_true check
  have ea := (agrees L σ hσ (read a) ad).trans (congrArg (Term.inst σ) asrc)
  have eb := (agrees L σ hσ (read b) bd).trans (congrArg (Term.inst σ) bsrc)
  rw [← ea,← eb]
  refine ⟨root L σ hσ rt,((read a).fields.erase (k,x)).map (pack L σ hσ) ++
    (read a).residual.flatMap (fun t => flat L ((env L σ hσ t).term.cls T.sig.equations)),?_,?_⟩
  · exact (ordered_parts L σ hσ (read a)).perm.trans ((old.map (pack L σ hσ)).append_right _)
  · have hb := (ordered_parts L σ hσ (read b)).perm.trans ((new.map (pack L σ hσ)).append_right _)
    rw [← res] at hb
    exact hb

/-- Making the same one-field edit to two equivalent authenticated records
produces equivalent updated records, including when residuals are session variables. -/
theorem edit_congr (L : Laws T.sig) {σ τ : GSubst FV PV}
    (sa : σ.RespectsSorts T.sig) (sb : τ.RespectsSorts T.sig)
    {a b c d k x y u v} (left : edits T.sig a b k x y = true) (right : edits T.sig c d k u v = true)
    (decl : x.declared T.sig = true ∧ y.declared T.sig = true ∧ u.declared T.sig = true ∧ v.declared T.sig = true)
    (same : (a.inst σ).cls T.sig.equations = (c.inst τ).cls T.sig.equations)
    (before : (x.inst σ).cls T.sig.equations = (u.inst τ).cls T.sig.equations)
    (after : (y.inst σ).cls T.sig.equations = (v.inst τ).cls T.sig.equations) :
    (b.inst σ).cls T.sig.equations = (d.inst τ).cls T.sig.equations := by
  obtain ⟨rb,as,pa,pb⟩ := split_edit L σ sa left
  obtain ⟨rd,cs,pc,pd⟩ := split_edit L τ sb right
  have old := packed_congr L k (x := env L σ sa x) (y := env L τ sb u)
    (by simpa only [env,decl.1,decl.2.2.1,dif_pos] using before)
  have new := packed_congr L k (x := env L σ sa y) (y := env L τ sb v)
    (by simpa only [env,decl.2.1,decl.2.2.2,dif_pos] using after)
  change pack L σ sa (k,x) = pack L τ sb (k,u) at old
  change pack L σ sa (k,y) = pack L τ sb (k,v) at new
  rw [same,old] at pa
  have rest : as.Perm cs := (pa.symm.trans pc).cons_inv
  rw [new] at pb
  have built {s t k l m} (h : edits T.sig s t k l m = true) {ξ : GSubst FV PV} (st : ξ.RespectsSorts T.sig) :
      (t.inst ξ).Built T.sig := by
    obtain ⟨_,src,_,dec,_⟩ := of_decide_eq_true h
    rw [← (agrees L ξ st (read t) dec).trans (congrArg (Term.inst ξ) src)]
    exact ((read t).eval L ξ st).built
  exact eq_of_flat L ⟨_,built left sa⟩ ⟨_,built right sb⟩ rb rd
    ((pb.trans (rest.cons _)).trans pd.symm)

end Pattern
end TamarinDyLean.Transcript
