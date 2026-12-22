import TamarinDyLean.ProtocolProofs.BPLabels
import TamarinDyLean.ProtocolProofs.FreeConstructors
import TamarinDyLean.ProtocolProofs.GroundBindings
import TamarinDyLean.ProtocolProofs.TaggedColumns

namespace TamarinDyLean.Transcript
open DY Tamarin Tamarin.Semantics GroundExecution TaggedColumns
variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- These conditions connect a record's multiset of tagged pairs with the
normal forms of its own source signature. -/
structure Laws (sig : Signature) : Prop where
  ok : SigOK sig
  multiset : sig.multiset = true
  unionDecl : sig.hasSym "union" 2 = true
  pairDecl : sig.hasSym "pair" 2 = true
  pairFree : freeSym sig "pair" = true
  good : ∀ t : Value sig, UGood (vl sig id t.term)

variable {sig : Signature}
abbrev Q (sig : Signature) := MsgE FV PV sig.equations
private abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) sig.equations
noncomputable def normal (L : Laws sig) : Q sig → Bytes :=
  Quotient.lift (vl sig id) (fun _ _ h => L.ok.respects inj_id (Msg.cls_eq_iff.mpr h))
noncomputable def flat (L : Laws sig) (q : Q sig) := unionArgs (normal L q)

def packed (sig : Signature) (k : String) (v : Value sig) : Bytes :=
  node "pair" [pvOf sig k.toUTF8,vl sig id v.term]

def codec (sig : Signature) : Codec String (Value sig) Bytes where
  pack := packed sig
  distinguish := by
    intro k l x y h
    have eq := List.cons.inj (node_inj h).2
    exact String.toByteArray_inj.mp (pvOf_inj eq.1)

def pair (L : Laws sig) (k : String) (x : Value sig) : Value sig :=
  .app "pair" [.pub k,x] L.pairDecl
def join (L : Laws sig) (a b : Value sig) : Value sig :=
  .app "union" [a,b] L.unionDecl

private theorem values_join (L : Laws sig) (a b : Value sig) :
    vl sig id (join L a b).term = mkUnion [vl sig id a.term,vl sig id b.term] := by
  change vl sig id (.app "union" [a.term,b.term]) = _
  rw [vl_app L.ok.natsyms (us := [a.term,b.term]) L.unionDecl]
  simp [app,L.multiset]

private theorem sorted_join {a b : Bytes} (ha : UGood a) (hb : UGood b) :
    mkUnion [a,b] = node "union" ((unionArgs a ++ unionArgs b).mergeSort ule) := by
  have pos {x : Bytes} (h : UGood x) : 0 < (unionArgs x).length := by
    rcases h.unionArgs_cases with h | ⟨len,_⟩
    · simp [h]
    · omega
  have h1 := pos ha
  have h2 := pos hb
  unfold mkUnion
  split
  · rename_i _ hx
    have len := congrArg List.length hx
    simp at len
    omega
  · simp [ule]

structure Parts (L : Laws sig) (v : Value sig) (xs : List Bytes) : Prop where
  perm : (flat L (cls (sig := sig) v.term)).Perm xs

theorem Parts.rest (L : Laws sig) (v : Value sig) :
    Parts L v (flat L (cls (sig := sig) v.term)) := ⟨.refl _⟩

theorem Parts.field (L : Laws sig) (k : String) (x : Value sig) :
    Parts L (pair L k x) [(codec sig).pack k x] := by
  constructor
  change (unionArgs (vl sig id (.app "pair" [.pub k.toUTF8,x.term]))).Perm _
  rw [vl_app L.ok.natsyms (us := [.pub k.toUTF8,x.term]) L.pairDecl,app_of_freeSym sig L.pairFree]
  rw [unionArgs_node (by decide : "pair" ≠ "union")]
  simp only [List.map_cons,List.map_nil,vl_pub,codec,packed]
  rfl

theorem Parts.add (L : Laws sig) {a b : Value sig} {xs ys} (ha : Parts L a xs) (hb : Parts L b ys) :
    Parts L (join L a b) (xs ++ ys) := by
  constructor
  change (unionArgs (vl sig id (join L a b).term)).Perm _
  rw [values_join,sorted_join (L.good a) (L.good b),unionArgs_union]
  exact (List.mergeSort_perm ..).trans (ha.perm.append hb.perm)

def Root (L : Laws sig) (q : Q sig) : Prop :=
  ∃ xs : List Bytes, normal L q = node "union" (xs.mergeSort ule)

theorem root_join (L : Laws sig) (a b : Value sig) : Root L (cls (sig := sig) (join L a b).term) :=
  ⟨_,(values_join L a b).trans (sorted_join (L.good a) (L.good b))⟩

def Record (L : Laws sig) (tags : List String) (q : Q sig) : Prop :=
  Valid (codec sig) tags (flat L q) ∧ Root L q

theorem record_of_parts (L : Laws sig) {v : Value sig} {xs tags} (parts : Parts L v xs)
    (h : Valid (codec sig) tags xs) (root : Root L (cls (sig := sig) v.term)) :
    Record L tags (cls (sig := sig) v.term) := ⟨h.perm parts.perm,root⟩

theorem update (L : Laws sig) {tags old new rest} {a b : Value sig}
    (input : Record L tags (cls (sig := sig) a.term))
    (p : Parts L a (old ++ rest)) (q : Parts L b (new ++ rest))
    (keys : (new.map (codec sig).key).Perm (old.map (codec sig).key))
    (formed : ∀ x ∈ new, (codec sig).present x)
    (root : Root L (cls (sig := sig) b.term)) : Record L tags (cls (sig := sig) b.term) :=
  record_of_parts L q ((input.1.perm p.perm.symm).replace keys formed) root

private theorem roots_eq (L : Laws sig) {a b : Q sig} (ra : Root L a) (rb : Root L b)
    (same : (flat L a).Perm (flat L b)) : normal L a = normal L b := by
  obtain ⟨xs,hx⟩ := ra
  obtain ⟨ys,hy⟩ := rb
  simp only [flat,hx,hy,unionArgs_union] at same
  rw [hx,hy]
  exact congrArg (node "union") (mergeSort_perm_eq
    (((List.mergeSort_perm ..).symm.trans same).trans (List.mergeSort_perm ..)))

/-- Two built multisets with the same flattened elements denote the same message. -/
theorem eq_of_flat (L : Laws sig) (a b : Value sig)
    (ra : Root L (cls (sig := sig) a.term)) (rb : Root L (cls (sig := sig) b.term))
    (same : (flat L (cls (sig := sig) a.term)).Perm (flat L (cls (sig := sig) b.term))) :
    cls (sig := sig) a.term = cls (sig := sig) b.term :=
  L.ok.decides inj_id a.built b.built (roots_eq L ra rb same)

theorem packed_congr (L : Laws sig) (k : String) {x y : Value sig}
    (same : cls (sig := sig) x.term = cls (sig := sig) y.term) :
    (codec sig).pack k x = (codec sig).pack k y := by
  change node "pair" [_,vl sig id x.term] = node "pair" [_,vl sig id y.term]
  rw [L.ok.respects inj_id same]

theorem witnesses (L : Laws sig) (tags : List String) (distinct : tags.Nodup)
    (a : Value sig) (rec : Record L tags (cls (sig := sig) a.term)) :
    ∃ payload : String → Value sig, ∀ b : Value sig,
      Parts L b (tags.map fun k => (codec sig).pack k (payload k)) →
      Root L (cls (sig := sig) b.term) → Semantics.EqE sig.equations a.term b.term := by
  letI : Inhabited (Value sig) := ⟨.pub ""⟩
  obtain ⟨w,flatA⟩ := rec.1.witness distinct
  exact ⟨w,fun b hb rb => Msg.cls_eq_iff.mp (L.ok.decides inj_id a.built b.built
    (roots_eq L rec.2 rb (flatA.trans hb.perm.symm)))⟩

end TamarinDyLean.Transcript
