import TamarinDyLean.Correspondence.Values
import TamarinDyLean.ProtocolProofs.Multiset

namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]

/-- A union with at least two elements retains all of them when extended. -/
theorem union_ne_smaller {x y z : Bytes} (hx : 2 ≤ (unionArgs x).length)
    (hy : (unionArgs y).length < (unionArgs x).length) : mkUnion [x,z] ≠ y := by
  intro eq
  have lower : (unionArgs x).length ≤
      (([x,z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt)).length := by
    simp [List.length_mergeSort]
  unfold mkUnion at eq
  generalize ([x,z].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt) = sorted at eq lower
  rcases sorted with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · simp only [List.length_cons,List.length_nil] at lower; omega
  · simp only [List.length_cons,List.length_nil] at lower; omega
  · have size := congrArg (fun v => (unionArgs v).length) eq
    simp only [unionArgs_union,List.length_cons] at size lower
    omega

/-- A ground order test for a multiset counter retains its meaning with an
arbitrary, universally quantified extension on the right. -/
theorem cls_union_ne_smaller {sig : Signature} (ok : SigOK sig)
    (enabled : sig.multiset = true) (decl : sig.hasSym "union" 2 = true)
    (x y z : M) (hx : 2 ≤ (unionArgs (vl sig id x)).length)
    (hy : (unionArgs (vl sig id y)).length < (unionArgs (vl sig id x)).length) :
    Msg.cls sig.equations (.app "union" [x,z]) ≠ Msg.cls sig.equations y := by
  intro same
  have values := ok.respects inj_id same
  rw [vl_app ok.natsyms (us := [x,z]) decl] at values
  simp only [app,enabled,List.map_cons,List.map_nil] at values
  exact union_ne_smaller hx hy values

/-- A multiset of fresh and public atoms with a known number of elements. -/
inductive GroundBag : M → Nat → Prop where
  | fresh (n : FV) : GroundBag (.fresh n) 1
  | pub (s : PV) : GroundBag (.pub s) 1
  | join {a b i j} : GroundBag a i → GroundBag b j → GroundBag (.app "union" [a,b]) (i+j)

theorem GroundBag.cardinality {sig : Signature} (ok : SigOK sig)
    (enabled : sig.multiset = true) (decl : sig.hasSym "union" 2 = true)
    {t n} (tree : GroundBag t n) : (unionArgs (vl sig id t)).length = n ∧ 0 < n := by
  induction tree with
  | fresh k =>
    rw [vl_fresh,unionArgs_of_none (ok.bytes.embedding.fv_app _)]
    exact ⟨rfl,by decide⟩
  | pub s =>
    rw [vl_pub]
    cases h : sig.nat <;> simp only [pvOf,h]
    all_goals rw [unionArgs_of_none (ok.bytes.embedding.pv_app _)]; exact ⟨rfl,by decide⟩
  | @join a b i j _ _ ia ib =>
    rw [vl_app ok.natsyms (us := [a,b]) decl]
    simp only [app,enabled,List.map_cons,List.map_nil,Bool.true_and,decide_true,if_true]
    let xs := ([vl sig id a, vl sig id b].flatMap unionArgs).mergeSort (fun a b => compare a b != .gt)
    have len : xs.length = i+j := by simp [xs,List.length_mergeSort,ia.1,ib.1]
    change (unionArgs (match xs with | [x] => x | ys => node "union" ys)).length = i+j ∧ 0 < i+j
    rcases hx : xs with _ | ⟨x,_ | ⟨y,ys⟩⟩ <;> rw [hx] at len
    · simp at len; omega
    · simp at len; omega
    · rw [unionArgs_union]; exact ⟨len,by omega⟩

end TamarinDyLean
