import TamarinShared.ProtocolProofs.FiringOrigin
import TamarinShared.ProtocolProofs.QuotientApplication

namespace Tamarin.Semantics.TupleTags

inductive Side | left | right deriving DecidableEq, Repr
structure Tag where
  index : Nat
  path : List Side
  label : String

variable {F P : Type} [PubConst P] {E : List Equation}

private def asPair : TheoryTerm → Option (TheoryTerm × TheoryTerm)
  | .app "pair" [x,y] => some (x,y)
  | _ => none

private theorem asPair_sound {t a b} (h : asPair t = some (a,b)) : t = .app "pair" [a,b] := by
  unfold asPair at h
  split at h
  next => cases Option.some.inj h; rfl
  next => contradiction

def rawField : List Side → TheoryTerm → Option TheoryTerm
  | [], t => some t
  | dir :: rest, t => (asPair t).bind fun p => rawField rest (if dir = .left then p.1 else p.2)

noncomputable def field : List Side → MsgE F P E → MsgE F P E
  | [], x => x
  | .left :: rest, x => field rest (MsgE.applySym "fst" [x])
  | .right :: rest, x => field rest (MsgE.applySym "snd" [x])

theorem left_pair (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E) (x y : Msg F P) :
    MsgE.applySym "fst" [Msg.cls E (.app "pair" [x,y])] = Msg.cls E x :=
  (Msg.cls_app "fst" [.app "pair" [x,y]]).symm.trans (Msg.cls_eq_iff.mpr (EqE.inst fstEq (fun i => if i = 0 then x else y)))

theorem right_pair (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E) (x y : Msg F P) :
    MsgE.applySym "snd" [Msg.cls E (.app "pair" [x,y])] = Msg.cls E y :=
  (Msg.cls_app "snd" [.app "pair" [x,y]]).symm.trans (Msg.cls_eq_iff.mpr (EqE.inst sndEq (fun i => if i = 0 then x else y)))

theorem field_sound (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E)
    (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E) (σ : GSubst F P) (path : List Side) (t u : TheoryTerm)
    (h : rawField path t = some u) : field path ((t.inst σ).cls E) = (u.inst σ).cls E := by
  induction path generalizing t with
  | nil => obtain rfl := Option.some.inj h; rfl
  | cons side rest ih =>
    change (asPair t).bind _ = some u at h
    obtain ⟨⟨a,b⟩,hp,used⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := asPair_sound hp
    cases side with
    | left =>
      change field rest (MsgE.applySym "fst" [Msg.cls E (.app "pair" [a.inst σ,b.inst σ])]) = _
      rw [left_pair fstEq]
      exact ih _ used
    | right =>
      change field rest (MsgE.applySym "snd" [Msg.cls E (.app "pair" [a.inst σ,b.inst σ])]) = _
      rw [right_pair sndEq]
      exact ih _ used

def Tag.fits (tag : Tag) (f : Fact TheoryTerm) : Bool :=
  match f.args[tag.index]?.bind (rawField tag.path) with
  | some (.pub s) => s == tag.label
  | _ => true

noncomputable def Tag.holds (tag : Tag) (xs : List (MsgE F P E)) : Prop :=
  xs[tag.index]?.map (field tag.path) = some (Msg.cls E (.pub (PubConst.const tag.label) : Msg F P))

theorem Tag.fits_of_holds (tag : Tag) (fstEq : Tamarin.Semantics.Signature.pairing.rules[0] ∈ E)
    (sndEq : Tamarin.Semantics.Signature.pairing.rules[1] ∈ E)
    (inj : ∀ a b, Msg.cls E (.pub (PubConst.const a) : Msg F P) = Msg.cls E (.pub (PubConst.const b)) → a = b)
    (p : Fact TheoryTerm) (σ : GSubst F P) (h : tag.holds (p.inst E σ).args) : tag.fits p = true := by
  unfold Tag.fits
  split
  next s eq =>
    rcases Option.bind_eq_some_iff.mp eq with ⟨t,slot,known⟩
    have value := field_sound fstEq sndEq σ tag.path t (.pub s) known
    change ((p.args.map (fun x => (x.inst σ).cls E))[tag.index]?).map _ = _ at h
    simp only [List.getElem?_map,slot,Option.map_some,Option.some.injEq,value,Term.inst_pub] at h
    exact beq_iff_eq.mpr (inj s tag.label h)
  next => rfl

end Tamarin.Semantics.TupleTags
