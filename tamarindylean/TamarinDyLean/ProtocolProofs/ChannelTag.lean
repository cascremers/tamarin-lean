import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

def tagFits (tag : String) : TheoryTerm → Bool
  | .pub _ => false
  | .app "pair" [.pub s, _] => s == tag
  | _ => true

theorem tagFits_of_class (hs : SigOK sig) (hn : sig.nat = false)
    (pairFree : freeSym sig "pair" = true) (pairDecl : sig.hasSym "pair" 2 = true)
    (fstEq : Signature.pairing.rules[0] ∈ sig.equations) (sndEq : Signature.pairing.rules[1] ∈ sig.equations)
    (tag : String) (m : M) (θ : GSubst FV PV) (p : TheoryTerm)
    (h : Msg.cls sig.equations (p.inst θ) = Msg.cls sig.equations (.app "pair" [.pub tag.toUTF8, m])) :
    tagFits tag p = true := by
  unfold tagFits
  split
  · exact (public_ne_free_app hs hn _ pairFree [.pub tag.toUTF8, m] pairDecl h).elim
  · rename_i s rest
    have same := (pairClassParts fstEq sndEq h).1
    have raw := freeMessage_injective hs hn (a := .pub s.toUTF8) (b := .pub tag.toUTF8) rfl rfl same
    exact beq_iff_eq.mpr (String.toByteArray_inj.mp (Term.pub.inj raw))
  · rfl

def channelTagFits (i : Nat) (tag : String) (ep : Rule × Fact TheoryTerm) : Bool :=
  ep.2.args[i]?.any (tagFits tag)

/-- Filter a rule's emitted channel payload by an observable constant tag,
even when the other fields are arbitrary quotient messages. -/
theorem channelTagFits_of_arg (hs : SigOK sig) (hn : sig.nat = false)
    (free : freeSym sig "pair" = true) (decl : sig.hasSym "pair" 2 = true)
    (fstEq : Signature.pairing.rules[0] ∈ sig.equations) (sndEq : Signature.pairing.rules[1] ∈ sig.equations)
    (i : Nat) (tag : String) (m : M) (θ : GSubst FV PV) (ep : Rule × Fact TheoryTerm)
    (h : (ep.2.inst sig.equations θ).args[i]? = some (Msg.cls sig.equations (.app "pair" [.pub tag.toUTF8, m]))) :
    channelTagFits i tag ep = true := by
  change (ep.2.args.map _)[i]? = _ at h
  rw [List.getElem?_map] at h
  obtain ⟨p,hp,equal⟩ := Option.map_eq_some_iff.mp h
  simp only [channelTagFits, hp, Option.any_some]
  exact tagFits_of_class hs hn free decl fstEq sndEq tag m θ p equal

end TamarinDyLean
