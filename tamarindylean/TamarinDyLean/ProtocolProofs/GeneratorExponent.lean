import TamarinDyLean.Equations.TermLemmas
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

/-- Exponentiation of a public generator is injective on built exponent
classes, including when a product of exponents reduces to the identity. -/
theorem public_generator_injective (ok : SigOK sig) (dh : sig.dh = true)
    (decl : sig.hasSym "exp" 2 = true) (g : PV) {a b : M} (ha : a.Built sig) (hb : b.Built sig)
    (same : Msg.cls sig.equations (.app "exp" [.pub g,a]) = Msg.cls sig.equations (.app "exp" [.pub g,b])) :
    Msg.cls sig.equations a = Msg.cls sig.equations b := by
  have eq := ok.respects inj_id same
  simp only [vl_app ok.natsyms (us := [.pub g,a]) decl,vl_app ok.natsyms (us := [.pub g,b]) decl,
    List.map_cons,List.map_nil,vl_pub,app_exp dh] at eq
  obtain ⟨encoded,he⟩ := pvOf_lit sig g
  change pvOf sig g = pv encoded at he
  rw [he] at eq
  have atom := ok.bytes.embedding.pv_app encoded
  apply ok.decides inj_id ha hb
  by_cases ea : vl sig id a = node "one" []
  · by_cases eb : vl sig id b = node "one" []
    · exact ea.trans eb.symm
    · rw [ea,show mkExp (pv encoded) (node "one" []) = pv encoded from by simp [mkExp],mkExp_atom atom eb] at eq
      have clash := congrArg (fun z : Bytes => z.view? AppF) eq
      simp [atom,node_view] at clash
  · by_cases eb : vl sig id b = node "one" []
    · rw [eb,show mkExp (pv encoded) (node "one" []) = pv encoded from by simp [mkExp],mkExp_atom atom ea] at eq
      have clash := congrArg (fun z : Bytes => z.view? AppF) eq
      simp [atom,node_view] at clash
    · rw [mkExp_atom atom ea,mkExp_atom atom eb] at eq
      exact (List.cons.inj (List.cons.inj (node_inj eq).2).2).1

theorem generator_exponent (ok : SigOK sig) (_hn : sig.nat = false) (dh : sig.dh = true)
    (decl : sig.hasSym "exp" 2 = true) (g : PV) {a b : M} (ha : a.Built sig) (hb : b.Built sig)
    (same : Msg.cls sig.equations (.app "exp" [.pub g,a]) = Msg.cls sig.equations (.app "exp" [.pub g,b])) :
    Msg.cls sig.equations a = Msg.cls sig.equations b :=
  public_generator_injective ok dh decl g ha hb same

end TamarinDyLean
