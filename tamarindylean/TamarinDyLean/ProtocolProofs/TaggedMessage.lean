import TamarinShared.PairClass
import TamarinDyLean.ProtocolProofs.FreeMessages


namespace TamarinDyLean
open DY Tamarin Tamarin.Semantics

variable [Bytes.Def] [Bytes.Has AppF]
  [Bytes.Has Literal.BytesPart.Functor] [Bytes.Has Random.BytesPart.Functor]
variable {sig : Signature}

theorem public_ne_constructor (hs : SigOK sig) (p : PV)
    {f : String} (hf : freeSym sig f = true) (xs : List M) (hx : sig.hasSym f xs.length = true) :
    Msg.cls sig.equations (.pub p : M) ≠ Msg.cls sig.equations (.app f xs : M) := by
  intro same
  have eq := hs.respects inj_id same
  obtain ⟨encoded,he⟩ := pvOf_lit sig p
  change pvOf sig p = pv encoded at he
  rw [vl_pub, he, vl_app hs.natsyms hx, app_of_freeSym sig hf] at eq
  have view := congrArg (fun b : Bytes => b.view? AppF) eq
  simp [hs.bytes.embedding.pv_app, node_view] at view

theorem public_ne_free_app (hs : SigOK sig) (_hn : sig.nat = false) (p : PV)
    {f : String} (hf : freeSym sig f = true) (xs : List M) (hx : sig.hasSym f xs.length = true) :
    Msg.cls sig.equations (.pub p : M) ≠ Msg.cls sig.equations (.app f xs : M) :=
  public_ne_constructor hs p hf xs hx


theorem fresh_ne_constructor (hs : SigOK sig) (n : FV) {f : String} (hf : freeSym sig f = true)
    (xs : List M) (hx : sig.hasSym f xs.length = true) :
    Msg.cls sig.equations (.fresh n : M) ≠ Msg.cls sig.equations (.app f xs : M) := by
  intro same
  have eq := hs.respects inj_id same
  rw [vl_fresh,vl_app hs.natsyms hx,app_of_freeSym sig hf] at eq
  have view := congrArg (fun b : Bytes => b.view? AppF) eq
  simp [hs.bytes.embedding.fv_app,node_view] at view

theorem fresh_ne_public (hs : SigOK sig) (n : FV) (p : PV) :
    Msg.cls sig.equations (.fresh n : M) ≠ Msg.cls sig.equations (.pub p : M) := by
  intro same
  have eq := hs.respects inj_id same
  obtain ⟨encoded,he⟩ := pvOf_lit sig p
  change pvOf sig p = pv encoded at he
  rw [vl_fresh,vl_pub,he] at eq
  exact hs.bytes.embedding.fv_pv _ _ eq

end TamarinDyLean
