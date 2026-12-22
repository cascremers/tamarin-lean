import TamarinBridge.AlgebraEncoding
import TamarinDyLean.Equations.NormaliseAll
namespace Tamarin.Replay.Algebra
open Tamarin.Semantics
open DY
variable [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
  [Bytes.Has Random.BytesPart.Functor]

theorem eval_eq {sig : Signature} (hd : AtomsDisjoint) (hs : NormSig sig)
    (hc : Confluent Nat String sig.rules) {t u : GTerm} (h : EqE sig.allEquations t u) :
    t.eval sig = u.eval sig := by
  rw [GTerm.eval_eq_val, GTerm.eval_eq_val]
  exact val_respects_all hd.embedding hs hc h

end Tamarin.Replay.Algebra
