import TamarinBridge.GroundCheck
import TamarinIntegration.Algebra
import TamarinDyLean.Replay.Checks
import TamarinDyLean.Equations.ConvergentCheck

/-! Kernel-checkable algebraic equality for the ground terms used in replay. -/
namespace Tamarin.Replay.Algebra

open Tamarin.Semantics

/-- Prove a local equation or an equality of DyLean values. The latter uses the
normalizer correspondence, including its disjointness and confluence hypotheses. -/
macro "tamarin_algebra" : tactic =>
  `(tactic| set_option maxRecDepth 24000 in
    set_option cbv.maxSteps 500000 in
    set_option maxHeartbeats 4000000 in
    first
     | apply Tamarin.Replay.Algebra.check_sound (fuel := 100) <;> first | decide +kernel | cbv
     | apply Tamarin.Replay.Algebra.eval_eq
       · first | assumption | constructor <;> intros <;> with_unfolding_all rfl
       · first
         | assumption
         | apply Tamarin.Semantics.Signature.normSigOfStable
           · first | decide +kernel | cbv
           · apply Tamarin.rootStable_of_sc_or_check
             first | decide +kernel | cbv
           · first | decide +kernel | cbv
       · first
         | assumption
         | apply Tamarin.confluent_of_check <;> decide +kernel
         | apply Tamarin.confluent_of_checkC <;> decide +kernel
       · apply Tamarin.Replay.Algebra.check_sound (fuel := 100) <;> first | decide +kernel | cbv)

/-- Reconstruct the expression *before* normalization. Hints for sent messages
are untrusted. Replay independently checks the recipe's value on the actual trace. -/
def recipe (sent : List (Nat × GTerm)) : Deriv → Option GTerm
  | .pub p => some (.pub p)
  | .sent i => sent.lookup i
  | .app f args => do return .app f (← args.mapM (recipe sent))
  | .elem _ x | .acElem _ x => some x

open DY

theorem value_of_recipe [Bytes.Def] [Bytes.Has AppF] [Bytes.Has Literal.BytesPart.Functor]
    [Bytes.Has Random.BytesPart.Functor] [ExecTrace.Def] [ExecTrace.Has Network.TracePart.Exec]
    (sig : Signature) (tr : ExecTrace) (d : Deriv) (sent : List (Nat × GTerm)) (target : GTerm)
    (found : (recipe sent d).isSome = true)
    (value : d.value sig tr = some (((recipe sent d).get found).eval sig))
    (eq : ((recipe sent d).get found).eval sig = target.eval sig) :
    d.value sig tr = some (target.eval sig) := value.trans (congrArg some eq)

end Tamarin.Replay.Algebra
