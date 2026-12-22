/- The spthy file from `Token.spthy`, verbatim (spthy2lean). Regenerate instead of editing. -/
import Tamarin.DSL

open Tamarin.DSL

/*
  The `Token` toy theory of the design document (§4.1).
  In Tamarin, `UseOnce` holds and `UseTwice` fails, because `Token` is linear.
*/
theory Token begin

rule Init: [ Fr(~i) ] --[ Init(~i) ]-> [ Token(~i) ]

rule Use: [ Token(i) ] --[ Use(i) ]-> [ ]

lemma UseOnce:
  "All i #a #b. Use(i) @ #a & Use(i) @ #b ==> #a = #b"

lemma UseTwice: exists-trace
  "Ex i #a #b. Use(i) @ #a & Use(i) @ #b & not (#a = #b)"

end
#end_spthy
