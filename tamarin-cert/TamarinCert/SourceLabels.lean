/- The untrusted builder recovers Tamarin's automatically generated actions
   on the variants computed by Lean. The soundness proof checks the result
   independently with autoSourcesOk, including visibility and normality. -/
import TamarinCert.Builder
import TamarinCertCore.LabelledAnnotations

namespace Tamarin.Cert.Builder

open Tamarin.Semantics

private def isSourceLabel (a : Semantics.Fact TheoryTerm) : Bool :=
  a.name.startsWith "AUTO_IN_" || a.name.startsWith "AUTO_OUT_"

/-- Tamarin may split the variants into separately named rules before it
    attaches source labels. Only match a variant by its actual facts. -/
private def labelVariant (rules : List TRule) (v : Semantics.Rule) : Semantics.Rule :=
  let candidate := rules.findSome? fun r => do
    guard (r.kind == "proto" && (r.name == v.name || isNamedVariant r.name v.name))
    let visible := r.actions.filter (!isSourceLabel ·)
    let σ ← matchFactsS [] (r.premises ++ visible ++ r.conclusions)
      (v.premises ++ v.actions ++ v.conclusions)
    return { v with actions := r.actions.map (·.substF (Subst.app σ)) }
  candidate.getD v

def sourceVariants (T : Theory) (vs : List Semantics.Rule) (text : String)
    (rename : Lean.Json → Lean.Json := id) : Except String (List Semantics.Rule) := do
  let tf ← TheoryFile.ofBytes text.toUTF8
  let some key := tf.digests[0]? | throw "missing rule record"
  let (_, rules) ← tf.record rename key false
  let decode : BM (List TRule) := do
    (← jarrK rules "protocol").mapM decRule
  let (rs, _) ← (decode.run (benvOf T false false)).run {}
  return vs.map (labelVariant rs)

end Tamarin.Cert.Builder
