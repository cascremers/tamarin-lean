/-
  The proof that the DSL agrees with the semantics (design document §15.5).
-/
import TamarinDyLean.Correspondence.Numbers
import TamarinDyLean.Correspondence.Messages
import TamarinDyLean.Correspondence.Lists
import TamarinDyLean.Correspondence.Values
import TamarinDyLean.Correspondence.Destructors
import TamarinDyLean.Correspondence.BuiltValues
import TamarinDyLean.Correspondence.Subterm
import TamarinDyLean.Correspondence.Signatures
import TamarinDyLean.Correspondence.NatSignatures
import TamarinDyLean.Correspondence.NatSubterm
import TamarinDyLean.Correspondence.Formulas
import Tamarin.Semantics.Lemmas
import TamarinDyLean.Correspondence.ToSemantics
import TamarinDyLean.Correspondence.FromSemantics
import TamarinDyLean.Correspondence.Main
-- Messages with the builtin `diffie-hellman` alone (`semantics_iff_dsl` uses `NormaliseAll`).
import TamarinDyLean.Equations.NormaliseDH
-- Several families of normalised symbols, composed; bilinear pairing; all combinations.
import TamarinDyLean.Equations.NormaliseFamilies
import TamarinDyLean.Equations.NormaliseBP
import TamarinDyLean.Equations.NormaliseAll
-- The derived rules are the model's (D229).
import TamarinDyLean.Correspondence.ExecLink
