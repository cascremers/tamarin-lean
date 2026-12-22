/-
  lake build CertNative prepares the constraint checker. Trace replay and
  rule invariants also use TamarinDyLean modules from the development project.
  lake build certnative compiles the checker for scripts/certify.py.
-/
import Tamarin.DSL
import TamarinCert.Report
import TamarinCertCore.Version
import TamarinCertCore.NatReplay
import TamarinCertCore.Annotated
import TamarinCertCore.Redundant
import TamarinCertCore.Vacuity
import TamarinCertCore.FreshSubterm
import TamarinCert.SourceLabels
import TamarinCert.Algebra.Literal
import TamarinCert.Algebra.DHBuiltins
import TamarinShared.DSL.Sources

def main : IO Unit :=
  IO.println "certnative: the native code of the checker, linked by scripts/certify.py"
