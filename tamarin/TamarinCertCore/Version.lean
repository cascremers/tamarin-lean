import Tamarin.DSL.NormalizeSpthy

namespace Tamarin.Cert

/-- Interface used by generated Lean modules, including those without proof records.
    Bump for incompatible changes to generated declarations or their interpretation.
    Embedded proof records have their own format check in the export decoder. -/
def moduleVersion : Nat := 8

open Lean Elab Command in
elab "#tamarin_certificate_version " v:num : command => do
  unless v.getNat == moduleVersion do
    throwErrorAt v "unsupported Tamarin certificate module version {v.getNat}, expected {moduleVersion}"
  -- The embedded theory and its includes use the producing lexer's whitespace.
  modifyScope fun scope =>
    { scope with opts := Tamarin.DSL.tamarin.rustWhitespace.set scope.opts true }

end Tamarin.Cert
