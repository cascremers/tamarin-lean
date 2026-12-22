import Tamarin.Semantics.FormulaSyntax

namespace Tamarin.Cert

/-- Enumerate argument positions once per premise shape, before forming pairs. -/
def premiseFields (T : Semantics.Theory) : List (String × List Nat) :=
  let shapes := T.rules.flatMap fun r => r.premises.map fun f => (f.name, f.args.length)
  shapes.eraseDups.map fun (name, arity) => (name, List.range arity)

/-- Retain a candidate while every producer can justify it using the remaining
    candidates. Each changing pass removes at least one. The certificate checks
    the resulting invariant independently of this discovery procedure. -/
def pruneInvariant {α : Type} (candidates : List α) (keep : List α → α → Bool) : List α :=
  go candidates candidates.length
where
  go (xs : List α) : Nat → List α
    | 0 => xs
    | n+1 =>
      let next := xs.filter (keep xs)
      if next.length == xs.length then xs else go next n

end Tamarin.Cert
