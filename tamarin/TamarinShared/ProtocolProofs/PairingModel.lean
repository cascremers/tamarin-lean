import TamarinShared.ProtocolProofs.EquationModel

namespace Tamarin.Semantics

/-- An interpretation for separating constructor values. Pair projections select
their components, verification returns the success constant, and all multiset
unions have the same image. Other symbols
retain their arguments. Each use proves that its theory's equations hold. -/
def EquationModel.pairing (F P : Type) : EquationModel F P (Msg F P) where
  fresh := .fresh
  pub := .pub
  app f args := match f.text, args with
    | "fst", [.app g [x, _]] => if g.text == "pair" then x else .app f args
    | "snd", [.app g [_, y]] => if g.text == "pair" then y else .app f args
    | "verify", _ => .app "true" []
    | "union", _ => .app "union" []
    | _, _ => .app f args

end Tamarin.Semantics
