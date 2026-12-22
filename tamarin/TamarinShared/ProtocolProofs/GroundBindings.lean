import TamarinShared.ProtocolProofs.GroundExecution

namespace Tamarin.Semantics.GroundExecution

/-- A ground message together with its membership in the signature's message domain. -/
structure Value (sig : Signature) where
  term : Message
  built : term.Built sig

namespace Value
variable {sig : Signature}

def fresh (n : Nat) : Value sig := ⟨.fresh n, .fresh n⟩
def pub (s : String) : Value sig := ⟨.pub s.toUTF8, .pub _⟩

def app (f : FunctionSymbolName) (xs : List (Value sig))
    (hf : sig.hasSym f xs.length = true) : Value sig :=
  ⟨.app f (xs.map (·.term)), .app _ _ (by simpa using hf) (by
    rintro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact v.built)⟩

end Value

structure GroundBindings (sig : Signature) where
  messages : List (String × Value sig) := []
  fresh : List (String × Nat) := []
  publicNames : List (String × String) := []

def GroundBindings.subst {sig : Signature} (b : GroundBindings sig) (x : Var) : Message :=
  match x.sort with
  | .msg => ((b.messages.lookup x.name).getD (.pub "")).term
  | .fresh => .fresh ((b.fresh.lookup x.name).getD 0)
  | .pub => .pub (((b.publicNames.lookup x.name).getD "").toUTF8)
  | .nat => .app BuiltinConstant.natOne []

theorem GroundBindings.sorted {sig : Signature} (b : GroundBindings sig) :
    GSubst.RespectsSorts b.subst sig := by
  intro x
  cases hs : x.sort <;> simp only [GroundBindings.subst, hs, InDomain]
  · exact Value.built _
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact .one

def GroundBindings.protocolStep (T : Theory) (k : Nat) (hk : k < T.rules.length)
    (b : GroundBindings T.sig) : Application T :=
  protocol T k hk b.subst b.sorted

private theorem deduction_mem (T : Theory) {r : Rule} (hr : r ∈ messageDeductionRules T.sig) :
    r ∈ T.protocolAndDeductionRules ++ [freshRule] :=
  List.mem_append_left _ (List.mem_append_right _ hr)

/-- Read a protocol output into persistent knowledge. -/
def observe (T : Theory) (v : Value T.sig) : Application T :=
  let b : GroundBindings T.sig := { messages := [("x", v)] }
  ⟨outRule, deduction_mem T (by simp [messageDeductionRules]), b.subst, b.sorted⟩

/-- Send a known message as a network input. -/
def send (T : Theory) (v : Value T.sig) : Application T :=
  let b : GroundBindings T.sig := { messages := [("x", v)] }
  ⟨inRule, deduction_mem T (by simp [messageDeductionRules]), b.subst, b.sorted⟩

/-- Supply a quoted public constant as a known message. -/
def publicName (T : Theory) (s : String) : Application T :=
  let b : GroundBindings T.sig := { publicNames := [("x", s)] }
  ⟨pubKRule, deduction_mem T (by simp [messageDeductionRules]), b.subst, b.sorted⟩

/-- Apply a public constructor to previously known arguments. Membership checks
its declared arity and its availability to the adversary in this signature. -/
def construct (T : Theory) (f : FunctionSymbolName) (xs : List (Value T.sig))
    (available : (T.sig.funs.filter (fun a => !a.priv && !T.sig.destructors.contains a.name)).contains
      ⟨f, xs.length, false⟩ = true) : Application T :=
  let b : GroundBindings T.sig := { messages := xs.zipIdx.map fun (v, i) => ((deductionArgVar i).name, v) }
  ⟨appKRule ⟨f, xs.length, false⟩, deduction_mem T (by
    have h := List.mem_map_of_mem (f := appKRule) (List.contains_iff_mem.mp available)
    unfold messageDeductionRules
    simp only [List.mem_append]
    grind), b.subst, b.sorted⟩

end Tamarin.Semantics.GroundExecution
