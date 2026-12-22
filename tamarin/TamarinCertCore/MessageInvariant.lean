import TamarinCertCore.Invariant
import TamarinCertCore.Rename
import TamarinShared.ProtocolProofs.ColumnInvariant
import TamarinShared.ProtocolProofs.ActionArguments
import TamarinCertCore.System
import TamarinCertCore.TraceResult

/-! Check a universally guarded message property by induction on rule firings.
A fact argument can be copied from a premise, or introduced by a rule. In
the latter case, supply the existential witnesses from its syntax and
check the resulting equations. Neither step needs constructor injectivity. -/
namespace Tamarin.Cert.MessageInvariant
open Tamarin.Semantics
set_option autoImplicit false

abbrev Env := Var → Option TheoryTerm

def subst (ρ : Env) (x : Var) := (ρ x).getD (.var x)

def Agrees (sig : Signature) (ρ : Env) (σ θ : GSubst FV PV) :=
  ∀ x t, ρ x = some t → Semantics.EqE sig.equations (θ x) (t.inst σ)

def bound (ρ : Env) (t : TheoryTerm) := t.vars.all fun x => (ρ x).isSome

variable {sig : Signature} {ρ : Env} {σ : GSubst FV PV} {θ : Valuation FV PV}

theorem instantiate {t : TheoryTerm} (h : Agrees sig ρ σ θ.msg) (hb : bound ρ t) :
    Semantics.EqE sig.equations (t.inst θ.msg) ((t.substF (subst ρ)).inst σ) := by
  rw [Term.inst_comp]
  let τ : GSubst FV PV := fun x => if (ρ x).isSome then θ.msg x else (subst ρ x).inst σ
  rw [Term.inst_congr_vars (θ' := τ) t (fun x hx => by simp [τ, List.all_eq_true.mp hb x hx])]
  apply Term.inst_eqE
  intro x
  cases he : ρ x with
  | none => simp [τ, he]; exact .refl _
  | some u => simpa [τ, subst, he] using h x u he

/- Heuristic only. Align a pattern with an output term to suggest bindings. -/
mutual
  def align (x : Var) : TheoryTerm → TheoryTerm → Option TheoryTerm
    | .var y, t => if x = y then some t else none
    | .app f as, .app g bs => if f = g then alignArgs x as bs else none
    | _, _ => none

  def alignArgs (x : Var) : List TheoryTerm → List TheoryTerm → Option TheoryTerm
    | a :: as, b :: bs => align x a b <|> alignArgs x as bs
    | _, _ => none
end

def witness (ρ : Env) (x : Var) : Formula → Option TheoryTerm
  | .ex _ p => witness ρ x p
  | .and p q | .or p q => witness ρ x p <|> witness ρ x q
  | .eq a b =>
    (if bound ρ a then align x b (a.substF (subst ρ)) else none) <|>
    (if bound ρ b then align x a (b.substF (subst ρ)) else none)
  | _ => none

/-- Require all variables in each equation to be accounted for. Existential
witnesses must instantiate to messages in the declared signature. -/
def valid (sig : Signature) (ρ : Env) : Formula → Bool
  | .eq a b => bound ρ a && bound ρ b && a.substF (subst ρ) == b.substF (subst ρ)
  | .and p q => valid sig ρ p && valid sig ρ q
  | .or p q => valid sig ρ p || valid sig ρ q
  | .ex (.msg x) p =>
    match witness ρ x p with
    | none => false
    | some t => x.sort == .msg && Term.declared sig t &&
        valid sig (fun y => if y = x then some t else ρ y) p
  | _ => false

theorem valid_sat (hn : TamarinDyLean.NatSyms sig) (hs : σ.RespectsSorts sig)
    {tr : Trace FV PV sig.equations} {p : Formula} (h : Agrees sig ρ σ θ.msg)
    (hv : valid sig ρ p) : Sat sig tr θ p := by
  induction p generalizing θ ρ with
  | eq a b =>
    simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
    have ha := instantiate h hv.1.1
    rw [hv.2] at ha
    exact ha.trans (instantiate h hv.1.2).symm
  | and _ _ ih jh =>
    simp only [valid, Bool.and_eq_true] at hv
    exact And.intro (ih h hv.1) (jh h hv.2)
  | or _ _ ih jh =>
    simp only [valid, Bool.or_eq_true] at hv
    exact hv.imp (ih h) (jh h)
  | ex v p ih =>
    cases v with
    | time => simp [valid] at hv
    | msg x =>
      rw [valid] at hv
      split at hv <;> try contradiction
      rename_i t _
      simp only [Bool.and_eq_true, beq_iff_eq] at hv
      refine ⟨t.inst σ, ?_, ih ?_ hv.2⟩
      · rw [hv.1.1]
        exact Semantics.Term.inst_built hn hs _ hv.1.2
      intro y u he
      by_cases hy : y = x
      · simp [hy] at he
        subst u
        simpa [Valuation.updMsg, hy] using (Semantics.EqE.refl (E := sig.equations) (t.inst σ))
      · simp [hy] at he
        simpa [Valuation.updMsg, hy] using h y u he
  | _ => simp [valid] at hv

open Exposure ColumnInvariant

def fits (sig : Signature) (x : Var) (p : Formula) (t : TheoryTerm) :=
  valid sig (fun y => if y = x then some t else none) p

def preserves (src dst : Columns) (sig : Signature) (x : Var) (p : Formula) (r : Semantics.Rule) :=
  (outputs dst r).all fun t => (ColumnInvariant.inputs src r).contains t || fits sig x p t

private def columns (slots : List (String × Nat)) : Columns :=
  (slots.map Prod.fst).eraseDups.map fun name =>
    (name, slots.filterMap fun (f,i) => if f == name then some i else none)

/-- A value may come from any premise position, including repeated arguments. -/
def infer (T : Theory) (x : Var) (p : Formula) (goal : String × Nat) : Columns :=
  let rules := T.protocolAndDeductionRules ++ [freshRule]
  let slots := (premiseFields T).flatMap fun (name, indices) => indices.map (name, ·)
  columns <| pruneInvariant (slots.insert goal) fun cs =>
    let src := columns cs
    fun (f,i) => rules.all (preserves src [(f,[i])] T.sig x p)

def guard (T : Theory) (fa : Fact TheoryTerm) (p : Formula) :=
  fa.args.zipIdx.any fun (a,i) =>
    match a with
    | .var x =>
      let cols := infer T x p (fa.name,i)
      (select cols fa).contains a &&
        (T.protocolAndDeductionRules ++ [freshRule]).all (preserves cols cols T.sig x p)
    | _ => false

variable {T : Theory} {tr : Trace FV PV T.sig.equations}

theorem guard_sound (hn : TamarinDyLean.NatSyms T.sig)
    (ht : IsTrace T.sig T.protocolAndDeductionRules tr)
    {fa : Fact TheoryTerm} {p : Formula} {i : TimepointVar}
    (hg : guard T fa p) (ha : Sat T.sig tr θ (.action fa i)) : Sat T.sig tr θ p := by
  obtain ⟨⟨a,k⟩,_,h⟩ := List.any_eq_true.mp hg
  cases a <;> try contradiction
  case var x _ =>
    let cols := infer T x p (fa.name,k)
    change (List.contains (select cols fa) (.var x) &&
      (T.protocolAndDeductionRules ++ [freshRule]).all (preserves cols cols T.sig x p)) = true at h
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at h
    let prop := fun m : MsgE FV PV T.sig.equations =>
      (θ.msg x).cls T.sig.equations = m → Sat T.sig tr θ p
    obtain ⟨ex,hv,rfl⟩ := ht
    have inv : ColumnInvariant.Holds cols prop (fa.inst T.sig.equations θ.msg) := by
      refine Execution.valid_action_invariant (T := T) hv _ ?_ ha
      intro j r σ fire hr pre
      apply outputHolds
      intro t hmem
      have rule := List.all_eq_true.mp (h.2 r hr) t hmem
      simp only [Bool.or_eq_true, List.contains_iff_mem] at rule
      rcases rule with copy | introTerm
      · exact inputValues pre _ copy
      intro hcls
      refine valid_sat hn fire.sorted ?_ introTerm
      intro y u he
      by_cases hxy : y = x
      · simp [hxy] at he
        subst u
        exact hxy.symm ▸ Msg.cls_eq_iff.mp hcls
      · simp [hxy] at he
    apply inv ((θ.msg x).cls T.sig.equations) _ rfl
    rw [select_inst]
    exact List.mem_map.mpr ⟨.var x, h.1, by rw [Semantics.Term.inst_var]⟩

end Tamarin.Cert.MessageInvariant
