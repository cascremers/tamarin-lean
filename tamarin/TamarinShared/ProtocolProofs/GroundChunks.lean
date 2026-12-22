import TamarinShared.ProtocolProofs.GroundFreshness
import TamarinShared.ProtocolProofs.GroundExecution

/-!
# Checking a long execution in chunks

`executableWith` threads one state through the whole list of applications. Deciding it with
`decide +kernel` makes the kernel keep every intermediate state, so a long execution needs much
memory. Here the execution is split into chunks: each chunk is decided on its own, from a
given state to a given state (`runWith`), and `executableWith_append` joins the chunks.

A firing removes consumed facts in place and appends its conclusions at the end. So every
state is the list of all conclusions so far, in order, with the consumed ones removed.
`keep` writes such a state as a mask over `conclusionsOf` the applications so far.
-/

namespace Tamarin.Semantics.GroundExecution

variable {T : Theory}

/-- The state after the applications, if every one of them fires. -/
def runWith (rep : Representatives T.sig.equations) (state : List RawFact) :
    List (Application T) → Option (List RawFact)
  | [] => some state
  | a :: as => match a.fireWith rep state with
    | some next => runWith rep next as
    | none => none

theorem executableWith_append {rep : Representatives T.sig.equations} {s s' : List RawFact}
    {as bs : List (Application T)} (h : runWith rep s as = some s')
    (h' : executableWith rep s' bs = true) : executableWith rep s (as ++ bs) = true := by
  induction as generalizing s with
  | nil =>
    simp only [runWith, Option.some.injEq] at h
    subst h
    exact h'
  | cons a as ih =>
    unfold runWith at h
    cases hg : a.fireWith rep s with
    | none => simp [hg] at h
    | some next =>
      simp only [hg] at h
      simp only [List.cons_append, executableWith, hg]
      exact ih h

/-- Distinct generated names give the pairwise part of `freshCheck`. Deciding this
list of numbers is cheaper than comparing every pair of applications. -/
theorem pairwise_generated_of_nodup : ∀ {as : List (Application T)},
    (as.filterMap Application.generated).Pairwise (· ≠ ·) →
    as.Pairwise (fun a b => (a.generated.isNone || a.generated != b.generated) = true)
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    cases hg : a.generated with
    | none =>
      simp only [List.filterMap_cons, hg] at h
      exact List.Pairwise.cons (fun b _ => by simp [hg]) (pairwise_generated_of_nodup h)
    | some n =>
      simp only [List.filterMap_cons, hg] at h
      obtain ⟨hn, hrest⟩ := List.pairwise_cons.mp h
      refine List.Pairwise.cons (fun b hb => ?_) (pairwise_generated_of_nodup hrest)
      simp only [hg, Option.isNone_some, Bool.false_or, bne_iff_ne, ne_eq]
      intro heq
      exact hn n (List.mem_filterMap.mpr ⟨b, hb, heq.symm⟩) rfl

theorem freshCheck_of_nodup {as : List (Application T)}
    (shape : as.all (fun a => !a.freshShape || a.generated.isSome) = true)
    (nodup : (as.filterMap Application.generated).Pairwise (· ≠ ·)) : freshCheck as :=
  ⟨shape, pairwise_generated_of_nodup nodup⟩

/-- The conclusions of the applications, in order, with representatives. -/
def conclusionsOf (rep : Representatives T.sig.equations) (as : List (Application T)) :
    List RawFact :=
  as.flatMap fun a => a.conclusions.map rep.fact

/-- The elements whose mask character is `'1'`; elements beyond the mask are kept. -/
def keep {α : Type} : List Char → List α → List α
  | _, [] => []
  | [], xs => xs
  | c :: cs, x :: xs => if c = '1' then x :: keep cs xs else keep cs xs

end Tamarin.Semantics.GroundExecution
