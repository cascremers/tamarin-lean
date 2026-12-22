/-
  SAPIC's locks (design document §14 item 31): the restriction `locking_k` of Tamarin's translation
  of a process with `lock x; … unlock x`, stated once for every theory.

  Tamarin translates the `k`-th `lock x` of a process into a rule that draws a fresh lock value `l`
  and logs `Lock_k('k', l, x)` and `Lock('k', l, x)`; the matching `unlock x` logs
  `Unlock_k('k', l, x)` and `Unlock('k', l, x)`, and every step in between carries `l` in its state
  fact. The restriction `locking_k` says (Tamarin's `lib/sapic/src/Sapic/Locks.hs`): after
  `Lock_k(p, l, x) @ t1`, every other `Lock(pp, lp, x) @ t3` on the same term `x` with `t1 < t3` has
  the unlock `Unlock_k(p, l, x)` of the first lock in between, and that unlock is the only unlock of
  `l` on `x`.

  * `Locking lockK lock unlockK unlock tr` is that restriction for the theory's actions, word for
    word as the converter writes it (so a theory's `locking_k (build es)` is an instance, by `exact`).
  * `Locking.unlock_between`: **between a `Lock_k` and a later `Lock` on the same term, the first
    lock's `Unlock_k`.**
  * `Locking.mutex`: **two critical sections on the same term do not overlap**: given a step `s1`
    of the first section that comes before every unlock of that section (the unlock step consumes
    the state that the step stored), and `s2` of the second likewise, either both sections are the
    same lock step, or `s1` is before the second lock, or `s2` before the first.
-/
import TamarinDyLean.Semantics.Model

namespace Tamarin

open DY

variable [Bytes.Def] {A : Type} [ExecTrace.Def] [ExecTrace.Has (ProtocolEvent.TracePart.Exec (RuleInstance A))]

/-- **SAPIC's restriction `locking_k`**, for the theory's actions `Lock_k` (`lockK`), `Lock`
    (`lock`), `Unlock_k` (`unlockK`) and `Unlock` (`unlock`), with the converter's text:

        ∀ p pp l x lp #t1 #t3. Lock_k(p, l, x) @ t1 ∧ Lock(pp, lp, x) @ t3 ⇒
          (t1 < t3 ∧ ∃ #t2. Unlock_k(p, l, x) @ t2 ∧ t1 < t2 ∧ t2 < t3
                       ∧ (∀ #t0 pp. Unlock(pp, l, x) @ t0 ⇒ t0 = t2)
                       ∧ (∀ pp lpp #t0. Lock(pp, lpp, x) @ t0 ⇒ t0 < t1 ∨ t0 = t1 ∨ t2 < t0)
                       ∧ (∀ pp lpp #t0. Unlock(pp, lpp, x) @ t0 ⇒ t0 < t1 ∨ t2 < t0 ∨ t2 = t0))
          ∨ t3 < t1 ∨ t1 = t3 -/
def Locking (lockK lock unlockK unlock : Bytes → Bytes → Bytes → A) (tr : ExecTrace) : Prop :=
  ∀ (p pp l x lp : Bytes) (t1 t3 : Nat),
    ActionAt tr t1 (LAction.user (lockK p l x)) ∧ ActionAt tr t3 (LAction.user (lock pp lp x)) →
      ((t1 < t3 ∧
            ∃ t2,
              ((((ActionAt tr t2 (LAction.user (unlockK p l x)) ∧ t1 < t2) ∧ t2 < t3) ∧
                    ∀ (t0 : Nat) (pp1 : Bytes), ActionAt tr t0 (LAction.user (unlock pp1 l x)) → t0 = t2) ∧
                  ∀ (pp1 lpp : Bytes) (t0 : Nat),
                    ActionAt tr t0 (LAction.user (lock pp1 lpp x)) → (t0 < t1 ∨ t0 = t1) ∨ t2 < t0) ∧
                ∀ (pp1 lpp : Bytes) (t0 : Nat),
                  ActionAt tr t0 (LAction.user (unlock pp1 lpp x)) → (t0 < t1 ∨ t2 < t0) ∨ t2 = t0) ∨
          t3 < t1) ∨
        t1 = t3

variable {lockK lock unlockK unlock : Bytes → Bytes → Bytes → A} {tr : ExecTrace}

/-- **Between a lock and a later lock on the same term, the first lock's unlock**: if
    `Lock_k(p, l, x) @ t1` and `Lock(pp, lp, x) @ t3` with `t1 < t3`, then `Unlock_k(p, l, x) @ t2`
    for some `t1 < t2 < t3`. -/
theorem Locking.unlock_between (h : Locking lockK lock unlockK unlock tr) {p pp l x lp : Bytes} {t1 t3 : Nat}
    (h1 : ActionAt tr t1 (LAction.user (lockK p l x))) (h3 : ActionAt tr t3 (LAction.user (lock pp lp x)))
    (hlt : t1 < t3) : ∃ t2, ActionAt tr t2 (LAction.user (unlockK p l x)) ∧ t1 < t2 ∧ t2 < t3 := by
  rcases h p pp l x lp t1 t3 ⟨h1, h3⟩ with (⟨-, t2, ⟨⟨⟨⟨hu, h12⟩, h23⟩, -⟩, -⟩, -⟩ | h31) | heq
  · exact ⟨t2, hu, h12, h23⟩
  · omega
  · omega

/-- **Two critical sections on the same term do not overlap.** Section 1 locks `x` at `a1`
    (`Lock_k1(p1, l1, x)` and `Lock(p1, l1, x)`), and its step `s1` comes before every
    `Unlock_k1(p1, l1, x)`; section 2 likewise at `a2` with `s2`. Then the two locks are at one step
    (`a1 = a2`), or `s1` comes before the second lock, or `s2` before the first. -/
theorem Locking.mutex {lock1 unlock1 lock2 unlock2 : Bytes → Bytes → Bytes → A}
    (h1 : Locking lock1 lock unlock1 unlock tr) (h2 : Locking lock2 lock unlock2 unlock tr)
    {p1 l1 p2 l2 x : Bytes} {a1 a2 s1 s2 : Nat}
    (hA1 : ActionAt tr a1 (LAction.user (lock1 p1 l1 x))) (hB1 : ActionAt tr a1 (LAction.user (lock p1 l1 x)))
    (hA2 : ActionAt tr a2 (LAction.user (lock2 p2 l2 x))) (hB2 : ActionAt tr a2 (LAction.user (lock p2 l2 x)))
    (hs1 : ∀ u, ActionAt tr u (LAction.user (unlock1 p1 l1 x)) → s1 < u)
    (hs2 : ∀ u, ActionAt tr u (LAction.user (unlock2 p2 l2 x)) → s2 < u) :
    a1 = a2 ∨ s1 < a2 ∨ s2 < a1 := by
  rcases Nat.lt_trichotomy a1 a2 with hlt | heq | hgt
  · obtain ⟨u, hu, -, hu2⟩ := h1.unlock_between hA1 hB2 hlt
    exact .inr (.inl (by have := hs1 u hu; omega))
  · exact .inl heq
  · obtain ⟨u, hu, -, hu1⟩ := h2.unlock_between hA2 hB1 hgt
    exact .inr (.inr (by have := hs2 u hu; omega))

end Tamarin
