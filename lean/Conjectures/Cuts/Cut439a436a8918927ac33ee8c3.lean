import Mathlib

/-!
Cut of L-goldbach-cut-527765bf3a924179a4ff4177 (Selberg second moment for
theta under RH with increments delta <= 10^(-14): for x >= 10^13 the integral
over [1, x] of (theta((1 + delta) t) - theta(t) - delta t)^2 is at most
2.5571 delta log(2.0001/delta) x^2).

Blocker addressed: unlike its companions, this task has no condition
delta x > 1, so it contains two regimes of a different nature that should
not be attacked together.

* If delta x <= 1, every window (t, (1 + delta) t] with t <= x has length at
  most 1 and contains at most one integer. The prime sum in the window is then
  0 or a single log p, the square of the integrand is at most that square plus
  (delta t)^2, and each prime p contributes measure at most delta p. So the
  integral is at most delta times the sum of p (log p)^2 over p <= (1 + delta) x
  plus delta^2 x^3 / 3, hence at most
  delta x^2 (log 4 * (1 + 1/x)^2 log(x + 1) + 1/3) by the Chebyshev bound
  theta(y) <= log 4 * y. Since 1/delta >= x, the right-hand side of the task is
  at least 2.5571 delta x^2 log(2.0001 x), which is larger. No zero of zeta is
  involved.
* If delta x > 1, the windows are long and the estimate is the genuine
  Selberg integral under RH.

Two premises, neither implying the parent alone:

* child 1 (short windows, no RH, elementary): for x >= 10^13 and delta > 0
  with delta x <= 1, the bound holds.
* child 2 (long windows, under RH): for x >= 10^13 and
  0 < delta <= 10^(-14) with delta x > 1, the bound holds.

Both are stated with the Chebyshev theta function of the library, in the form
used by the companion tasks L-goldbach-cut-165028150be5758c5fb9d421 and
L-goldbach-cut-68d1ccf7423b10d34ac0cf83.

Combination proved here: the sum of log p over primes in [2, floor(y)] of the
parent equals the library theta(y); then a case split on delta x <= 1. The cut
is exact: nothing is lost in constants or ranges.
-/

-- child 1 zh: 短窗口（无 RH，初等）：x ≥ 10^13、δ > 0 且 δ·x ≤ 1 时该上界成立；此时每个窗口至多含一个整数，用 Chebyshev 界 θ(y) ≤ log 4 · y 即可。
-- child 1 en: Short windows (no RH, elementary): for x >= 10^13 and delta > 0 with delta x <= 1 the bound holds; each window contains at most one integer and the Chebyshev bound theta(y) <= log 4 * y suffices.
-- child 2 zh: 长窗口（RH 下）：x ≥ 10^13、0 < δ ≤ 10^(-14) 且 δ·x > 1 时该上界成立。
-- child 2 en: Long windows (under RH): for x >= 10^13 and 0 < delta <= 10^(-14) with delta x > 1 the bound holds.

theorem Conjectures.Cuts.Cut439a436a8918927ac33ee8c3
    (h₁ : (∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → (0 : ℝ) < δ → δ * x ≤ (1 : ℝ) →
      ∫ (t : ℝ) in (1 : ℝ)..x, (Chebyshev.theta (((1 : ℝ) + δ) * t) - Chebyshev.theta t - δ * t) ^ (2 : ℕ)
        ≤ (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ (2 : ℕ)))
    (h₂ : (RiemannHypothesis → ∀ (x δ : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x → (0 : ℝ) < δ → δ ≤ (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ) → (1 : ℝ) < δ * x →
      ∫ (t : ℝ) in (1 : ℝ)..x, (Chebyshev.theta (((1 : ℝ) + δ) * t) - Chebyshev.theta t - δ * t) ^ (2 : ℕ)
        ≤ (25571 / 10000 : ℝ) * δ * Real.log ((20001 / 10000 : ℝ) / δ) * x ^ (2 : ℕ))) : (have x1 : ℝ → ℝ := fun (x1 : ℝ) => ∑ x2 ∈ Finset.Icc (2 : ℕ) ⌊x1⌋₊ with Nat.Prime x2, Real.log (↑x2 : ℝ); RiemannHypothesis → ∀ (x3 x4 : ℝ), (10 : ℝ) ^ (13 : ℕ) ≤ x3 → (0 : ℝ) < x4 → x4 ≤ (1 : ℝ) / (10 : ℝ) ^ (13 : ℕ) → x4 ≤ (1 : ℝ) / (10 : ℝ) ^ (14 : ℕ) → ∫ (x9 : ℝ) in (1 : ℝ)..x3, (x1 (((1 : ℝ) + x4) * x9) - x1 x9 - x4 * x9) ^ (2 : ℕ) ≤ (25571 / 10000 : ℝ) * x4 * Real.log ((20001 / 10000 : ℝ) / x4) * x3 ^ (2 : ℕ)) := by
  dsimp only
  intro rh x δ hx hδ _ hδ14
  have hθ : ∀ y : ℝ, (∑ p ∈ Finset.Icc (2 : ℕ) ⌊y⌋₊ with Nat.Prime p, Real.log (↑p : ℝ))
      = Chebyshev.theta y := by
    intro y
    have hset : Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊y⌋₊)
        = Finset.filter Nat.Prime (Finset.Ioc (0 : ℕ) ⌊y⌋₊) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h2, hm⟩, hp⟩
        exact ⟨⟨by omega, hm⟩, hp⟩
      · rintro ⟨⟨_, hm⟩, hp⟩
        exact ⟨⟨hp.two_le, hm⟩, hp⟩
    rw [Chebyshev.theta, hset]
  simp only [hθ]
  rcases le_or_gt (δ * x) 1 with h | h
  · exact h₁ x δ hx hδ h
  · exact h₂ rh x δ hx hδ hδ14 h
