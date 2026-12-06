import Goldbach.BarrierDefs
import Mathlib.Data.Nat.Find

/-! # Frozen statement for the prefix-controlled dilution barrier -/

namespace Goldbach

open Finset

/-- The smaller primes of the distinct Goldbach pairs at `N`. -/
def barrier2LowerPartners (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ p < N - p ∧ (N - p).Prime

/-- The pairs whose smaller prime is to keep its original weight. -/
def barrier2Frozen (N cutoff : ℕ) : Finset ℕ :=
  (barrier2LowerPartners N).filter (· ≤ cutoff)

/-- The largest cutoff at most `(N - 1) / 2` with at most three frozen pairs. -/
def barrier2Cutoff (N : ℕ) : ℕ :=
  Nat.findGreatest (fun cutoff => (barrier2Frozen N cutoff).card ≤ 3) ((N - 1) / 2)

/-- A prime-supported mimic with no Goldbach pair, uniform prefix control, exact small
values, and character, exponential, and bounded-variation test bounds for the same weight. -/
def Barrier2Statement : Prop :=
  ∀ N : ℕ, 17 ≤ N → ∃ w : ℕ → ℝ,
    IsBarrierWeight N w ∧ (∀ n, w n ≤ 2 * primeLog n) ∧
    (∀ y ≤ N, |∑ n ∈ Icc 1 y, (w n - primeLog n)| ≤ 7 * Real.log N) ∧
    (∀ n ≤ barrier2Cutoff N, w n = primeLog n) ∧
    (∀ q : ℕ, 1 ≤ q → q ≤ N ^ 2 → ∀ χ : DirichletCharacter ℂ q, ∀ y ≤ N,
      ‖barrierDev w (charTest q χ) y‖ ≤ barrierBound N y) ∧
    (∀ k ≤ N ^ 3, ∀ y ≤ N, ‖barrierDev w (expTest N k) y‖ ≤ barrierBound N y) ∧
    (∀ f : ℕ → ℝ, |∑ n ∈ Icc 1 N, (w n - primeLog n) * f n| ≤
      7 * Real.log N * (|f N| + ∑ n ∈ Ico 1 N, |f (n + 1) - f n|)) ∧
    (|∑ n ∈ Icc 1 N, (w n - primeLog n) / (n : ℝ)| ≤
      7 * Real.log N / ((barrier2Cutoff N : ℝ) + 1))

end Goldbach
