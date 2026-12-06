import Goldbach.Defs2

/-!
# Goldbach: the circle-method package

`SumPackage` / `DiffPackage` isolate what the Fourier-side arguments need from the arithmetic:
for every large `N` a model sequence `g` whose exponential sum is uniformly close to that of
`Λ` (exponent `3/4`), with controlled mean squares, and with a gap of size `N/8` between the
pair counts of `Λ` and of `g` at every exceptional target.

* package + `FourierSumBound`  ⟹ exceptional set `≪ X^{1/2} (log X)^B`;
* package + the energy inequality ⟹ `SumEnergyBound`.

Imports Mathlib only.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- The package for sums: targets are the even `n ∈ [N/2, N]`. -/
def SumPackage : Prop :=
  ∃ (C : ℝ) (B : ℕ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ g : ℕ → ℂ,
    (∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ B) ∧
    (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∑ m ∈ Icc 1 N, ‖g m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∀ n : ℕ, N ≤ 2 * n → n ≤ N → Even n →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) →
        (N : ℝ) / 8 ≤ ‖addCount vM vM N n - addCount g g N n‖)

/-- The package for differences: targets are the even `h ∈ [N/4, N/2]`, primes up to `N`. -/
def DiffPackage : Prop :=
  ∃ (C : ℝ) (B : ℕ) (N₀ : ℕ), 0 < C ∧ ∀ N : ℕ, N₀ ≤ N → ∃ g : ℕ → ℂ,
    (∀ α : ℝ, ‖expSum vM N α - expSum g N α‖ ≤
        C * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log N) ^ B) ∧
    (∑ m ∈ Icc 1 N, ‖vM m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∑ m ∈ Icc 1 N, ‖g m‖ ^ 2 ≤ C * N * Real.log N) ∧
    (∀ h : ℕ, N ≤ 4 * h → 2 * h ≤ N → Even h →
        (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ N ∧ p + h = q) →
        (N : ℝ) / 8 ≤ ‖subCount vM vM N h - subCount g g N h‖)

end Goldbach
