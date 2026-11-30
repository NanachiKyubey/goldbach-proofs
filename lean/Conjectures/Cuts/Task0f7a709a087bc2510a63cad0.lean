import Mathlib

-- L-quadratic-primes-cut-0f7a709a087bc2510a63cad0
-- Outer band, low-frequency mode mass at most 1/25 of the budget.
-- The band condition x^6 < p^5 together with p <= 2*x is empty once x >= 32,
-- since p^5 <= (2*x)^5 = 32*x^5 <= x^6.  So every summand is 0 for x >= 32
-- and the bound 0 <= (1/25) * x * log x holds by nonnegativity of log x.
-- No helper lemmas and no extra modules are needed.

theorem Conjectures.Cuts.Task0f7a709a087bc2510a63cad0 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Ioc x1 ((2 : ℕ) * x1); have x2 : ℕ → ℝ := fun (x2 : ℕ) => ↑x2 * Real.log ↑x2; have x3 : ℕ → ℕ → Finset ℕ := fun (x3 x4 : ℕ) => {x5 ∈ Finset.range x4 | x4 ∣ x5 ^ (2 : ℕ) + x3}; have x4 : ℕ → Finset ℕ := fun (x4 : ℕ) => {x5 ∈ Finset.Ioc x4 (((2 : ℕ) * x4) ^ (2 : ℕ) + (1 : ℕ)) | Nat.Prime x5 ∧ x5 ^ (100000 : ℕ) ≤ ((2 : ℕ) * x4) ^ (132301 : ℕ)}; have x5 : ℕ → ℕ → Finset ℕ := fun (x5 x6 : ℕ) => {x7 ∈ x1 x5 | x6 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ)}; have x6 : ℕ → ℕ → ℝ → ℝ := fun (x6 x7 : ℕ) (x8 : ℝ) => (2 : ℝ) * Real.pi * ↑x7 * x8 / ↑x6; have x7 : ℕ → ℕ → ℕ → ℕ → ℝ := fun (x7 x8 x9 x10 : ℕ) => (∑ x11 ∈ x3 x7 x9, ∑ x12 ∈ x5 x8 x9, Real.cos (x6 x9 x10 (↑x12 - ↑x11))) / ↑x9; have x8 : ℕ → Bool → Finset ℕ := fun (x8 : ℕ) (x9 : Bool) => {x10 ∈ Finset.Ico (1 : ℕ) x8 | if x9 = Bool.true then Min.min x10 (x8 - x10) ≤ x8.sqrt else x8.sqrt < Min.min x10 (x8 - x10)}; have x9 : ℕ → ℕ → ℕ → Bool → ℝ := fun (x9 x10 x11 : ℕ) (x12 : Bool) => (∑ x13 ∈ x8 x11 x12, x7 x9 x10 x11 x13) * Real.log ↑x11; ∃ (x10 : ℕ), ∀ x11 ≥ x10, (∑ x13 ∈ x4 x11, if x11 ^ (6 : ℕ) < x13 ^ (5 : ℕ) ∧ x13 ≤ (2 : ℕ) * x11 then x9 (1 : ℕ) x11 x13 Bool.true else (0 : ℝ)) ≤ (1 / 25 : ℝ) * x2 x11 := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine ⟨32, fun x hx => ?_⟩
  have hempty : (∑ p ∈ x4 x, if x ^ (6 : ℕ) < p ^ (5 : ℕ) ∧ p ≤ (2 : ℕ) * x then
      x9 (1 : ℕ) x p Bool.true else (0 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero (fun p _ => ?_)
    split_ifs with h
    · exfalso
      have hp5 : p ^ (5 : ℕ) ≤ ((2 : ℕ) * x) ^ (5 : ℕ) := Nat.pow_le_pow_left h.2 5
      have hx6 : ((2 : ℕ) * x) ^ (5 : ℕ) ≤ x ^ (6 : ℕ) := by
        calc ((2 : ℕ) * x) ^ (5 : ℕ) = 32 * x ^ (5 : ℕ) := by ring
          _ ≤ x * x ^ (5 : ℕ) := Nat.mul_le_mul_right (x ^ (5 : ℕ)) hx
          _ = x ^ (6 : ℕ) := by ring
      exact absurd (lt_of_lt_of_le h.1 (le_trans hp5 hx6)) (lt_irrefl _)
    · rfl
  rw [hempty]
  have hlog : (0 : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show (1 : ℕ) ≤ x by omega))
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  show (0 : ℝ) ≤ (1 / 25 : ℝ) * ((x : ℝ) * Real.log (x : ℝ))
  positivity
