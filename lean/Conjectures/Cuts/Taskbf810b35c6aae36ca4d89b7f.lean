import Mathlib

theorem Conjectures.Cuts.Taskbf810b35c6aae36ca4d89b7f :
    ∀ (x1 : ℕ), Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → (0 : ℕ) < x6 → x5.Coprime x6 → x5 = x6 → Real.log ((16 : ℝ) * (↑x5 ^ (2 : ℕ) + ↑x5 * ↑x6 + ↑x6 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x5 * x6 * (x5 + x6)).primeFactors.prod id) + x4 := by
  intro x1 _ hx1
  refine ⟨Real.log 48 / 2, ?_⟩
  intro x5 x6 _ _ hcop heq
  subst heq
  have hgcd : Nat.gcd x5 x5 = 1 := hcop.gcd_eq_one
  rw [Nat.gcd_self] at hgcd
  have h1 : x5 = 1 := hgcd
  subst h1
  have hx : (7 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx1
  have hden : (0 : ℝ) < ((x1 : ℝ) - 3) * ((x1 : ℝ) + 1) := by nlinarith
  have hc : (0 : ℝ) ≤ 1 + 4 * (x1 : ℝ) / (((x1 : ℝ) - 3) * ((x1 : ℝ) + 1)) := by
    have hq : (0 : ℝ) ≤ 4 * (x1 : ℝ) / (((x1 : ℝ) - 3) * ((x1 : ℝ) + 1)) :=
      div_nonneg (by positivity) hden.le
    linarith
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrad2 : (((1 * 1 * (1 + 1)).primeFactors.prod id : ℕ) : ℝ) = 2 := by norm_num
  have hlhs : Real.log ((16 : ℝ) * ((1 : ℝ) ^ (2 : ℕ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) ^ (2 : ℕ))) / 2 =
      Real.log 48 / 2 := by norm_num
  rw [hrad2]
  simp only [Nat.cast_one]
  rw [hlhs]
  nlinarith [mul_nonneg hc hlog2]
