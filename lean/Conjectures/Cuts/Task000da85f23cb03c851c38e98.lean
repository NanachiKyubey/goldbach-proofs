import Mathlib

theorem Conjectures.Cuts.Task000da85f23cb03c851c38e98 :
    ∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → x2 = x3 → Real.log ((16 : ℝ) * (↑x2 ^ (2 : ℕ) + ↑x2 * ↑x3 + ↑x3 ^ (2 : ℕ))) / (2 : ℝ) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1 := by
  refine ⟨Real.log 48 / 2, ?_⟩
  intro x2 x3 _ _ hcop heq
  subst heq
  have hgcd : Nat.gcd x2 x2 = 1 := hcop.gcd_eq_one
  rw [Nat.gcd_self] at hgcd
  have h1 : x2 = 1 := hgcd
  subst h1
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrad2 : (((1 * 1 * (1 + 1)).primeFactors.prod id : ℕ) : ℝ) = 2 := by norm_num
  have hlhs : Real.log ((16 : ℝ) * ((1 : ℝ) ^ (2 : ℕ) + (1 : ℝ) * (1 : ℝ) + (1 : ℝ) ^ (2 : ℕ))) / 2 =
      Real.log 48 / 2 := by norm_num
  rw [hrad2]
  simp only [Nat.cast_one]
  rw [hlhs]
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 8) hlog2]
