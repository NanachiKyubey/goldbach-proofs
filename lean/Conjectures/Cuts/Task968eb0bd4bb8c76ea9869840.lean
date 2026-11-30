import Mathlib
import Conjectures.JoshiAbc.HeightBridge

theorem Conjectures.Cuts.Task968eb0bd4bb8c76ea9869840 : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), ∀ (x4 x5 : ℕ), (0 : ℕ) < x4 → x4 < x5 → x4.Coprime x5 → Odd (x5 - x4) → x5 = (8 : ℕ) * x4 → (x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id < x5 ^ (2 : ℕ) → Real.log ↑(x5 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x1) * Real.log ↑((x4 * x5 * (x5 - x4) * (x5 + x4)).primeFactors.prod id) + x3) := by
  intro ε hε
  refine ⟨Real.log 64, ?_⟩
  intro u v _ _ hcop _ hv hquality
  subst v
  have hu : u = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl u)
    (by simpa [Nat.mul_comm] using dvd_mul_left u 8)
  subst u
  norm_num [Nat.primeFactors] at hquality ⊢
  have hcoef : 0 ≤ (1 : ℝ) + ε := by linarith
  have hlog : 0 ≤ Real.log 42 := Real.log_nonneg (by norm_num)
  nlinarith [mul_nonneg hcoef hlog]
