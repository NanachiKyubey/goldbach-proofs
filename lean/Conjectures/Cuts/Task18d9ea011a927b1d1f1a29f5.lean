import Mathlib

theorem Conjectures.Cuts.Task18d9ea011a927b1d1f1a29f5 :
    (∃ (x1 : ℝ), ∀ (x2 x3 : ℕ), (0 : ℕ) < x2 → (0 : ℕ) < x3 → x2.Coprime x3 → (∃ (x7 : ℕ), x7 ^ (2 : ℕ) ∣ x2 + x3 ∧ (x2 + x3) ^ (7 : ℕ) < x7 ^ (30 : ℕ)) → (∃ (x8 : ℕ), x8 ^ (2 : ℕ) ∣ Max.max x2 x3 ∧ Max.max x2 x3 ^ (7 : ℕ) < x8 ^ (30 : ℕ)) → (x2 + x3) ^ (8 : ℕ) ≤ (x2 * x3 * (x2 + x3)).primeFactors.prod id ^ (15 : ℕ) → Real.log ↑(x2 + x3) ≤ (15 / 8 : ℝ) * Real.log ↑((x2 * x3 * (x2 + x3)).primeFactors.prod id) + x1) := by
  refine ⟨0, fun a b ha _hb _hcop _h7 _h8 hle => ?_⟩
  have hsum_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left ha b
  have hcast : (((a + b : ℕ) : ℝ)) ^ (8 : ℕ) ≤ (((a * b * (a + b)).primeFactors.prod id : ℕ) : ℝ) ^ (15 : ℕ) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_le.mpr hle
  have hlog := Real.log_le_log (pow_pos hsum_pos 8) hcast
  rw [Real.log_pow, Real.log_pow] at hlog
  have h8 : ((8 : ℕ) : ℝ) = 8 := by norm_num
  have h15 : ((15 : ℕ) : ℝ) = 15 := by norm_num
  rw [h8, h15] at hlog
  linarith
