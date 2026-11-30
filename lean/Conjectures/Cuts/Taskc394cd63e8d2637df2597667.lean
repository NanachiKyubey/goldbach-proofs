import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

theorem Conjectures.Cuts.Taskc394cd63e8d2637df2597667 : (∀ (x1 : ℕ), (16 : ℕ) ≤ x1 → ∑ x3 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) with x1 < x3 ∧ (50 : ℕ) * x3 < (51 : ℕ) * x1 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ)), ArithmeticFunction.vonMangoldt x3 * ArithmeticFunction.vonMangoldt (x3 + (2 : ℕ)) ≤ ↑{x3 ∈ Finset.range ((2 : ℕ) * x1 + (1 : ℕ)) | x1 < x3 ∧ (50 : ℕ) * x3 < (51 : ℕ) * x1 ∧ Nat.Prime x3 ∧ Nat.Prime (x3 + (2 : ℕ))}.card * ((4 : ℝ) * Real.log ↑x1 ^ (2 : ℕ))) := by
  intro X hX
  have hXR : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by linarith)
  have hterm : ∀ x ∈ (Finset.range (2 * X + 1)).filter (fun x => X < x ∧
      50 * x < 51 * X ∧ Nat.Prime x ∧ Nat.Prime (x + 2)),
      ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (x + 2)
        ≤ 4 * Real.log X ^ 2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, hXx, h50, hp, hp2⟩ := hx
    have h50r : (x : ℝ) * 50 < 51 * X := by
      have h50' : (50 : ℝ) * x < 51 * X := by exact_mod_cast h50
      linarith
    have hxr : (X : ℝ) < x := by exact_mod_cast hXx
    have hb1 : (x : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have hb2 : ((x + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have h1 : Real.log x ≤ 2 * Real.log X := by
      calc Real.log x ≤ Real.log ((X : ℝ) ^ 2) :=
            (Real.log_le_log_iff (by linarith) (by positivity)).mpr hb1
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    have h2 : Real.log ((x + 2 : ℕ) : ℝ) ≤ 2 * Real.log X := by
      calc Real.log ((x + 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ 2) :=
            (Real.log_le_log_iff (by positivity) (by positivity)).mpr hb2
        _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
    calc ArithmeticFunction.vonMangoldt x * ArithmeticFunction.vonMangoldt (x + 2)
        = Real.log x * Real.log ((x + 2 : ℕ) : ℝ) := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp,
            ArithmeticFunction.vonMangoldt_apply_prime hp2]
      _ ≤ (2 * Real.log X) * (2 * Real.log X) :=
          mul_le_mul h1 h2 (Real.log_nonneg (by push_cast; linarith)) (by linarith)
      _ = 4 * Real.log X ^ 2 := by ring
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  simpa [nsmul_eq_mul] using hsum
