import Mathlib

theorem Conjectures.Cuts.Refuteab5a865f85d459878beeb43e : ¬ ((∀ (x1 : ℝ), Real.exp (10 : ℝ) < x1 → x1 ≤ (10 : ℝ) ^ (12 : ℕ) → |∑ x4 ∈ Finset.Icc (1 : ℕ) ⌊x1⌋₊ with Nat.Prime x4, Real.log (↑x4 : ℝ) - x1| ≤ 2964e-9 * x1 / Real.log x1) ∧ |∑ x1 ∈ Finset.range ⌈Real.exp (10 : ℝ)⌉₊ with Nat.Prime x1, (1 : ℝ) / (↑x1 : ℝ) - (Real.log (Real.log (Real.exp (10 : ℝ))) + (Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ))))| ≤ 1614e-6) := by
  intro h
  have he : Real.exp 10 < 60000 := calc
    Real.exp 10 = Real.exp 1 ^ 10 := by simp
    _ ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ < 60000 := by norm_num
  have small (t : ℝ) (hlo : 60000 ≤ t) (hhi : t ≤ 60001) :
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 1 / 5 := by
    have hlog : 1 ≤ Real.log t :=
      (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
    refine (h.1 t (he.trans_le hlo) (hhi.trans (by norm_num))).trans ?_
    apply (div_le_iff₀ (by linarith : 0 < Real.log t)).mpr
    linarith
  have h₁ := small 60000 (by norm_num) (by norm_num)
  have h₂ := small 60000.5 (by norm_num) (by norm_num)
  have same : ⌊(60000.5 : ℝ)⌋₊ = ⌊(60000 : ℝ)⌋₊ := by norm_num
  rw [same] at h₂
  linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
