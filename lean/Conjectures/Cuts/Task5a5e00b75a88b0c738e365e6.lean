import Mathlib

theorem Conjectures.Cuts.Task5a5e00b75a88b0c738e365e6 :
    (∀ (x1 : ℝ) (x2 : ℕ) [x3 : NeZero x2] (x4 : DirichletCharacter ℂ x2), (100 : ℝ) ≤ x1 → ‖∑ x6 ∈ Finset.Icc (1 : ℕ) ⌊x1 ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime x6, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x6) : ℂ) * (x4 : ZMod x2 → ℂ) (↑x6 : ZMod x2)‖ ≤ Real.log (4 : ℝ) * x1 ^ (1 / 3 : ℝ)) := by
  intro x q _ χ hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hy0 : (0 : ℝ) ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  calc
    ‖∑ n ∈ Finset.Icc (1 : ℕ) ⌊x ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime n,
        (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖
      ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime n,
          ‖(↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) n) : ℂ) * (χ : ZMod q → ℂ) (↑n : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x ^ (1 / 3 : ℝ)⌋₊ with Nat.Prime n, Real.log (n : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hp : Nat.Prime n := (Finset.mem_filter.mp hn).2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
        nlinarith
    _ = Chebyshev.theta (x ^ (1 / 3 : ℝ)) := by
        rw [Chebyshev.theta]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor <;> rintro ⟨⟨h1, h2⟩, hp⟩ <;> exact ⟨⟨by omega, h2⟩, hp⟩
    _ ≤ Real.log (4 : ℝ) * x ^ (1 / 3 : ℝ) := Chebyshev.theta_le_log4_mul_x hy0
