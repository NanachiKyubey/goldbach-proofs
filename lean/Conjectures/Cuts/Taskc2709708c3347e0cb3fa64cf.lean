import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem Conjectures.Cuts.Taskc2709708c3347e0cb3fa64cf : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℂ := fun (x2 : ℕ) (x3 : ℝ) => ∑ x4 ∈ Finset.range (x2 + (1 : ℕ)), (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x4) : ℂ) * x1 ((↑x4 : ℝ) * x3); have x3 : ℕ → ℕ := fun (x3 : ℕ) => Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ); have x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x5 : ℕ → ℕ := fun (x5 : ℕ) => (256 : ℕ) * x4 x5 * x3 x5; have x6 : ℕ → Set ℝ := fun (x6 : ℕ) => {x7 : ℝ | ∃ (x8 : ℕ) (x9 : ℕ), (1 : ℕ) ≤ x8 ∧ x8 ≤ x4 x6 ∧ x9 ≤ x8 ∧ x9.Coprime x8 ∧ |x7 - (↑x9 : ℝ) / (↑x8 : ℝ)| ≤ (↑(x5 x6) : ℝ) / ((↑x8 : ℝ) * (↑x6 : ℝ))}; ∀ (x7 : ℝ), (0 : ℝ) < x7 → (1 : ℝ) < x7 → ∃ (x10 : ℕ), ∀ x11 ≥ x10, ∀ x13 ∈ Set.Icc (0 : ℝ) (1 : ℝ), x13 ∉ x6 x11 → ‖x2 x11 x13‖ ≤ (↑x11 : ℝ) ^ ((3 / 4 : ℝ) + x7)) := by
  intro phase sum expLen cutoff height arcs e _ he
  refine ⟨64, ?_⟩
  intro n hn t _ _
  have hnR : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hone : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hroot : (8 : ℝ) ≤ Real.sqrt n := by
    have hs := Real.sq_sqrt hpos.le
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hpow : (8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow] at hroot
    exact hroot.trans (Real.rpow_le_rpow_of_exponent_le hone (by norm_num))
  have hunit (u : ℝ) : ‖phase u‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)
  calc
    ‖sum n t‖ ≤ ∑ k ∈ Finset.range (n + 1),
        ‖(↑(ArithmeticFunction.vonMangoldt k) : ℂ) * phase ((k : ℝ) * t)‖ :=
      norm_sum_le _ _
    _ = Chebyshev.psi n := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ (Real.log 4 + 4) * (n : ℝ) := Chebyshev.psi_le_const_mul_self hpos.le
    _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ = (n : ℝ) ^ ((3 / 4 : ℝ) + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    _ ≤ (n : ℝ) ^ ((3 / 4 : ℝ) + e) :=
      Real.rpow_le_rpow_of_exponent_le hone (by linarith)
