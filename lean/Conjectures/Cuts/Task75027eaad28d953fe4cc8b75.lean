import Mathlib

open scoped BigOperators

theorem Conjectures.Cuts.Task75027eaad28d953fe4cc8b75 :
    ∀ (x1 : ℕ → ℂ) (x2 : ℕ) (x3 x4 x5 : ℝ),
      (0 : ℝ) ≤ x5 →
      ↑x2 * |x3 - x4| ≤ (1 : ℝ) →
      (∀ x8 ≤ x2,
        ‖∑ x10 ∈ Finset.range x8,
          x1 x10 * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x10 * x4) * Complex.I)‖ ≤ x5) →
      ‖∑ x9 ∈ Finset.range x2,
        x1 x9 * Complex.exp (↑((2 : ℝ) * Real.pi * ↑x9 * x3) * Complex.I)‖ ≤ (8 : ℝ) * x5 := by
  intro w N x y M hM hphase hpref
  rcases N with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  · let g : ℕ → ℂ := fun k =>
      w k * Complex.exp (((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) * Complex.I)
    let v : ℕ → ℂ := fun k =>
      Complex.exp (((2 * Real.pi * (k : ℝ) * (x - y) : ℝ) : ℂ) * Complex.I)
    have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k =>
      Complex.norm_exp_ofReal_mul_I _
    have hrewrite :
        (∑ k ∈ Finset.range (n + 1),
          w k * Complex.exp (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range (n + 1), v k * g k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v, g]
      rw [mul_left_comm (Complex.exp _) (w k) (Complex.exp _), ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hv_step : ∀ k : ℕ, ‖v (k + 1) - v k‖ ≤ 2 * Real.pi * |x - y| := by
      intro k
      have hfactor : v (k + 1) =
          v k * Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) := by
        dsimp only [v]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hfactor, ← mul_sub_one, norm_mul, hv_norm k, one_mul]
      calc
        ‖Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1‖
            ≤ ‖(2 * Real.pi * (x - y) : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = 2 * Real.pi * |x - y| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have habel := Finset.sum_range_by_parts (M := ℂ) v g (n + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul] at habel
    have hhead : ‖v n * ∑ k ∈ Finset.range (n + 1), g k‖ ≤ M := by
      rw [norm_mul, hv_norm n, one_mul]
      exact hpref (n + 1) le_rfl
    have htail :
        ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ j ∈ Finset.range (i + 1), g j‖ ≤
          (n : ℝ) * (2 * Real.pi * |x - y| * M) := by
      calc
        ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ j ∈ Finset.range (i + 1), g j‖
            ≤ ∑ i ∈ Finset.range n,
                ‖(v (i + 1) - v i) * ∑ j ∈ Finset.range (i + 1), g j‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, (2 * Real.pi * |x - y| * M) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i + 1 ≤ n + 1 := by
              have := Finset.mem_range.mp hi
              omega
            rw [norm_mul]
            exact mul_le_mul (hv_step i) (hpref (i + 1) hi') (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * (2 * Real.pi * |x - y| * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_step : (n : ℝ) * |x - y| ≤ 1 := by
      have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      exact le_trans (mul_le_mul_of_nonneg_right hnle (abs_nonneg _)) hphase
    have htail' : (n : ℝ) * (2 * Real.pi * |x - y| * M) ≤ 2 * Real.pi * M := by
      have h2piM : 0 ≤ 2 * Real.pi * M := by positivity
      calc
        (n : ℝ) * (2 * Real.pi * |x - y| * M) = ((n : ℝ) * |x - y|) * (2 * Real.pi * M) := by ring
        _ ≤ 1 * (2 * Real.pi * M) := mul_le_mul_of_nonneg_right hN_step h2piM
        _ = 2 * Real.pi * M := one_mul _
    have hpi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    rw [hrewrite, habel]
    calc
      ‖v n * ∑ k ∈ Finset.range (n + 1), g k -
          ∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ j ∈ Finset.range (i + 1), g j‖
          ≤ ‖v n * ∑ k ∈ Finset.range (n + 1), g k‖ +
              ‖∑ i ∈ Finset.range n, (v (i + 1) - v i) * ∑ j ∈ Finset.range (i + 1), g j‖ :=
            norm_sub_le _ _
      _ ≤ M + 2 * Real.pi * M := add_le_add hhead (htail.trans htail')
      _ ≤ (8 : ℝ) * M := by nlinarith
