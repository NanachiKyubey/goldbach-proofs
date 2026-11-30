import Mathlib

theorem Conjectures.Cuts.Taskbe84f142ca05ad4aa5487fd5 : (∀ (x1 : ℝ → ℂ) (x2 x3 x4 : ℕ),   (0 : ℕ) < x2 →     x2 ≤ x3 →       Even x3 →         MeasureTheory.MemLp x1 (2 : ENNReal) (MeasureTheory.MeasureSpace.volume.restrict (Set.Ioc (0 : ℝ) (1 : ℝ))) →           (∑ x9 ∈ Finset.range x4,               have x10 : ℕ := x3 + (2 : ℕ) * x9;               (‖∫ (x11 : ℝ) in (0 : ℝ)..(1 : ℝ), x1 x11 * Complex.exp (↑((2 : ℝ) * Real.pi * (-↑x10 * x11)) * Complex.I)‖ / ↑x10) ^ (2 : ℕ)) ≤             (∫ (x9 : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x1 x9‖ ^ (2 : ℕ)) / ↑x2 ^ (2 : ℕ)) := by
  intro f X n H hX hn _ hmem
  let coeff (m : ℕ) : ℂ :=
    ∫ t in (0 : ℝ)..1,
      f t * Complex.exp (↑((2 : ℝ) * Real.pi * (-(m : ℝ) * t)) * Complex.I)
  have hcoeff (m : ℕ) : fourierCoeffOn zero_lt_one f (m : ℤ) = coeff m := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [coeff, smul_eq_mul, fourier_coe_apply]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  let frequencies : ℕ ↪ ℤ := ⟨fun j => ((n + 2 * j : ℕ) : ℤ), by
    intro a b hab
    have h : n + 2 * a = n + 2 * b := Int.ofNat_inj.mp hab
    omega⟩
  have hParseval := hasSum_sq_fourierCoeffOn zero_lt_one hmem
  have henergy := sum_le_hasSum ((Finset.range H).map frequencies)
    (fun i _ => sq_nonneg ‖fourierCoeffOn zero_lt_one f i‖) hParseval
  simp only [Finset.sum_map, sub_zero, inv_one, one_smul] at henergy
  change (∑ j ∈ Finset.range H, ‖fourierCoeffOn zero_lt_one f
    ((n + 2 * j : ℕ) : ℤ)‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 at henergy
  simp_rw [hcoeff] at henergy
  have hX_real : (0 : ℝ) < X := by exact_mod_cast hX
  change (∑ j ∈ Finset.range H, (‖coeff (n + 2 * j)‖ / (↑(n + 2 * j) : ℝ)) ^ 2) ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range H, (‖coeff (n + 2 * j)‖ / (X : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj : X ≤ n + 2 * j := by omega
      have hj_real : (X : ℝ) ≤ (↑(n + 2 * j) : ℝ) := by exact_mod_cast hj
      exact (sq_le_sq₀ (by positivity) (by positivity)).2
        (div_le_div_of_nonneg_left (norm_nonneg _) hX_real hj_real)
    _ = (∑ j ∈ Finset.range H, ‖coeff (n + 2 * j)‖ ^ 2) / (X : ℝ) ^ 2 := by
      simp_rw [div_pow]
      rw [Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right henergy (sq_nonneg (X : ℝ))
