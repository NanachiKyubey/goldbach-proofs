import Goldbach.MajorArcSqrtAuxExplicit
import Goldbach.MajorArcSqrtAuxOscillatory

/-! Partial summation of the explicit formula on a dyadic block. -/

namespace Goldbach

open Finset GlobalTheory.Mem.An GlobalTheory.ExplicitFormulaRight MeasureTheory
open scoped Classical Interval

private theorem norm_twist_slope (β : ℝ) :
    ‖(((2 * Real.pi * β : ℝ) : ℂ) * Complex.I)‖ ≤ 8 * |β| := by
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_four]) (abs_nonneg _)

/-- The centered primitive character sum on `(X,Y]` with `X ≤ Y ≤ 2X`. -/
theorem majorArc_primitive_block (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (X Y : ℕ) (β : ℝ), 2 ≤ X → X ≤ Y → Y ≤ 2 * X → |β| ≤ 1 / 2 →
        ‖∑ n ∈ Ioc X Y, majorArcCentered χ n * e (n * β)‖ ≤
          C * Real.sqrt X * Real.sqrt (1 + (X : ℝ) * |β|) * Real.log (2 * q * X) ^ 2 := by
  obtain ⟨A, hA, hExplicit⟩ := majorArc_dyadic_explicit H
  obtain ⟨B, hB, hRecip⟩ := majorArc_zero_reciprocal_bound H
  refine ⟨10 * A + 1000 * B, by positivity, ?_⟩
  intro q _ χ hχ X Y β hX hXY hYX hβ
  let x : ℝ := X
  let y : ℝ := Y
  have hx : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast hXY
  have hyx : y ≤ 2 * x := by
    dsimp [x, y]
    exact_mod_cast hYX
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  let L := Real.log (2 * (q : ℝ) * x)
  let E := A * L ^ 2
  let F := (zfin χ 0 x).toFinset
  let W (u : ℝ) := e (u * β)
  let W' (u : ℝ) := (((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * W u
  let P (u : ℝ) := ∑ n ∈ Icc 0 ⌊u⌋₊, majorArcCentered χ n
  let Z (u : ℝ) := ∑ ρ ∈ F, (zmult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ)
  let Z' (u : ℝ) := ∑ ρ ∈ F, (zmult χ ρ : ℂ) * ((u : ℂ) ^ (ρ - 1))
  let R (u : ℝ) := P u + Z u
  let zeros := ∑ ρ ∈ F, (zmult χ ρ : ℂ) *
    ∫ u in x..y, (u : ℂ) ^ (ρ - 1) * W u
  have hZeq (u : ℝ) : Z u = zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ) :=
    (finsum_mem_eq_finite_toFinset_sum _ (zfin χ 0 x)).symm
  have hR (u : ℝ) (hu : u ∈ Set.Icc x y) : ‖R u‖ ≤ E := by
    dsimp only [R]
    rw [hZeq]
    exact hExplicit q χ hχ hx hu.1 (hu.2.trans hyx)
  have hρ (ρ : ℂ) (hmem : ρ ∈ F) : ρ.re = 1 / 2 := by
    obtain ⟨h0, h1, _, hzero⟩ := (zfin χ 0 x).mem_toFinset.mp hmem
    exact H q χ ρ h0 h1 hzero
  have hW (u : ℝ) : ‖W u‖ = 1 := norm_e _
  have hWD (u : ℝ) : HasDerivAt W (W' u) u := majorArc_hasDerivAt_twist β u
  have hWD_eq : deriv W = W' := funext fun u => (hWD u).deriv
  have hCW : Continuous W := majorArc_continuous_twist β
  have hCW' : Continuous W' := continuous_const.mul hCW
  have hZDeriv (u : ℝ) (hu : u ∈ Set.Icc x y) : HasDerivAt Z (Z' u) u := by
    apply HasDerivAt.fun_sum
    intro ρ hmem
    have hn : ρ - 1 ≠ -1 := by
      intro he
      have h := congrArg Complex.re he
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, hρ ρ hmem] at h
      norm_num at h
    have hp := hasDerivAt_ofReal_cpow_const' (hx0.trans_le hu.1).ne' hn
    simpa only [sub_add_cancel] using hp.const_mul (zmult χ ρ : ℂ)
  have hCZ : ContinuousOn Z (Set.Icc x y) :=
    fun u hu => (hZDeriv u hu).continuousAt.continuousWithinAt
  have hCZ' : ContinuousOn Z' (Set.Icc x y) := by
    apply continuousOn_finsetSum
    intro ρ _
    refine continuousOn_const.mul ?_
    have hc := majorArc_continuousOn_zero_integrand ρ 0
    have he : e 0 = 1 := by simp [e]
    simp only [mul_zero, he, mul_one] at hc
    exact hc.mono fun u hu => hx0.trans_le hu.1
  have hW'P : IntervalIntegrable (fun u => W' u * P u) volume x y := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).2
    exact integrableOn_mul_sum_Icc (majorArcCentered χ) hx0.le hCW'.continuousOn.integrableOn_Icc
  have hW'Z : IntervalIntegrable (fun u => W' u * Z u) volume x y :=
    (hCW'.continuousOn.mul hCZ).intervalIntegrable_of_Icc hxy
  have hW'R : (∫ u in x..y, W' u * R u) =
      (∫ u in x..y, W' u * P u) + (∫ u in x..y, W' u * Z u) := by
    simpa only [R, mul_add] using intervalIntegral.integral_add hW'P hW'Z
  have hab : (∑ n ∈ Ioc X Y, majorArcCentered χ n * W n) =
      W y * P y - W x * P x - ∫ u in x..y, W' u * P u := by
    have he := sum_mul_eq_sub_sub_integral_mul' (majorArcCentered χ) hXY
      (f := W) (fun u _ => (hWD u).differentiableAt)
      (hWD_eq.symm ▸ hCW'.continuousOn.integrableOn_Icc)
    rw [hWD_eq, ← intervalIntegral.integral_of_le hxy] at he
    simpa only [x, y, P, Nat.floor_natCast, mul_comm] using he
  have hIntegrateZeros : (∫ u in x..y, W u * Z' u) = zeros := by
    have h : (fun u => W u * Z' u) = fun u : ℝ =>
        ∑ ρ ∈ F, (zmult χ ρ : ℂ) * ((u : ℂ) ^ (ρ - 1) * W u) := by
      funext u
      dsimp only [Z']
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h, intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul ..
    · intro ρ _
      have hc : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (ρ - 1) * W u) (Set.Icc x y) :=
        (majorArc_continuousOn_zero_integrand ρ β).mono fun u hu => hx0.trans_le hu.1
      exact (continuousOn_const.mul hc).intervalIntegrable_of_Icc hxy
  have hParts : zeros = W y * Z y - W x * Z x - ∫ u in x..y, W' u * Z u := by
    rw [← hIntegrateZeros]
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
    · exact fun u _ => hWD u
    · rw [Set.uIcc_of_le hxy]
      exact hZDeriv
    · exact hCW'.intervalIntegrable x y
    · exact hCZ'.intervalIntegrable_of_Icc hxy
  have hDecomp : (∑ n ∈ Ioc X Y, majorArcCentered χ n * W n) =
      (W y * R y - W x * R x - ∫ u in x..y, W' u * R u) - zeros := by
    rw [hab, hW'R, hParts]
    dsimp only [R]
    ring
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hInt : ‖∫ u in x..y, W' u * R u‖ ≤ (8 * |β| * E) * (y - x) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro u hu
    rw [Set.uIoc_of_le hxy] at hu
    change ‖((((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * W u) * R u‖ ≤ _
    rw [norm_mul, norm_mul, hW, mul_one]
    exact mul_le_mul (norm_twist_slope β) (hR u (Set.Ioc_subset_Icc_self hu)) (norm_nonneg _) (by positivity)
  have hEnds (u : ℝ) (hu : u ∈ Set.Icc x y) : ‖W u * R u‖ ≤ E := by
    rw [norm_mul, hW, one_mul]
    exact hR u hu
  let S := Real.sqrt (1 + x * |β|)
  have hScale : 1 + x * |β| ≤ Real.sqrt x * S := by
    have h0 : 0 ≤ 1 + x * |β| := by positivity
    have hle : 1 + x * |β| ≤ x := by
      have he := mul_le_mul_of_nonneg_left hβ hx0.le
      linarith only [he, hx]
    calc
      _ = S * S := (Real.mul_self_sqrt h0).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
  have hRnorm : ‖W y * R y - W x * R x - ∫ u in x..y, W' u * R u‖ ≤
      10 * A * Real.sqrt x * S * L ^ 2 := by
    calc
      _ ≤ E + E + (8 * |β| * E) * (y - x) :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add (hEnds y ⟨hxy, le_rfl⟩) (hEnds x ⟨le_rfl, hxy⟩))) hInt)
      _ ≤ (10 * E) * (1 + x * |β|) := by
        have hlen := mul_le_mul_of_nonneg_left (show y - x ≤ x by linarith only [hyx])
          (show 0 ≤ 8 * |β| * E by positivity)
        nlinarith only [hlen, hE0, mul_nonneg (mul_nonneg hx0.le (abs_nonneg β)) hE0]
      _ ≤ (10 * E) * (Real.sqrt x * S) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = _ := by dsimp only [E]; ring
  have hZeros : ‖zeros‖ ≤ 1000 * B * Real.sqrt x * S * L ^ 2 := by
    calc
      _ ≤ ∑ ρ ∈ F, (zmult χ ρ : ℝ) * (1000 * Real.sqrt x * S / ‖ρ‖) := by
        apply (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro ρ hmem
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (majorArc_zero_integral_le (hρ ρ hmem) hx0 hxy hyx β)
          (Nat.cast_nonneg _)
      _ = (1000 * Real.sqrt x * S) * zsumR χ 0 x (fun ρ => 1 / ‖ρ‖) := by
        rw [zsumR_eq, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1000 * Real.sqrt x * S) * (B * L ^ 2) :=
        mul_le_mul_of_nonneg_left (hRecip q χ hχ x hx).2 (by positivity)
      _ = _ := by ring
  change ‖∑ n ∈ Ioc X Y, majorArcCentered χ n * W n‖ ≤
    (10 * A + 1000 * B) * Real.sqrt x * S * L ^ 2
  rw [hDecomp]
  exact (norm_sub_le _ _).trans ((add_le_add hRnorm hZeros).trans_eq (by ring))

end Goldbach
