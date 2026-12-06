import Mathlib
import GRHCompact.Statements
import Goldbach.DoubleSieveTwistLocal
import Goldbach.DoubleSieveTwistResidue
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.ZeroCountHolds
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.SumIndicatorLeZsumR

/-!
# Double sieve, module T, stage 4: the sum over the zeros

For a primitive character and zeros `ρ = 1/2 + iγ` with `|γ - τ| ≤ T ≤ u + 1`:
`Σ ord(ρ) / |ρ - iτ| ≤ C log² (2 N u (|τ| + 2))`, from the zero count in unit windows
(`zeroCount_holds`) centred at `τ ± j`, `0 ≤ j ≤ T`. Consequently the residue sum
`Σ ord(ρ) · weight τ u ρ` is `O(√u log²)`.
-/

open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory.Mem.An

namespace Goldbach.DSTwist

open Classical in
/-- A zero on the critical line within `T` of the height `τ` lies in one of the unit windows
centred at `τ ± j`, and its distance from `iτ` is at least `(j + 1)/4`. -/
theorem recip_le_windows {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (τ T : ℝ) (ρ : ℂ)
    (hre : ρ.re = 1 / 2) (hT : |ρ.im - τ| ≤ T) (hL : LFunction χ ρ = 0) :
    1 / ‖ρ - τ * I‖ ≤ ∑ j ∈ Finset.range (⌊T⌋₊ + 1), 4 * ((j : ℝ) + 1)⁻¹ *
      ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0)) := by
  have hnn : ∀ j : ℕ, (0 : ℝ) ≤ 4 * ((j : ℝ) + 1)⁻¹ *
      ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
        (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0)) := by
    intro j
    apply mul_nonneg (by positivity)
    apply add_nonneg <;> split_ifs <;> norm_num
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = ⌊|ρ.im - τ|⌋₊ := ⟨_, rfl⟩
  have hjle : (j₀ : ℝ) ≤ |ρ.im - τ| := by
    rw [hj₀]
    exact Nat.floor_le (abs_nonneg _)
  have hjlt : |ρ.im - τ| < j₀ + 1 := by
    rw [hj₀]
    exact Nat.lt_floor_add_one _
  have hjT : j₀ ≤ ⌊T⌋₊ := by
    rw [hj₀]
    exact Nat.floor_mono hT
  have hind : (1 : ℝ) ≤ (if ρ ∈ zerosIn χ (τ + j₀) 1 then 1 else 0) +
      (if ρ ∈ zerosIn χ (τ - j₀) 1 then 1 else 0) := by
    rcases le_or_gt 0 (ρ.im - τ) with hd0 | hd0
    · have hmem : ρ ∈ zerosIn χ (τ + j₀) 1 := by
        refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, hL⟩
        have hab : |ρ.im - τ| = ρ.im - τ := abs_of_nonneg hd0
        rw [abs_le]
        constructor <;> linarith
      rw [if_pos hmem]
      split_ifs <;> norm_num
    · have hmem : ρ ∈ zerosIn χ (τ - j₀) 1 := by
        refine ⟨by rw [hre]; norm_num, by rw [hre]; norm_num, ?_, hL⟩
        have hab : |ρ.im - τ| = -(ρ.im - τ) := abs_of_neg hd0
        rw [abs_le]
        constructor <;> linarith
      rw [if_pos hmem]
      split_ifs <;> norm_num
  have hnorm : ((j₀ : ℝ) + 1) / 4 ≤ ‖ρ - τ * I‖ := by
    have h1 : (1 / 2 : ℝ) ≤ ‖ρ - τ * I‖ := by
      have h := Complex.abs_re_le_norm (ρ - τ * I)
      have e : (ρ - τ * I).re = 1 / 2 := by simp [hre]
      rw [e, abs_of_pos (by norm_num)] at h
      exact h
    have h2 : |ρ.im - τ| ≤ ‖ρ - τ * I‖ := by
      have h := Complex.abs_im_le_norm (ρ - τ * I)
      have e : (ρ - τ * I).im = ρ.im - τ := by simp
      rw [e] at h
      exact h
    linarith
  have hpos : (0 : ℝ) < (j₀ : ℝ) + 1 := by positivity
  have hrec : 1 / ‖ρ - τ * I‖ ≤ 4 * ((j₀ : ℝ) + 1)⁻¹ := by
    calc 1 / ‖ρ - τ * I‖ ≤ 1 / (((j₀ : ℝ) + 1) / 4) :=
          one_div_le_one_div_of_le (by positivity) hnorm
      _ = 4 * ((j₀ : ℝ) + 1)⁻¹ := by rw [one_div_div, div_eq_mul_inv]
  calc 1 / ‖ρ - τ * I‖ ≤ 4 * ((j₀ : ℝ) + 1)⁻¹ := hrec
    _ ≤ 4 * ((j₀ : ℝ) + 1)⁻¹ * ((if ρ ∈ zerosIn χ (τ + j₀) 1 then 1 else 0) +
          (if ρ ∈ zerosIn χ (τ - j₀) 1 then 1 else 0)) :=
        le_mul_of_one_le_right (by positivity) hind
    _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ => 4 * ((j : ℝ) + 1)⁻¹ *
          ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0)))
        (fun j _ => hnn j) (Finset.mem_range.mpr (by omega))

open Classical in
/-- The reciprocal sum over the zeros within `T ≤ u + 1` of the height `τ`. -/
theorem zero_recip_sum : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ.IsPrimitive → ∀ (τ u T : ℝ), 2 ≤ u → 0 ≤ T → T ≤ u + 1 → ∀ Z : Finset ℂ,
    (∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ |ρ.im - τ| ≤ T ∧ LFunction χ ρ = 0) →
    ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (1 / ‖ρ - τ * I‖) ≤
      C * Real.log (2 * N * u * (|τ| + 2)) ^ 2 := by
  obtain ⟨C0, hC0⟩ := zeroCount_holds
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max C0 0 := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact le_max_right _ _
  have hCD : C0 ≤ D := by
    rw [hD]
    exact le_max_left _ _
  refine ⟨16 * D + 1, by positivity, ?_⟩
  intro N _ χ hχ τ u T hu hT0 hTu Z hZ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hτ0 := abs_nonneg τ
  have hL2 : 2 ≤ Real.log (2 * N * u * (|τ| + 2)) := two_le_bigLog hu
  have hbig : 4 * u ≤ 2 * N * u * (|τ| + 2) := by
    have h1 : (2 : ℝ) ≤ N * (|τ| + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * u)]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊T⌋₊ := ⟨_, rfl⟩
  have hMT : (M : ℝ) ≤ T := by
    rw [hM]
    exact Nat.floor_le hT0
  have hharm : ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1)⁻¹ ≤
      1 + Real.log (2 * N * u * (|τ| + 2)) := by
    have h := harmonic_le_one_add_log (M + 1)
    have e : ((harmonic (M + 1) : ℚ) : ℝ) = ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1)⁻¹ := by
      simp [harmonic]
    rw [e] at h
    refine h.trans ?_
    have h3 : Real.log ((M + 1 : ℕ) : ℝ) ≤ Real.log (2 * N * u * (|τ| + 2)) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    linarith
  set L := Real.log (2 * N * u * (|τ| + 2)) with hL
  have hL0 : 0 ≤ L := by linarith
  have hwin : ∀ t : ℝ, |t - τ| ≤ u + 1 → zsumR χ t 1 (fun _ => 1) ≤ D * L := by
    intro t ht
    have h1 := hC0 N χ hχ t
    have hlog0 : 0 ≤ Real.log (N * (|t| + 2)) :=
      Real.log_nonneg (by nlinarith [abs_nonneg t])
    calc zsumR χ t 1 (fun _ => 1) ≤ C0 * Real.log (N * (|t| + 2)) := h1
      _ ≤ D * Real.log (N * (|t| + 2)) := mul_le_mul_of_nonneg_right hCD hlog0
      _ ≤ D * L := mul_le_mul_of_nonneg_left (log_le_bigLog hu (abs_le_of_abs_sub_le ht)) hD0
  have hfin' : ∀ t : ℝ, (zerosIn χ t 1).Finite := fun t =>
    (ZeroWindow.finite_and_one_le_zmult N χ t 1).1
  have hsplit : ∀ j : ℕ, ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (4 * ((j : ℝ) + 1)⁻¹ *
        ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
          (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0))) =
      4 * ((j : ℝ) + 1)⁻¹ *
        (∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
          ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0)) := by
    intro j
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  calc ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (1 / ‖ρ - τ * I‖)
      ≤ ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * ∑ j ∈ Finset.range (M + 1), 4 * ((j : ℝ) + 1)⁻¹ *
          ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨h1, h2, h3⟩ := hZ ρ hρ
        have h4 := recip_le_windows χ τ T ρ h1 h2 h3
        rw [← hM] at h4
        exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = ∑ j ∈ Finset.range (M + 1), ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (4 * ((j : ℝ) + 1)⁻¹ *
          ((if ρ ∈ zerosIn χ (τ + j) 1 then 1 else 0) +
            (if ρ ∈ zerosIn χ (τ - j) 1 then 1 else 0))) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (M + 1), 4 * ((j : ℝ) + 1)⁻¹ * (2 * (D * L)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : (j : ℝ) ≤ M := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        rw [hsplit j]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e1 := (sum_indicator_le_zsumR χ (τ + j) 1 Z (hfin' _)).trans
          (hwin (τ + j) (by rw [abs_le]; constructor <;> linarith))
        have e2 := (sum_indicator_le_zsumR χ (τ - j) 1 Z (hfin' _)).trans
          (hwin (τ - j) (by rw [abs_le]; constructor <;> linarith))
        linarith
    _ = 8 * (D * L) * ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1)⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ ≤ 8 * (D * L) * (1 + L) :=
        mul_le_mul_of_nonneg_left hharm (mul_nonneg (by norm_num) (mul_nonneg hD0 hL0))
    _ ≤ 8 * (D * L) * (2 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (mul_nonneg hD0 hL0))
    _ = 16 * D * L ^ 2 := by ring
    _ ≤ (16 * D + 1) * L ^ 2 := by nlinarith [sq_nonneg L]

theorem norm_weight_of_re_half {τ u : ℝ} (hu : 0 < u) {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖weight τ u ρ‖ = Real.sqrt u * (1 / ‖ρ - τ * I‖) := by
  have e : (ρ - τ * I).re = 1 / 2 := by simp [hre]
  rw [weight, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, e, ← Real.sqrt_eq_rpow,
    div_eq_mul_one_div]

/-- The residue sum over the zeros is `≤ √u · Σ ord / |ρ - iτ|`. -/
theorem norm_zero_sum_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {τ u : ℝ} (hu : 0 < u)
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ.re = 1 / 2) :
    ‖∑ ρ ∈ Z, (zmult χ ρ : ℂ) * weight τ u ρ‖ ≤
      Real.sqrt u * ∑ ρ ∈ Z, (zmult χ ρ : ℝ) * (1 / ‖ρ - τ * I‖) := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [norm_mul, Complex.norm_natCast, norm_weight_of_re_half hu (hZ ρ hρ)]
  exact le_of_eq (by ring)

end Goldbach.DSTwist
