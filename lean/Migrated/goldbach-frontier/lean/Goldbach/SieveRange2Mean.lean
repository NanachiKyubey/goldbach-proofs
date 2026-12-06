import Goldbach.SieveRange2MeanAuxBand
import Goldbach.SieveRange2MeanAuxMass

/-! The marked Buchstab limit and the eventual lower bound for the minorant's mass. -/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

noncomputable section

namespace SieveRange2Mean

private lemma tendsto_L : Tendsto L atTop atTop := by
  have hscale : Tendsto (fun X : ℕ => 2 * x X) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  exact tendsto_atTop_add_const_left atTop (1 : ℝ) (Real.tendsto_log_atTop.comp hscale)

private lemma cofactor_power {X q : ℕ} (hX : 1 < x X) (hq : 0 < q) :
    x X ^ (1 - primeExponent X q) = x X / (q : ℝ) := by
  have hx := zero_lt_one.trans hX
  rw [Real.rpow_sub hx, Real.rpow_one, Real.rpow_def_of_pos hx, primeExponent,
    mul_div_cancel₀ _ (Real.log_pos hX).ne', Real.exp_log (Nat.cast_pos.mpr hq)]

private lemma uniform_slice_error (hrough : sr2_rough_count) (H : DirichletLZerosOnLine)
    {t : ℝ} (ht : sr2Range t) :
    ∃ C : ℝ, ∀ᶠ X : ℕ in atTop, 3 ≤ X ∧ ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      |sliceMean X t (x X ^ s) - sr2Omega (s / t) / t| ≤ C / L X := by
  obtain ⟨C, _, X₁, hX₁, hcount⟩ := hrough H t ht (1 / 4) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [ht.2]) (by norm_num)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop X₁] with X hX
  refine ⟨hX₁.trans hX, ?_⟩
  intro s hs
  simpa only [sliceMean, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, one_div_mul_eq_div]
    using hcount X hX s hs

end SieveRange2Mean

open SieveRange2Mean

/-- The normalized mass converges to the Buchstab density minus its mark correction. -/
theorem sr2_marked_mean_of (hrough : sr2_rough_count) (hdelay : sr2_delay) : sr2_marked_mean := by
  intro H t ht
  have ht₀ := t_pos ht
  let g (v : ℝ) := sr2Omega ((1 - v) / t)
  have hg : ContinuousOn g (Set.Icc t (1 / 2)) := by
    apply hdelay.1.comp (by fun_prop : ContinuousOn (fun v : ℝ => (1 - v) / t) _)
    intro v hv
    have hv₁ := hv.1
    have hv₂ := hv.2
    have ht₆ : (1 / 6 : ℝ) < t := (by norm_num [sr2T₀] : 1 / 6 < sr2T₀).trans ht.1
    exact ⟨(le_div_iff₀ ht₀).mpr (by linarith only [hv₂, ht.2]),
      (div_le_iff₀ ht₀).mpr (by linarith only [hv₁, ht₀, ht₆])⟩
  have hW := sr2_prime_harmonic_of t ht g hg
  have hApprox : Tendsto (fun X : ℕ => (sr2Omega (1 / t) -
      ∑ q ∈ sr2Band X t, g (primeExponent X q) / (q : ℝ)) / t) atTop (𝓝 (sr2B t)) :=
    (tendsto_const_nhds.sub hW).div_const t
  refine hApprox.congr_dist ?_
  obtain ⟨C, hcount⟩ := uniform_slice_error hrough H ht
  have herror : Tendsto (fun X : ℕ => C / L X) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using tendsto_L.inv_tendsto_atTop.const_mul C
  have hH := sr2_prime_harmonic_of t ht (fun _ => 1) continuousOn_const
  have hbudget : Tendsto (fun X : ℕ => C / L X * (1 + ∑ q ∈ sr2Band X t, (q : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa only [one_div, zero_mul] using herror.mul (hH.const_add (1 : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbudget
  filter_upwards [hcount] with X hX
  have hx := SieveRangePieces.one_lt_x hX.1
  have hx₀ : 0 < X := (by decide : 0 < (3 : ℕ)).trans_le hX.1
  have hbase : |sliceMean X t (x X) - sr2Omega (1 / t) / t| ≤ C / L X := by
    simpa only [Real.rpow_one] using hX.2 1 ⟨by norm_num, le_rfl⟩
  let B := sr2Band X t
  let A (q : ℕ) := sliceMean X t (x X / (q : ℝ)) / (q : ℝ)
  let D (q : ℕ) := (g (primeExponent X q) / (q : ℝ)) / t
  have hmark : |(∑ q ∈ B, A q) - (∑ q ∈ B, D q)| ≤ C / L X * (∑ q ∈ B, (q : ℝ)⁻¹) := by
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    have hv := band_exponent_mem hx hq
    have hs : 1 - primeExponent X q ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by linarith only [hv.2], by linarith only [hv.1, ht₀]⟩
    have h := hX.2 _ hs
    rw [cofactor_power hx (mem_filter.mp hq).2.pos] at h
    have heq : A q - D q = (sliceMean X t (x X / (q : ℝ)) -
        g (primeExponent X q) / t) * (q : ℝ)⁻¹ := by
      dsimp [A, D]
      ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  rw [dist_comm, Real.dist_eq, mass_div_eq hx₀ t, sub_div, sum_div]
  let a := sliceMean X t (x X)
  let b := sr2Omega (1 / t) / t
  let c := ∑ q ∈ B, A q
  let d := ∑ q ∈ B, D q
  change |(a - c) - (b - d)| ≤ C / L X * (1 + ∑ q ∈ B, (q : ℝ)⁻¹)
  rw [show a - c - (b - d) = (a - b) - (c - d) by ring]
  calc
    _ ≤ |a - b| + |c - d| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (a - b) 0 (c - d)
    _ ≤ C / L X + C / L X * (∑ q ∈ B, (q : ℝ)⁻¹) := add_le_add hbase hmark
    _ = _ := by ring

/-- Half of the positive marked density gives the eventual mass bound. -/
theorem sr2_mean_of (hrough : sr2_rough_count) (hdelay : sr2_delay) (hpositive : sr2_positive) :
    sr2_mean := by
  intro H t ht
  have hnum := hpositive t ⟨ht.1.le, ht.2⟩
  have hB : 0 < sr2B t := pos_of_mul_pos_right
    ((by norm_num : 0 < 1 / (10 : ℝ)^16).trans_le hnum) (t_pos ht).le
  have hlimit := sr2_marked_mean_of hrough hdelay H t ht
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    (hlimit.eventually_const_lt (show sr2B t / 2 < sr2B t by linarith))
  refine ⟨max 3 X₁, le_max_left _ _, ?_⟩
  intro X hX
  have hx := SieveRangeClosing.x_pos ((le_max_left _ _).trans hX)
  have h := (lt_div_iff₀ (by positivity : 0 < x X / 4)).mp (hX₁ X ((le_max_right _ _).trans hX))
  calc
    sr2B t * x X / 8 = (sr2B t / 2) * (x X / 4) := by ring
    _ ≤ sr2Mass X t := h.le

end
end Goldbach
