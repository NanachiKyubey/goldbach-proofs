import Goldbach.SieveRange2MeanAuxSigns
import Goldbach.SieveRange2MeanAuxWindow

/-! The closed cutoff and the square-root endpoint of the physical prime band. -/

namespace Goldbach

open Finset Filter
open GoldbachBridge.RoughReflection
open scoped Classical Interval Topology

noncomputable section

namespace SieveRange2Mean

private lemma band_power_bounds {X q : ℕ} {t : ℝ} (hq : q ∈ sr2Band X t) :
    x X ^ t ≤ (q : ℝ) ∧ (q : ℝ) ≤ x X ^ (1 / 2 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
  refine ⟨Nat.ceil_le.mp hlo, ?_⟩
  have hsq : q ^ 2 ≤ X := (Nat.le_sqrt'.mp hhi).trans (Nat.div_le_self _ _)
  rw [← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  change (q : ℝ) ^ 2 ≤ (X : ℝ)
  exact_mod_cast hsq

lemma band_exponent_mem {X q : ℕ} {t : ℝ} (hX : 1 < x X) (hq : q ∈ sr2Band X t) :
    primeExponent X q ∈ Set.Icc t (1 / 2) := by
  have hp := (mem_filter.mp hq).2
  obtain ⟨hlo, hhi⟩ := band_power_bounds hq
  exact ⟨(le_primeExponent_iff hX hp.pos).mpr hlo, (primeExponent_le_iff hX hp.pos).mpr hhi⟩

private lemma eventually_window_subset_band {t u : ℝ} (hu : u < 1 / 2) :
    ∀ᶠ X : ℕ in atTop, primeReciprocalWindow X t u ⊆ sr2Band X t := by
  have hpow : Tendsto (fun X : ℕ => x X ^ (1 - 2 * u)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * u)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℕ), hpow.eventually_ge_atTop 2] with X hX hXp
  have hx₀ : 0 < x X := Nat.cast_pos.mpr hX
  have hsq : 2 * (x X ^ u) ^ (2 : ℕ) ≤ x X := calc
    _ ≤ x X ^ (1 - 2 * u) * (x X ^ u) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hXp (by positivity)
    _ = x X := by
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
      rw [show 1 - 2 * u + u * ((2 : ℕ) : ℝ) = 1 by push_cast; ring, Real.rpow_one]
  intro q hq
  obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo.le, ?_⟩, hp⟩
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mpr
  have h : (q : ℝ) ^ 2 * 2 ≤ x X := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2) (by norm_num)).trans hsq
  change (q : ℝ) ^ 2 * 2 ≤ (X : ℝ) at h
  exact_mod_cast h

private lemma lower_endpoint_mass_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun X : ℕ => ∑ q ∈ sr2Band X t \ primeReciprocalWindow X t (1 / 2), (q : ℝ)⁻¹)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun X : ℕ => x X ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun X => sum_nonneg fun q _ => by positivity) ?_
    hpow.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hsub : sr2Band X t \ primeReciprocalWindow X t (1 / 2) ⊆ {sr2Z X t} := by
    intro q hq
    obtain ⟨hb, hw⟩ := mem_sdiff.mp hq
    obtain ⟨hlo, hhi⟩ := band_power_bounds hb
    have hle : (q : ℝ) ≤ x X ^ t := by
      by_contra! hlt
      exact hw (mem_primeReciprocalWindow.mpr ⟨hlt, hhi, (mem_filter.mp hb).2⟩)
    exact mem_singleton.mpr (le_antisymm (Nat.cast_le.mp (hle.trans (Nat.le_ceil _)))
      (Nat.ceil_le.mpr hlo))
  calc
    _ ≤ ∑ q ∈ {sr2Z X t}, (q : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ = (sr2Z X t : ℝ)⁻¹ := sum_singleton _ _
    _ ≤ (x X ^ t)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hX) _) (Nat.le_ceil _)

private lemma upper_endpoint_mass_tendsto {t : ℝ} (ht : 0 < t) (htb : t < 1 / 2) :
    Tendsto (fun X : ℕ => ∑ q ∈ primeReciprocalWindow X t (1 / 2) \ sr2Band X t, (q : ℝ)⁻¹)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let b : ℝ := 1 / 2
  let δ := min ((b - t) / 2) (ε * t / 2)
  let u := b - δ
  have hbt : 0 < b - t := sub_pos.mpr htb
  have hδ : 0 < δ := lt_min (half_pos hbt) (by positivity)
  have htu : t < u := lt_sub_left_of_add_lt (add_lt_of_lt_sub_right
    ((min_le_left _ _).trans_lt (half_lt_self hbt)))
  have hub : u < b := sub_lt_self _ hδ
  have hu₀ := ht.trans htu
  have hb₀ := hu₀.trans hub
  have hgap : Real.log (b / t) - Real.log (u / t) < ε := by
    rw [Real.log_div hb₀.ne' ht.ne', Real.log_div hu₀.ne' ht.ne', sub_sub_sub_cancel_right,
      ← Real.log_div hb₀.ne' hu₀.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hb₀ hu₀)
    have hle : b / u - 1 ≤ ε / 2 := by
      rw [div_sub_one hu₀.ne']
      apply (div_le_iff₀ hu₀).mpr
      have hd : δ ≤ ε * t / 2 := min_le_right _ _
      have hδeq : b - u = δ := sub_sub_cancel _ _
      rw [hδeq]
      exact hd.trans (by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left htu.le (by positivity))
    linarith only [h, hle, hε]
  have hlim := (prime_reciprocal_window_tendsto ht htb).sub (prime_reciprocal_window_tendsto ht htu)
  filter_upwards [hlim.eventually_lt_const hgap, eventually_window_subset_band hub,
    eventually_ge_atTop (1 : ℕ)] with X hlimX hsubset hX
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr hX
  have hab : primeReciprocalWindow X t u ⊆ primeReciprocalWindow X t b := by
    intro q hq
    obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hq
    exact mem_primeReciprocalWindow.mpr ⟨hlo,
      hhi.trans (Real.rpow_le_rpow_of_exponent_le hx hub.le), hp⟩
  have hsub : primeReciprocalWindow X t b \ sr2Band X t ⊆
      primeReciprocalWindow X t b \ primeReciprocalWindow X t u :=
    fun _ hq => mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1, fun hq' => (mem_sdiff.mp hq).2 (hsubset hq')⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg fun q _ => by positivity)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)).trans_lt ?_
  have hsplit := sum_sdiff (f := fun q : ℕ => (q : ℝ)⁻¹) hab
  rw [eq_sub_iff_add_eq.mpr hsplit]
  change (∑ q ∈ primeReciprocalWindow X t (1 / 2), (q : ℝ)⁻¹) -
    (∑ q ∈ primeReciprocalWindow X t u, (q : ℝ)⁻¹) < ε
  simpa only [Pi.sub_apply, one_div] using hlimX

private lemma weighted_sum_difference_le {A B : Finset ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hf : ∀ q ∈ A ∪ B, |f q| ≤ M * (q : ℝ)⁻¹) :
    |(∑ q ∈ A, f q) - (∑ q ∈ B, f q)| ≤
      M * ((∑ q ∈ A \ B, (q : ℝ)⁻¹) + (∑ q ∈ B \ A, (q : ℝ)⁻¹)) := by
  have hA := sum_union (f := f) (disjoint_sdiff_inter A B)
  have hB := sum_union (f := f) (disjoint_sdiff_inter B A)
  rw [sdiff_union_inter] at hA hB
  rw [hA, hB, inter_comm B A, add_sub_add_right_eq_sub, mul_add, mul_sum, mul_sum]
  have h := abs_sub_le (∑ q ∈ A \ B, f q) 0 (∑ q ∈ B \ A, f q)
  refine (by simpa only [sub_zero, zero_sub, abs_neg] using h :
    |(∑ q ∈ A \ B, f q) - (∑ q ∈ B \ A, f q)| ≤
      |∑ q ∈ A \ B, f q| + |∑ q ∈ B \ A, f q|).trans ?_
  exact add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => hf q (mem_union_left _ (mem_sdiff.mp hq).1)))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => hf q (mem_union_right _ (mem_sdiff.mp hq).1)))

end SieveRange2Mean

open SieveRange2Mean

theorem sr2_prime_harmonic_of : sr2_prime_harmonic := by
  intro t ht g hg
  have ht₀ := t_pos ht
  have htb : t < 1 / 2 := by linarith only [ht.2]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hg.abs)
  refine (weighted_window_tendsto ht₀ htb hg).congr_dist ?_
  have hE := ((lower_endpoint_mass_tendsto ht₀).add (upper_endpoint_mass_tendsto ht₀ htb)).const_mul M
  rw [add_zero, mul_zero] at hE
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hE
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with X hX
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  rw [dist_comm, Real.dist_eq]
  apply weighted_sum_difference_le
  intro q hq
  have hv : primeExponent X q ∈ Set.Icc t (1 / 2) := by
    rcases mem_union.mp hq with hq | hq
    · exact band_exponent_mem hx hq
    · obtain ⟨hlo, hhi, hp⟩ := mem_primeReciprocalWindow.mp hq
      exact ⟨((primeExponent_lt_iff hx hp.pos).mpr hlo).le, (primeExponent_le_iff hx hp.pos).mpr hhi⟩
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (hM ⟨_, hv, rfl⟩) (by positivity)

end
end Goldbach
