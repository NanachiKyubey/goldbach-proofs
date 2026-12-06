import Goldbach.SieveRange2Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Regularity of the frozen layer densities and the one-variable substitution
used by the logarithmically weighted prime-peeling recurrence. -/

namespace Goldbach.SieveRange2Rough

open Set MeasureTheory
open scoped Interval

noncomputable section

lemma layer_succ {j : ℕ} (hj : 0 < j) (u : ℝ) :
    sr2Layer (j + 1) u = if (j : ℝ) + 1 ≤ u then
      (∫ v in (j : ℝ)..(u - 1), sr2Layer j v) / u else 0 := by
  cases j with
  | zero => omega
  | succ k =>
    simp only [sr2Layer, Nat.cast_succ]
    ring_nf

private lemma inverse_lipschitz {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |u⁻¹ - v⁻¹| ≤ |u - v| := by
  have hu₀ : 0 < u := by linarith
  have hv₀ : 0 < v := by linarith
  have h : 1 ≤ u * v := hu.trans (le_mul_of_one_le_right hu₀.le hv)
  rw [inv_sub_inv hu₀.ne' hv₀.ne', abs_div, abs_sub_comm v u, abs_of_pos (mul_pos hu₀ hv₀)]
  exact div_le_self (abs_nonneg _) h

/-- Even at its onset, every layer has a uniform Lipschitz bound on `[1,6]`. -/
lemma layer_regular (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      (∀ u ∈ Icc (1 : ℝ) 6, |sr2Layer j u| ≤ K) ∧
      ∀ u ∈ Icc (1 : ℝ) 6, ∀ v ∈ Icc (1 : ℝ) 6,
        |sr2Layer j u - sr2Layer j v| ≤ K * |u - v| := by
  induction j with
  | zero =>
    exact ⟨1, by norm_num, by simp [sr2Layer], by simp [sr2Layer, abs_nonneg]⟩
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      refine ⟨1, by norm_num, ?_, ?_⟩
      · intro u hu
        have hu₀ : 0 < u := by linarith [hu.1]
        rw [sr2Layer, if_pos hu.1, abs_of_nonneg (div_nonneg zero_le_one hu₀.le)]
        exact div_le_one (by linarith [hu.1]) |>.mpr hu.1
      · intro u hu v hv
        simpa only [sr2Layer, if_pos hu.1, if_pos hv.1, one_div, one_mul] using
          inverse_lipschitz hu.1 hv.1
    have hj₀ : 0 < j := Nat.pos_of_ne_zero hj
    by_cases hj₆ : j ≤ 6
    swap
    · have hzero {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 6) : sr2Layer (j + 1) u = 0 := by
        have hjR : (6 : ℝ) < j := by exact_mod_cast lt_of_not_ge hj₆
        rw [layer_succ hj₀, if_neg (by linarith [hu.2])]
      refine ⟨1, by norm_num, ?_, ?_⟩
      · intro u hu
        simp [hzero hu]
      · intro u hu v hv
        simp [hzero hu, hzero hv, abs_nonneg]
    obtain ⟨K, hK, hbound, hlip⟩ := ih
    have hcontinuous : ContinuousOn (sr2Layer j) (Icc (1 : ℝ) 6) := by
      have h : LipschitzOnWith ⟨K, hK.le⟩ (sr2Layer j) (Icc (1 : ℝ) 6) := by
        apply LipschitzOnWith.of_dist_le_mul
        intro u hu v hv
        change dist (sr2Layer j u) (sr2Layer j v) ≤ K * dist u v
        simpa only [Real.dist_eq] using hlip u hu v hv
      exact h.continuousOn
    have hjMem : (j : ℝ) ∈ Icc (1 : ℝ) 6 := ⟨by exact_mod_cast hj₀, by exact_mod_cast hj₆⟩
    let r (u : ℝ) := max (u - 1) (j : ℝ)
    let F (u : ℝ) := ∫ v in (j : ℝ)..(r u), sr2Layer j v
    have hr {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 6) : r u ∈ Icc (1 : ℝ) 6 :=
      ⟨hjMem.1.trans (le_max_right _ _), max_le (by linarith [hu.2]) hjMem.2⟩
    have hφ {u : ℝ} : sr2Layer (j + 1) u = F u / u := by
      rw [layer_succ hj₀]
      by_cases h : (j : ℝ) + 1 ≤ u
      · rw [if_pos h]
        change _ = (∫ v in (j : ℝ)..(max (u - 1) (j : ℝ)), sr2Layer j v) / u
        rw [max_eq_left (by linarith)]
      · rw [if_neg h]
        change 0 = (∫ v in (j : ℝ)..(max (u - 1) (j : ℝ)), sr2Layer j v) / u
        rw [max_eq_right (by linarith), intervalIntegral.integral_same, zero_div]
    have hInt {a b : ℝ} (ha : a ∈ Icc (1 : ℝ) 6) (hb : b ∈ Icc (1 : ℝ) 6) :
        IntervalIntegrable (sr2Layer j) volume a b :=
      (hcontinuous.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    have hIntBound {a b : ℝ} (ha : a ∈ Icc (1 : ℝ) 6) (hb : b ∈ Icc (1 : ℝ) 6) :
        |∫ v in a..b, sr2Layer j v| ≤ K * |b - a| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
        rw [Real.norm_eq_abs]
        exact hbound v (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hv))
    have hF {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 6) : |F u| ≤ 5 * K := by
      have hwidth : |r u - (j : ℝ)| ≤ 5 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (le_max_right _ _))]
        linarith [(hr hu).2, hjMem.1]
      exact (hIntBound hjMem (hr hu)).trans (by
        simpa only [mul_comm K] using mul_le_mul_of_nonneg_left hwidth hK.le)
    have hFdiff {u v : ℝ} (hu : u ∈ Icc (1 : ℝ) 6) (hv : v ∈ Icc (1 : ℝ) 6) :
        |F u - F v| ≤ K * |u - v| := by
      have he : F u - F v = ∫ w in (r v)..(r u), sr2Layer j w := by
        have he := intervalIntegral.integral_add_adjacent_intervals
          (hInt hjMem (hr hv)) (hInt (hr hv) (hr hu))
        dsimp [F]
        linarith only [he]
      rw [he]
      refine (hIntBound (hr hv) (hr hu)).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      simpa only [r, sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (u - 1) (v - 1) (j : ℝ)
    refine ⟨6 * K, by positivity, ?_, ?_⟩
    · intro u hu
      rw [hφ, abs_div, abs_of_pos (by linarith [hu.1] : 0 < u)]
      exact (div_le_self (abs_nonneg _) hu.1).trans ((hF hu).trans (by linarith))
    · intro u hu v hv
      have hu₀ : 0 < u := by linarith [hu.1]
      rw [hφ, hφ, show F u / u - F v / v =
        (F u - F v) / u + F v * (u⁻¹ - v⁻¹) by ring]
      calc
        _ ≤ |(F u - F v) / u| + |F v * (u⁻¹ - v⁻¹)| := abs_add_le ..
        _ ≤ K * |u - v| + (5 * K) * |u - v| := by
          rw [abs_div, abs_of_pos hu₀, abs_mul]
          exact add_le_add ((div_le_self (abs_nonneg _) hu.1).trans (hFdiff hu hv))
            (mul_le_mul (hF hv) (inverse_lipschitz hu.1 hv.1) (abs_nonneg _) (by positivity))
        _ = _ := by ring

lemma continuousOn_layer (j : ℕ) : ContinuousOn (sr2Layer j) (Icc (1 : ℝ) 6) := by
  obtain ⟨K, hK, _, hlip⟩ := layer_regular j
  have h : LipschitzOnWith ⟨K, hK.le⟩ (sr2Layer j) (Icc (1 : ℝ) 6) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    change dist (sr2Layer j u) (sr2Layer j v) ≤ K * dist u v
    simpa only [Real.dist_eq] using hlip u hu v hv
  exact h.continuousOn

def logRatio (z T : ℝ) : ℝ := Real.log T / Real.log z

lemma logRatio_mem {z T : ℝ} (hz : 1 < z) (hT : z ≤ T) (hT₆ : T ≤ z ^ 6) :
    logRatio z T ∈ Icc (1 : ℝ) 6 := by
  have hh := Real.log_pos hz
  have hz₀ : 0 < z := by linarith
  change 1 ≤ Real.log T / Real.log z ∧ Real.log T / Real.log z ≤ 6
  constructor
  · exact (le_div_iff₀ hh).mpr (by simpa only [one_mul] using Real.log_le_log hz₀ hT)
  · apply (div_le_iff₀ hh).mpr
    have h := Real.log_le_log (hz₀.trans_le hT) hT₆
    rwa [Real.log_pow, Nat.cast_ofNat] at h

lemma upper_le_div {z T : ℝ} {j : ℕ} (hz : 1 < z) (hT : 0 ≤ T) (hj : 0 < j) :
    T / z ^ j ≤ T / z := by
  have hpow : z ≤ z ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ hz.le (show 1 ≤ j from hj)
  exact div_le_div_of_nonneg_left hT (by linarith) hpow

lemma cofactor_mem {z T : ℝ} {j : ℕ} (hz : 1 < z) (hT₀ : 0 ≤ T) (hT : T ≤ z ^ 6)
    (hj : 0 < j) {v : ℝ} (hv : v ∈ Icc z (T / z ^ j)) :
    T / v ∈ Icc z (z ^ 6) := by
  have hz₀ : 0 < z := by linarith
  have hv₀ := hz₀.trans_le hv.1
  constructor
  · apply (le_div_iff₀ hv₀).mpr
    have hpow : z ≤ z ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ hz.le (show 1 ≤ j from hj)
    exact (mul_le_mul_of_nonneg_right hpow hv₀.le).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ (pow_pos hz₀ j)).mp hv.2)
  · exact (div_le_self hT₀ ((le_of_lt hz).trans hv.1)).trans hT

/-- The weighted prime peeling uses the same integral as the frozen recurrence. -/
lemma integral_layerKernel {z T : ℝ} {j : ℕ} (hz : 1 < z) (hj : 0 < j)
    (hT : z ^ (j + 1) ≤ T) (hT₆ : T ≤ z ^ 6) :
    (∫ v in z..(T / z ^ j), (T / v) / Real.log z * sr2Layer j (logRatio z (T / v))) =
      T * (logRatio z T * sr2Layer (j + 1) (logRatio z T)) := by
  have hz₀ : 0 < z := by linarith
  have hh := Real.log_pos hz
  have hT₀ := (pow_pos hz₀ (j + 1)).trans_le hT
  let a := T / z ^ j
  let f (v : ℝ) := (Real.log T - Real.log v) / Real.log z
  have ha : z ≤ a := (le_div_iff₀ (pow_pos hz₀ _)).mpr (by rwa [mul_comm, ← pow_succ])
  have hf {v : ℝ} (hv : 0 < v) : f v = logRatio z (T / v) := by
    rw [logRatio, Real.log_div hT₀.ne' hv.ne']
  have hf₁ : f z = logRatio z T - 1 := by
    dsimp [f, logRatio]
    field_simp
  have hfa : f a = (j : ℝ) := by
    have ha₀ := hz₀.trans_le ha
    have he : T / a = z ^ j := by dsimp [a]; field_simp
    rw [hf ha₀, he, logRatio, Real.log_pow]
    exact mul_div_cancel_right₀ _ hh.ne'
  have hderiv : ∀ v ∈ uIcc z a, HasDerivAt f (-v⁻¹ / Real.log z) v := by
    intro v hv
    rw [uIcc_of_le ha] at hv
    simpa only [f, zero_sub, Pi.sub_apply] using
      ((hasDerivAt_const v (Real.log T)).sub (Real.hasDerivAt_log (hz₀.trans_le hv.1).ne')).div_const _
  have hdc : ContinuousOn (fun v : ℝ => -v⁻¹ / Real.log z) (uIcc z a) := by
    intro v hv
    rw [uIcc_of_le ha] at hv
    have hv₀ := (hz₀.trans_le hv.1).ne'
    fun_prop
  have hmaps : MapsTo f (uIcc z a) (Icc (1 : ℝ) 6) := by
    intro v hv
    rw [uIcc_of_le ha] at hv
    rw [hf (hz₀.trans_le hv.1)]
    have h := cofactor_mem hz hT₀.le hT₆ hj hv
    exact logRatio_mem hz h.1 h.2
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hdc
    ((continuousOn_layer j).mono (mapsTo_iff_image_subset.mp hmaps))
  have hidentity :
      (∫ v in z..a, (T / v) / Real.log z * sr2Layer j (logRatio z (T / v))) =
        (-T) * (∫ v in z..a, (sr2Layer j ∘ f) v * (-v⁻¹ / Real.log z)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le ha] at hv
    dsimp only [Function.comp_apply]
    rw [hf (hz₀.trans_le hv.1)]
    ring
  have hu : (j : ℝ) + 1 ≤ logRatio z T := by
    apply (le_div_iff₀ hh).mpr
    have h := Real.log_le_log (pow_pos hz₀ (j + 1)) hT
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
  have hlogT : logRatio z T ≠ 0 := by
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  rw [hidentity, hsub, hf₁, hfa, intervalIntegral.integral_symm (j : ℝ) (logRatio z T - 1),
    layer_succ hj, if_pos hu, mul_div_cancel₀ _ hlogT]
  ring

end
end Goldbach.SieveRange2Rough
