import Goldbach.SieveRange2RoughAuxMeasure
import Goldbach.SieveRange2RoughAuxDensity

/-! Uniform prefix estimates by induction on the number of prime factors. -/

namespace Goldbach.SieveRange2Rough

open Finset MeasureTheory
open scoped Classical Interval

noncomputable section

/-- The allowance proportional to the cutoff covers the first layer at its
onset. On a cofactor integral it is accumulated over a range of length at
most `T / z`. -/
def PrefixEstimate (z A : ℝ) (j : ℕ) : Prop :=
  ∀ T ∈ Set.Icc z (z ^ 6),
    |Real.log z * count z T j - T * sr2Layer j (logRatio z T)| ≤ A * (T / Real.log z + z)

private lemma le_logWeight {z T : ℝ} (hz : 1 ≤ z) (hT : 0 ≤ T) {j : ℕ} (hj : 0 < j) :
    Real.log z * count z T j ≤ logWeight z T j := by
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  calc
    _ = ∑ _n ∈ layerSet z T j, Real.log z := by rw [count, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      have hpow : z ≤ z ^ j := by
        simpa only [pow_one] using pow_le_pow_right₀ hz (show 1 ≤ j from hj)
      exact Real.log_le_log hz₀ (hpow.trans (pow_le_of_mem hz₀.le hT hn))

private lemma weighted_to_prefix {z B K : ℝ} (hz : 1 < z) (hh : 1 ≤ Real.log z)
    (hB : 0 < B) (hK : 0 < K) {j : ℕ} (hj : 0 < j)
    (hbound : ∀ u ∈ Set.Icc (1 : ℝ) 6, |sr2Layer j u| ≤ K)
    (hW : ∀ T ∈ Set.Icc z (z ^ 6),
      |logWeight z T j - T * (logRatio z T * sr2Layer j (logRatio z T))| ≤
        B * (T / Real.log z + z)) :
    PrefixEstimate z (B + (6 * K + 2 * B)) j := by
  intro T hT
  let D := 6 * K + 2 * B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hh₀ : 0 < Real.log z := Real.log_pos hz
  have hT₁ : 1 ≤ T := hz.le.trans hT.1
  obtain ⟨hi, he⟩ := logWeight_partialSummation hT₁ j
  have hpoint (v : ℝ) (hv : v ∈ Set.Icc (1 : ℝ) T) :
      v⁻¹ * count z v j ≤ D / Real.log z := by
    by_cases hvz : z ≤ v
    · have hv₀ := zero_lt_one.trans_le hv.1
      have hv₆ := hv.2.trans hT.2
      have hu := logRatio_mem hz hvz hv₆
      have hg : sr2Layer j (logRatio z v) ≤ K :=
        (le_abs_self _).trans (hbound _ hu)
      have hm : logRatio z v * sr2Layer j (logRatio z v) ≤ 6 * K :=
        (mul_le_mul_of_nonneg_left hg (zero_le_one.trans hu.1)).trans
          (mul_le_mul_of_nonneg_right hu.2 hK.le)
      have hvh : v / Real.log z + z ≤ 2 * v := by
        rw [two_mul]
        exact add_le_add (div_le_self hv₀.le hh) hvz
      have hWv := (le_abs_self _).trans (hW v ⟨hvz, hv₆⟩)
      have hmain := mul_le_mul_of_nonneg_left hm hv₀.le
      have herr := mul_le_mul_of_nonneg_left hvh hB.le
      have hWupper : logWeight z v j ≤ D * v := calc
        _ = (logWeight z v j - v * (logRatio z v * sr2Layer j (logRatio z v))) +
            v * (logRatio z v * sr2Layer j (logRatio z v)) := by ring
        _ ≤ B * (v / Real.log z + z) + v * (6 * K) := add_le_add hWv hmain
        _ ≤ B * (2 * v) + v * (6 * K) := add_le_add herr le_rfl
        _ = _ := by dsimp [D]; ring
      have hc := (le_logWeight hz.le hv₀.le hj).trans hWupper
      apply (le_div_iff₀ hh₀).mpr
      calc
        _ = v⁻¹ * (Real.log z * count z v j) := by ring
        _ ≤ v⁻¹ * (D * v) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by field_simp
    · have hpow : z ≤ z ^ j := by
        simpa only [pow_one] using pow_le_pow_right₀ hz.le (show 1 ≤ j from hj)
      have hv₀ : 0 ≤ v := zero_le_one.trans hv.1
      rw [count, layerSet_eq_empty (zero_le_one.trans hz.le) hv₀ ((lt_of_not_ge hvz).trans_le hpow)]
      simp only [card_empty, Nat.cast_zero, mul_zero]
      exact div_nonneg hD hh₀.le
  have hI₀ : 0 ≤ ∫ v in (1 : ℝ)..T, v⁻¹ * count z v j := by
    apply intervalIntegral.integral_nonneg hT₁
    intro v hv
    exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hv.1)) (Nat.cast_nonneg _)
  have hI := intervalIntegral.integral_mono_on hT₁ hi intervalIntegrable_const hpoint
  have hunweight : |Real.log T * count z T j - logWeight z T j| ≤ D * (T / Real.log z) := by
    rw [he, abs_of_nonneg hI₀]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hI
    calc
      _ ≤ (T - 1) * (D / Real.log z) := hI
      _ ≤ T * (D / Real.log z) :=
        mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (div_nonneg hD hh₀.le)
      _ = _ := by ring
  have hu := logRatio_mem hz hT.1 hT.2
  have hidentity :
      logRatio z T * (Real.log z * count z T j - T * sr2Layer j (logRatio z T)) =
        (Real.log T * count z T j - logWeight z T j) +
        (logWeight z T j - T * (logRatio z T * sr2Layer j (logRatio z T))) := by
    have hlog : logRatio z T * Real.log z = Real.log T :=
      div_mul_cancel₀ (Real.log T) hh₀.ne'
    rw [mul_sub, ← mul_assoc, hlog]
    ring
  calc
    _ ≤ |logRatio z T * (Real.log z * count z T j - T * sr2Layer j (logRatio z T))| := by
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans hu.1)]
      exact le_mul_of_one_le_left (abs_nonneg _) hu.1
    _ ≤ |Real.log T * count z T j - logWeight z T j| +
        |logWeight z T j - T * (logRatio z T * sr2Layer j (logRatio z T))| := by
      rw [hidentity]
      exact abs_add_le ..
    _ ≤ D * (T / Real.log z) + B * (T / Real.log z + z) :=
      add_le_add hunweight (hW T hT)
    _ ≤ D * (T / Real.log z + z) + B * (T / Real.log z + z) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (zero_le_one.trans hz.le)) hD) le_rfl
    _ = (B + D) * (T / Real.log z + z) := by ring

private lemma distinctWeight_approx {z T : ℝ} (hz : CutoffBounds z) (hT : z ≤ T)
    (hT₆ : T ≤ z ^ 6) {j : ℕ} (hupper : ∀ m ∈ layerSet z (T / z) j, T / (m : ℝ) ≤ T / z ^ j)
    (ha : z ≤ T / z ^ j) :
    |distinctWeight z T (j + 1) - ∫ v in z..(T / z ^ j), count z (T / v) j| ≤
      21 * T / Real.log z := by
  have hz₁ : 1 < z := (by norm_num : (1 : ℝ) < 2).trans_le hz.two_le
  have hz₀ := zero_lt_one.trans hz₁
  have hT₀ : 0 ≤ T := hz₀.le.trans hT
  have hh := Real.log_pos hz₁
  have hTz : 0 ≤ T / z := div_nonneg hT₀ hz₀.le
  let S := layerSet z (T / z) j
  let N := ⌊T / z⌋₊
  have hN : 1 ≤ N := Nat.le_floor ((le_div_iff₀ hz₀).mpr (by simpa using hT))
  have hsub : S ⊆ Icc 1 N := filter_subset _ _
  have hcap : Real.log T ≤ 6 * Real.log z :=
    (div_le_iff₀ hh).mp (logRatio_mem hz₁ hT hT₆).2
  have hlogN : Real.log N ≤ Real.log T := Real.log_le_log (Nat.cast_pos.mpr hN)
    ((Nat.floor_le hTz).trans (div_le_self hT₀ hz₁.le))
  have hH : (∑ m ∈ S, (m : ℝ)⁻¹) ≤ 7 * Real.log z := by
    calc
      _ ≤ ∑ m ∈ Icc 1 N, (m : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log N := ModelCount.harm_le N
      _ ≤ _ := by linarith only [hlogN, hcap, hz.one_le_log]
  rw [distinctWeight_eq hz₀ hT₀, cofactor_integral hz₀ hT₀ ha j hupper, ← sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ S, |thetaWindow z (T / (m : ℝ)) - (T / (m : ℝ) - z)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ S, (3 * T / Real.log z ^ 2) * (m : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hmr, hmT, _⟩ := (mem_layerSet hTz).mp hm
      have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hmr.1
      have hmU : z ≤ T / (m : ℝ) := (le_div_iff₀ hm₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hz₀).mp hmT)
      exact (hz.theta_error _ hmU).trans_eq (by ring)
    _ ≤ (3 * T / Real.log z ^ 2) * (7 * Real.log z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hH (by positivity)
    _ = _ := by field_simp; ring

private lemma cofactor_approx {z T A : ℝ} (hz : 1 < z) (hT : 0 < T) (hT₆ : T ≤ z ^ 6)
    {j : ℕ} (hj : 0 < j) (ha : z ≤ T / z ^ j) (hA : 0 < A) (hpre : PrefixEstimate z A j) :
    |(∫ v in z..(T / z ^ j), count z (T / v) j) -
      (∫ v in z..(T / z ^ j), (T / v) / Real.log z * sr2Layer j (logRatio z (T / v)))| ≤
      7 * A * T / Real.log z := by
  let a := T / z ^ j
  let h := Real.log z
  let G (v : ℝ) := (T / v) / h * sr2Layer j (logRatio z (T / v))
  let E (v : ℝ) := (A * T / h ^ 2) * v⁻¹ + A * z / h
  have hz₀ := zero_lt_one.trans hz
  have ha₀ := hz₀.trans_le ha
  have hh : 0 < h := Real.log_pos hz
  have hmaps : Set.MapsTo (fun v => logRatio z (T / v)) (Set.Icc z a) (Set.Icc (1 : ℝ) 6) :=
    fun v hv => by
      have hc := cofactor_mem hz hT.le hT₆ hj hv
      exact logRatio_mem hz hc.1 hc.2
  have hlog : ContinuousOn (fun v => logRatio z (T / v)) (Set.Icc z a) := by
    intro v hv
    have hv₀ := (hz₀.trans_le hv.1).ne'
    have hTv₀ := (div_pos hT (hz₀.trans_le hv.1)).ne'
    unfold logRatio
    fun_prop
  have hdiv : ContinuousOn (fun v : ℝ => (T / v) / h) (Set.Icc z a) := by
    intro v hv
    have hv₀ := (hz₀.trans_le hv.1).ne'
    fun_prop
  have hG : IntervalIntegrable G volume z a :=
    (hdiv.mul ((continuousOn_layer j).comp hlog hmaps)).intervalIntegrable_of_Icc ha
  have hInv : IntervalIntegrable (fun v : ℝ => v⁻¹) volume z a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    intro v hv
    have hv₀ := (hz₀.trans_le hv.1).ne'
    fun_prop
  have hE : IntervalIntegrable E volume z a :=
    (hInv.const_mul _).add intervalIntegrable_const
  have hC := cofactor_integrable hz₀ hT.le ha j
  rw [← intervalIntegral.integral_sub hC hG]
  apply (intervalIntegral.abs_integral_le_integral_abs ha).trans
  calc
    _ ≤ ∫ v in z..a, E v := by
      apply intervalIntegral.integral_mono_on ha (hC.sub hG).abs hE
      intro v hv
      have hc := cofactor_mem hz hT.le hT₆ hj hv
      have hs := hpre _ hc
      change |count z (T / v) j - G v| ≤ E v
      rw [show count z (T / v) j - G v =
        (h * count z (T / v) j - (T / v) * sr2Layer j (logRatio z (T / v))) / h by
          dsimp only [G]
          field_simp, abs_div, abs_of_pos hh]
      exact (div_le_div_of_nonneg_right hs hh.le).trans_eq (by dsimp only [E]; ring)
    _ = (A * T / h ^ 2) * Real.log (a / z) + (a - z) * (A * z / h) := by
      dsimp only [E]
      rw [intervalIntegral.integral_add (hInv.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, integral_inv_of_pos hz₀ ha₀,
        intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (A * T / h ^ 2) * (6 * h) + (T / z) * (A * z / h) := by
      have hau : a ≤ T / z := upper_le_div hz hT.le hj
      have haT : a / z ≤ T := (div_le_self ha₀.le hz.le).trans
        (hau.trans (div_le_self hT.le hz.le))
      have hlogT : Real.log T ≤ 6 * h :=
        (div_le_iff₀ hh).mp (logRatio_mem hz (ha.trans (hau.trans (div_le_self hT.le hz.le))) hT₆).2
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((Real.log_le_log (div_pos ha₀ hz₀) haT).trans hlogT) (by positivity))
        (mul_le_mul_of_nonneg_right ((sub_le_self _ hz₀.le).trans hau) (by positivity))
    _ = _ := by
      change _ = 7 * A * T / h
      field_simp
      ring

private lemma successor_weight {z A : ℝ} (hz : CutoffBounds z) (hA : 0 < A) {j : ℕ}
    (hj : 0 < j) (hpre : PrefixEstimate z A j) :
    ∀ T ∈ Set.Icc z (z ^ 6),
      |logWeight z T (j + 1) - T * (logRatio z T * sr2Layer (j + 1) (logRatio z T))| ≤
        (33 + 7 * A) * (T / Real.log z + z) := by
  intro T hT
  have hz₁ : 1 < z := (by norm_num : (1 : ℝ) < 2).trans_le hz.two_le
  have hz₀ := zero_lt_one.trans hz₁
  have hT₀ := hz₀.trans_le hT.1
  have hh := Real.log_pos hz₁
  by_cases hs : z ^ (j + 1) ≤ T
  · let a := T / z ^ j
    have ha : z ≤ a := (le_div_iff₀ (pow_pos hz₀ j)).mpr (by rwa [mul_comm, ← pow_succ])
    have hupper (m : ℕ) (hm : m ∈ layerSet z (T / z) j) : T / (m : ℝ) ≤ a :=
      div_le_div_of_nonneg_left hT₀.le (pow_pos hz₀ _) (pow_le_of_mem hz₀.le (by positivity) hm)
    have hrepeated : |logWeight z T (j + 1) - distinctWeight z T (j + 1)| ≤
        12 * T / Real.log z := by
      have hlogT := (div_le_iff₀ hh).mp (logRatio_mem hz₁ hT.1 hT.2).2
      calc
        _ ≤ Real.log T * (2 * T / z) := logWeight_sub_distinctWeight hz.two_le hT.1 _
        _ ≤ (6 * Real.log z) * (2 * T / Real.log z ^ 2) :=
          mul_le_mul hlogT (div_le_div_of_nonneg_left (by positivity) (by positivity) hz.log_sq_le)
            (by positivity) (by positivity)
        _ = _ := by field_simp; ring
    have hfirst := distinctWeight_approx hz hT.1 hT.2 hupper ha
    have hsecond := cofactor_approx hz₁ hT₀ hT.2 hj ha hA hpre
    rw [integral_layerKernel hz₁ hj hs hT.2] at hsecond
    have hsum := (abs_sub_le (logWeight z T (j + 1)) (distinctWeight z T (j + 1))
      (T * (logRatio z T * sr2Layer (j + 1) (logRatio z T)))).trans
      (add_le_add hrepeated ((abs_sub_le _ (∫ v in z..a, count z (T / v) j) _).trans
        (add_le_add hfirst hsecond)))
    calc
      _ ≤ 12 * T / Real.log z + (21 * T / Real.log z + 7 * A * T / Real.log z) := hsum
      _ = (33 + 7 * A) * (T / Real.log z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hz₀.le) (by positivity)
  · have he := Real.log_lt_log hT₀ (lt_of_not_ge hs)
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at he
    have hu : logRatio z T < (j : ℝ) + 1 := (div_lt_iff₀ hh).mpr he
    rw [logWeight, layerSet_eq_empty hz₀.le hT₀.le (lt_of_not_ge hs), sum_empty, layer_succ hj,
      if_neg (not_le_of_gt hu), mul_zero, mul_zero, sub_zero, abs_zero]
    positivity

/-- For positive multiplicities the constant depends only on the layer,
uniformly over all sufficiently large cutoffs and all endpoints up to `z^6`. -/
lemma prefix_estimate (j : ℕ) (hj : 0 < j) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℝ, CutoffBounds z → PrefixEstimate z A j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨K, hK, hbound, _⟩ := layer_regular (j + 1)
    by_cases hzero : j = 0
    · subst j
      let B : ℝ := 3
      have hB : 0 < B := by norm_num [B]
      refine ⟨B + (6 * K + 2 * B), by positivity, fun z hz => ?_⟩
      have hz₁ : 1 < z := (by norm_num : (1 : ℝ) < 2).trans_le hz.two_le
      have hh := Real.log_pos hz₁
      apply weighted_to_prefix hz₁ hz.one_le_log hB hK (by norm_num) hbound
      intro T hT
      have hz₀ := zero_le_one.trans hz₁.le
      have hT₀ := hz₀.trans hT.1
      have hu := (logRatio_mem hz₁ hT.1 hT.2).1
      have hu₀ : logRatio z T ≠ 0 := (zero_lt_one.trans_le hu).ne'
      rw [sr2Layer, if_pos hu, mul_div_cancel₀ _ hu₀, mul_one, logWeight_one hT₀]
      calc
        _ ≤ |thetaWindow z T - (T - z)| + |(T - z) - T| := abs_sub_le ..
        _ ≤ 3 * T / Real.log z ^ 2 + z := by
          rw [show T - z - T = -z by ring, abs_neg, abs_of_nonneg hz₀]
          exact add_le_add (hz.theta_error _ hT.1) le_rfl
        _ ≤ B * (T / Real.log z + z) := by
          have hsq : Real.log z ≤ Real.log z ^ 2 := by
            rw [pow_two]
            exact le_mul_of_one_le_right hh.le hz.one_le_log
          have he := div_le_div_of_nonneg_left (a := 3 * T) (by positivity) hh hsq
          calc
            _ ≤ 3 * T / Real.log z + 3 * z :=
              add_le_add he (le_mul_of_one_le_left hz₀ (by norm_num))
            _ = _ := by dsimp [B]; ring
    · have hj₀ := Nat.pos_of_ne_zero hzero
      obtain ⟨A, hA, hpre⟩ := ih hj₀
      let B := 33 + 7 * A
      have hB : 0 < B := by dsimp [B]; positivity
      refine ⟨B + (6 * K + 2 * B), by positivity, fun z hz => ?_⟩
      have hz₁ : 1 < z := (by norm_num : (1 : ℝ) < 2).trans_le hz.two_le
      exact weighted_to_prefix hz₁ hz.one_le_log hB hK hj hbound (successor_weight hz hA hj₀ (hpre z hz))

end
end Goldbach.SieveRange2Rough
