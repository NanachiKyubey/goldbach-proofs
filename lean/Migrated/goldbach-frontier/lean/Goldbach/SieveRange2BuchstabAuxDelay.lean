import Goldbach.SieveRange2Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Interval Topology

noncomputable section

namespace SieveRange2Buchstab

private lemma layer_zero_below (j : ℕ) {u : ℝ} (hu : u < j) : sr2Layer j u = 0 := by
  rcases j with _ | _ | j
  · rfl
  · rw [sr2Layer, if_neg (not_le.mpr (by simpa using hu))]
  · rw [sr2Layer, if_neg (not_le.mpr (by push_cast at hu; linarith))]

private lemma layer_succ_eq (j : ℕ) (hj : 1 ≤ j) (u : ℝ) :
    sr2Layer (j + 1) u =
      (∫ w in (j : ℝ)..max (j : ℝ) (u - 1), sr2Layer j w) / u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [sr2Layer]
  push_cast
  by_cases h : (k : ℝ) + 2 ≤ u
  · rw [if_pos h, max_eq_right (by linarith)]
  · rw [if_neg h, max_eq_left (by linarith), intervalIntegral.integral_same, zero_div]

private lemma layer_zero_at_start (j : ℕ) (hj : 2 ≤ j) {u : ℝ} (hu : u ≤ j) :
    sr2Layer j u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [layer_succ_eq k (by omega), max_eq_left, intervalIntegral.integral_same, zero_div]
  push_cast at hu
  linarith

private lemma layer_continuousOn (j : ℕ) : ContinuousOn (sr2Layer j) (Set.Icc 1 6) := by
  induction j with
  | zero => exact continuousOn_const
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      refine ((continuousOn_const (c := (1 : ℝ))).div continuousOn_id (fun u hu => ?_)).congr ?_
      · exact (zero_lt_one.trans_le hu.1).ne'
      · intro u hu
        rw [sr2Layer, if_pos hu.1]
        rfl
    have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    by_cases hj₆ : (j : ℝ) ≤ 6
    · have hI : IntervalIntegrable (sr2Layer j) volume 1 6 :=
        ih.intervalIntegrable_of_Icc (by norm_num)
      have hC := intervalIntegral.continuousOn_primitive_interval' hI
        (show (j : ℝ) ∈ Set.uIcc 1 6 by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hj₁, hj₆⟩)
      rw [Set.uIcc_of_le (by norm_num)] at hC
      have hArg : Continuous (fun u : ℝ => max (j : ℝ) (u - 1)) :=
        continuous_const.max (continuous_id.sub continuous_const)
      have hMaps : Set.MapsTo (fun u : ℝ => max (j : ℝ) (u - 1)) (Set.Icc 1 6) (Set.Icc 1 6) :=
        fun u hu => ⟨hj₁.trans (le_max_left _ _), max_le hj₆ (by linarith [hu.2])⟩
      exact ((hC.comp hArg.continuousOn hMaps).div continuousOn_id
        (fun u hu => (zero_lt_one.trans_le hu.1).ne')).congr
        (fun u _ => layer_succ_eq j (by omega) u)
    · refine continuousOn_const.congr fun u hu => layer_zero_below (j + 1) ?_
      push_cast
      linarith [hu.2]

private lemma layer_intervalIntegrable (j : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 6) (hb : b ∈ Set.Icc (1 : ℝ) 6) :
    IntervalIntegrable (sr2Layer j) volume a b :=
  ((layer_continuousOn j).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma integral_layer_zero (j : ℕ) {b : ℝ} (hb : 1 ≤ b) (hj : b ≤ j) :
    (∫ w in (1 : ℝ)..b, sr2Layer j w) = 0 := by
  calc
    _ = ∫ _ in (1 : ℝ)..b, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le hb fun w hw => layer_zero_below j (hw.2.trans_le hj)
    _ = 0 := by simp

private lemma layer_succ_mul (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 6) :
    u * sr2Layer (j + 1) u = ∫ w in (1 : ℝ)..(u - 1), sr2Layer j w := by
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 6 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [layer_succ_eq j hj, mul_comm u, div_mul_cancel₀ _ hu₀]
  by_cases h : (j : ℝ) ≤ u - 1
  · rw [max_eq_right h]
    have hj' : (j : ℝ) ∈ Set.Icc (1 : ℝ) 6 := ⟨by exact_mod_cast hj, h.trans hu'.2⟩
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (layer_intervalIntegrable j (a := 1) (by norm_num) hj') (layer_intervalIntegrable j hj' hu')
    rwa [integral_layer_zero j hj'.1 le_rfl, zero_add] at hSplit
  · rw [max_eq_left (le_of_not_ge h), intervalIntegral.integral_same,
      integral_layer_zero j hu'.1 (le_of_not_ge h)]

private lemma omega_eq_add (u : ℝ) : sr2Omega u =
    sr2Layer 1 u + (sr2Layer 2 u + (sr2Layer 3 u + (sr2Layer 4 u + sr2Layer 5 u))) := by
  unfold sr2Omega
  rw [show Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide +kernel]
  simp

lemma omega_continuousOn : ContinuousOn sr2Omega (Set.Icc 1 6) := by
  unfold sr2Omega
  exact continuousOn_finsetSum _ fun j _ => layer_continuousOn j

lemma omega_intervalIntegrable {a b : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 6)
    (hb : b ∈ Set.Icc (1 : ℝ) 6) : IntervalIntegrable sr2Omega volume a b :=
  (omega_continuousOn.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma omega_initial {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : sr2Omega u = 1 / u := by
  rw [omega_eq_add, sr2Layer, if_pos hu.1]
  have hz (j : ℕ) (hj : 2 ≤ j) : sr2Layer j u = 0 :=
    layer_zero_at_start j hj (hu.2.trans (by exact_mod_cast hj))
  simp [hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide)]

lemma omega_delay {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 6) :
    u * sr2Omega u = 1 + ∫ w in (1 : ℝ)..(u - 1), sr2Omega w := by
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 6 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI (j : ℕ) := layer_intervalIntegrable j (by norm_num : (1 : ℝ) ∈ Set.Icc 1 6) hu'
  simp only [omega_eq_add, mul_add]
  simp only [layer_succ_mul 1 (by decide) hu, layer_succ_mul 2 (by decide) hu,
    layer_succ_mul 3 (by decide) hu, layer_succ_mul 4 (by decide) hu]
  rw [sr2Layer, if_pos (by linarith [hu.1] : 1 ≤ u)]
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have h₁ : u * (1 / u) = 1 := by field_simp
  rw [h₁, intervalIntegral.integral_add (hI 1) ((hI 2).add ((hI 3).add ((hI 4).add (hI 5)))),
    intervalIntegral.integral_add (hI 2) ((hI 3).add ((hI 4).add (hI 5))),
    intervalIntegral.integral_add (hI 3) ((hI 4).add (hI 5)),
    intervalIntegral.integral_add (hI 4) (hI 5),
    integral_layer_zero 5 hu'.1 (by push_cast; linarith [hu.2]), add_zero]

lemma omega_mul_hasDerivAt {u : ℝ} (hu : u ∈ Set.Ioo (2 : ℝ) 6) :
    HasDerivAt (fun w => w * sr2Omega w) (sr2Omega (u - 1)) u := by
  have h₁ : 1 < u - 1 := by linarith [hu.1]
  have h₆ : u - 1 < 6 := by linarith [hu.2]
  have hN := Icc_mem_nhds h₁ h₆
  have hDeriv := intervalIntegral.integral_hasDerivAt_right
    (omega_intervalIntegrable (a := 1) (b := u - 1) (by norm_num) ⟨h₁.le, h₆.le⟩)
    ⟨Set.Icc 1 6, hN, omega_continuousOn.aestronglyMeasurable measurableSet_Icc⟩
    ((omega_continuousOn _ ⟨h₁.le, h₆.le⟩).continuousAt hN)
  have hComp := ((hDeriv.comp u ((hasDerivAt_id u).sub_const 1)).const_add 1)
  refine (by simpa only [id_eq, mul_one, Function.comp_apply] using hComp :
    HasDerivAt (fun w => 1 + ∫ v in (1 : ℝ)..(w - 1), sr2Omega v) (sr2Omega (u - 1)) u).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hu.1 hu.2] with w hw using omega_delay hw

/-- The delay equation based at any point of the delay range. -/
lemma omega_step {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    b * sr2Omega b = a * sr2Omega a + ∫ w in (a - 1)..(b - 1), sr2Omega w := by
  have ha' : a - 1 ∈ Set.Icc (1 : ℝ) 6 := ⟨by linarith, by linarith⟩
  have hb' : b - 1 ∈ Set.Icc (1 : ℝ) 6 := ⟨by linarith, by linarith⟩
  rw [omega_delay ⟨ha.trans hab, hb⟩, omega_delay ⟨ha, hab.trans hb⟩, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals
      (omega_intervalIntegrable (by norm_num) ha') (omega_intervalIntegrable ha' hb')]

end SieveRange2Buchstab
end
end Goldbach
