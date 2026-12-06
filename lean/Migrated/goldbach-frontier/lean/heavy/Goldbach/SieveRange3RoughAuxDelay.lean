import Goldbach.SieveRange3Defs
import Goldbach.SieveRange3RoughAuxDensity
import Batteries.Tactic.OpenPrivate

/-! The six-layer density `sr3Omega` on `[1,7]`: continuity, the initial value and
both forms of the delay equation. The layer bookkeeping is the stage-2 one; the
continuity of every layer on `[1,7]` comes from `layer_regular7`. -/

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Interval Topology

noncomputable section

namespace SieveRange3Rough

open private layer_succ_eq layer_zero_at_start integral_layer_zero
  from Goldbach.SieveRange2BuchstabAuxDelay

lemma layer_intervalIntegrable7 (j : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 7) (hb : b ∈ Set.Icc (1 : ℝ) 7) :
    IntervalIntegrable (sr2Layer j) volume a b :=
  ((continuousOn_layer7 j).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma layer_succ_mul7 (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 7) :
    u * sr2Layer (j + 1) u = ∫ w in (1 : ℝ)..(u - 1), sr2Layer j w := by
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 7 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [layer_succ_eq j hj, mul_comm u, div_mul_cancel₀ _ hu₀]
  by_cases h : (j : ℝ) ≤ u - 1
  · rw [max_eq_right h]
    have hj' : (j : ℝ) ∈ Set.Icc (1 : ℝ) 7 := ⟨by exact_mod_cast hj, h.trans hu'.2⟩
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (layer_intervalIntegrable7 j (a := 1) (by norm_num) hj')
      (layer_intervalIntegrable7 j hj' hu')
    rwa [integral_layer_zero j hj'.1 le_rfl, zero_add] at hSplit
  · rw [max_eq_left (le_of_not_ge h), intervalIntegral.integral_same,
      integral_layer_zero j hu'.1 (le_of_not_ge h)]

private lemma omega_eq_add7 (u : ℝ) : sr3Omega u =
    sr2Layer 1 u + (sr2Layer 2 u + (sr2Layer 3 u + (sr2Layer 4 u +
      (sr2Layer 5 u + sr2Layer 6 u)))) := by
  unfold sr3Omega
  rw [show Finset.Icc (1 : ℕ) 6 = {1, 2, 3, 4, 5, 6} by decide +kernel]
  simp

lemma omega_continuousOn7 : ContinuousOn sr3Omega (Set.Icc 1 7) := by
  unfold sr3Omega
  exact continuousOn_finsetSum _ fun j _ => continuousOn_layer7 j

lemma omega_intervalIntegrable7 {a b : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 7)
    (hb : b ∈ Set.Icc (1 : ℝ) 7) : IntervalIntegrable sr3Omega volume a b :=
  (omega_continuousOn7.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma omega_initial7 {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : sr3Omega u = 1 / u := by
  rw [omega_eq_add7, sr2Layer, if_pos hu.1]
  have hz (j : ℕ) (hj : 2 ≤ j) : sr2Layer j u = 0 :=
    layer_zero_at_start j hj (hu.2.trans (by exact_mod_cast hj))
  simp [hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide)]

lemma omega_delay7 {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 7) :
    u * sr3Omega u = 1 + ∫ w in (1 : ℝ)..(u - 1), sr3Omega w := by
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 7 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI (j : ℕ) := layer_intervalIntegrable7 j (by norm_num : (1 : ℝ) ∈ Set.Icc 1 7) hu'
  simp only [omega_eq_add7, mul_add]
  simp only [layer_succ_mul7 1 (by decide) hu, layer_succ_mul7 2 (by decide) hu,
    layer_succ_mul7 3 (by decide) hu, layer_succ_mul7 4 (by decide) hu,
    layer_succ_mul7 5 (by decide) hu]
  rw [sr2Layer, if_pos (by linarith [hu.1] : 1 ≤ u)]
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have h₁ : u * (1 / u) = 1 := by field_simp
  rw [h₁, intervalIntegral.integral_add (hI 1)
      ((hI 2).add ((hI 3).add ((hI 4).add ((hI 5).add (hI 6))))),
    intervalIntegral.integral_add (hI 2) ((hI 3).add ((hI 4).add ((hI 5).add (hI 6)))),
    intervalIntegral.integral_add (hI 3) ((hI 4).add ((hI 5).add (hI 6))),
    intervalIntegral.integral_add (hI 4) ((hI 5).add (hI 6)),
    intervalIntegral.integral_add (hI 5) (hI 6),
    integral_layer_zero 6 hu'.1 (by push_cast; linarith [hu.2]), add_zero]

lemma omega_mul_hasDerivAt7 {u : ℝ} (hu : u ∈ Set.Ioo (2 : ℝ) 7) :
    HasDerivAt (fun w => w * sr3Omega w) (sr3Omega (u - 1)) u := by
  have h₁ : 1 < u - 1 := by linarith [hu.1]
  have h₇ : u - 1 < 7 := by linarith [hu.2]
  have hN := Icc_mem_nhds h₁ h₇
  have hDeriv := intervalIntegral.integral_hasDerivAt_right
    (omega_intervalIntegrable7 (a := 1) (b := u - 1) (by norm_num) ⟨h₁.le, h₇.le⟩)
    ⟨Set.Icc 1 7, hN, omega_continuousOn7.aestronglyMeasurable measurableSet_Icc⟩
    ((omega_continuousOn7 _ ⟨h₁.le, h₇.le⟩).continuousAt hN)
  have hComp := ((hDeriv.comp u ((hasDerivAt_id u).sub_const 1)).const_add 1)
  refine (by simpa only [id_eq, mul_one, Function.comp_apply] using hComp :
    HasDerivAt (fun w => 1 + ∫ v in (1 : ℝ)..(w - 1), sr3Omega v)
      (sr3Omega (u - 1)) u).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hu.1 hu.2] with w hw using omega_delay7 hw

end SieveRange3Rough
end
end Goldbach
