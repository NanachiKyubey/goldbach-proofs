import Goldbach.DoubleSieveDefs
import Goldbach.DoubleSieveRoughAuxDensity
import Goldbach.SieveRange2BuchstabAuxDelay
import Batteries.Tactic.OpenPrivate

/-! Double sieve, module R. The seven-layer density `dsOmega` on `[1,8]`: continuity, the initial
value and both forms of the delay equation. This is the stage-3 file `SieveRange3RoughAuxDelay`
with one more layer: the layer bookkeeping is the stage-2 one, and the continuity of every layer
on `[1,8]` comes from `layer_regular8`. -/

namespace Goldbach

open Finset Filter MeasureTheory
open scoped Classical Interval Topology

noncomputable section

namespace DoubleSieveRough

open private layer_succ_eq layer_zero_at_start integral_layer_zero
  from Goldbach.SieveRange2BuchstabAuxDelay

lemma layer_intervalIntegrable8 (j : ℕ) {a b : ℝ}
    (ha : a ∈ Set.Icc (1 : ℝ) 8) (hb : b ∈ Set.Icc (1 : ℝ) 8) :
    IntervalIntegrable (sr2Layer j) volume a b :=
  ((continuousOn_layer8 j).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma layer_succ_mul8 (j : ℕ) (hj : 1 ≤ j) {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 8) :
    u * sr2Layer (j + 1) u = ∫ w in (1 : ℝ)..(u - 1), sr2Layer j w := by
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 8 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [layer_succ_eq j hj, mul_comm u, div_mul_cancel₀ _ hu₀]
  by_cases h : (j : ℝ) ≤ u - 1
  · rw [max_eq_right h]
    have hj' : (j : ℝ) ∈ Set.Icc (1 : ℝ) 8 := ⟨by exact_mod_cast hj, h.trans hu'.2⟩
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (layer_intervalIntegrable8 j (a := 1) (by norm_num) hj')
      (layer_intervalIntegrable8 j hj' hu')
    rwa [integral_layer_zero j hj'.1 le_rfl, zero_add] at hSplit
  · rw [max_eq_left (le_of_not_ge h), intervalIntegral.integral_same,
      integral_layer_zero j hu'.1 (le_of_not_ge h)]

private lemma omega_eq_add8 (u : ℝ) : dsOmega u =
    sr2Layer 1 u + (sr2Layer 2 u + (sr2Layer 3 u + (sr2Layer 4 u +
      (sr2Layer 5 u + (sr2Layer 6 u + sr2Layer 7 u))))) := by
  unfold dsOmega
  rw [show Finset.Icc (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6, 7} by decide +kernel]
  simp

lemma omega_continuousOn8 : ContinuousOn dsOmega (Set.Icc 1 8) := by
  unfold dsOmega
  exact continuousOn_finsetSum _ fun j _ => continuousOn_layer8 j

lemma omega_intervalIntegrable8 {a b : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 8)
    (hb : b ∈ Set.Icc (1 : ℝ) 8) : IntervalIntegrable dsOmega volume a b :=
  (omega_continuousOn8.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

lemma omega_initial8 {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : dsOmega u = 1 / u := by
  rw [omega_eq_add8, sr2Layer, if_pos hu.1]
  have hz (j : ℕ) (hj : 2 ≤ j) : sr2Layer j u = 0 :=
    layer_zero_at_start j hj (hu.2.trans (by exact_mod_cast hj))
  simp [hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
    hz 6 (by decide), hz 7 (by decide)]

lemma omega_delay8 {u : ℝ} (hu : u ∈ Set.Icc (2 : ℝ) 8) :
    u * dsOmega u = 1 + ∫ w in (1 : ℝ)..(u - 1), dsOmega w := by
  have hu' : u - 1 ∈ Set.Icc (1 : ℝ) 8 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI (j : ℕ) := layer_intervalIntegrable8 j (by norm_num : (1 : ℝ) ∈ Set.Icc 1 8) hu'
  simp only [omega_eq_add8, mul_add]
  simp only [layer_succ_mul8 1 (by decide) hu, layer_succ_mul8 2 (by decide) hu,
    layer_succ_mul8 3 (by decide) hu, layer_succ_mul8 4 (by decide) hu,
    layer_succ_mul8 5 (by decide) hu, layer_succ_mul8 6 (by decide) hu]
  rw [sr2Layer, if_pos (by linarith [hu.1] : 1 ≤ u)]
  have hu₀ : u ≠ 0 := by linarith [hu.1]
  have h₁ : u * (1 / u) = 1 := by field_simp
  rw [h₁, intervalIntegral.integral_add (hI 1)
      ((hI 2).add ((hI 3).add ((hI 4).add ((hI 5).add ((hI 6).add (hI 7)))))),
    intervalIntegral.integral_add (hI 2)
      ((hI 3).add ((hI 4).add ((hI 5).add ((hI 6).add (hI 7))))),
    intervalIntegral.integral_add (hI 3) ((hI 4).add ((hI 5).add ((hI 6).add (hI 7)))),
    intervalIntegral.integral_add (hI 4) ((hI 5).add ((hI 6).add (hI 7))),
    intervalIntegral.integral_add (hI 5) ((hI 6).add (hI 7)),
    intervalIntegral.integral_add (hI 6) (hI 7),
    integral_layer_zero 7 hu'.1 (by push_cast; linarith [hu.2]), add_zero]

lemma omega_mul_hasDerivAt8 {u : ℝ} (hu : u ∈ Set.Ioo (2 : ℝ) 8) :
    HasDerivAt (fun w => w * dsOmega w) (dsOmega (u - 1)) u := by
  have h₁ : 1 < u - 1 := by linarith [hu.1]
  have h₈ : u - 1 < 8 := by linarith [hu.2]
  have hN := Icc_mem_nhds h₁ h₈
  have hDeriv := intervalIntegral.integral_hasDerivAt_right
    (omega_intervalIntegrable8 (a := 1) (b := u - 1) (by norm_num) ⟨h₁.le, h₈.le⟩)
    ⟨Set.Icc 1 8, hN, omega_continuousOn8.aestronglyMeasurable measurableSet_Icc⟩
    ((omega_continuousOn8 _ ⟨h₁.le, h₈.le⟩).continuousAt hN)
  have hComp := ((hDeriv.comp u ((hasDerivAt_id u).sub_const 1)).const_add 1)
  refine (by simpa only [id_eq, mul_one, Function.comp_apply] using hComp :
    HasDerivAt (fun w => 1 + ∫ v in (1 : ℝ)..(w - 1), dsOmega v)
      (dsOmega (u - 1)) u).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hu.1 hu.2] with w hw using omega_delay8 hw

end DoubleSieveRough
end
end Goldbach
