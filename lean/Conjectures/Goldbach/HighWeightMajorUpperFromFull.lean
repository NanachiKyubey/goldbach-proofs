import Mathlib
import Conjectures.Goldbach.MinorBilinearSupport
import Conjectures.Goldbach.WeightArcSplit
import Conjectures.Goldbach.MajorBilinearSupport
import Conjectures.Goldbach.ConvolutionBasics
import Conjectures.Goldbach.HighWeightMajorUpperToGoldbach
import Conjectures.Goldbach.LogCorrelationIff

open MeasureTheory
open Conjectures.Goldbach.MinorBilinearSupport_aux

namespace Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux

/-- Budget for passing from the full-weight major arc to the truncated-weight major arc. -/
noncomputable def budgetMaj (n K : ℕ) : ℝ :=
  2 * ((4 * (Q n : ℝ) ^ 2 / (n : ℝ)) *
      (((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ)))) +
    (4 * (Q n : ℝ) ^ 2 / (n : ℝ)) * (((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2)

/-- Budget for passing from the full-weight convolution to the truncated-weight convolution. -/
noncomputable def budgetConv (n K : ℕ) : ℝ :=
  2 * (Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
    Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2))

/-- The explicit low-part budget of `MinorBilinearSupport`. -/
noncomputable def budgetMin (n K : ℕ) : ℝ :=
  ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 +
    2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
      Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2))

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_of_lt hp.pos))
  · exact le_rfl

lemma cut_nonneg (K k : ℕ) : 0 ≤ cut K k := by
  unfold cut
  split_ifs
  · exact w_nonneg k
  · exact le_rfl

lemma conv_rest_expand (n K : ℕ) :
    Conjectures.Goldbach.WeightArcSplit_aux.conv (rest K) (rest K) n =
      Conjectures.Goldbach.WeightArcSplit_aux.conv w w n -
        2 * Conjectures.Goldbach.WeightArcSplit_aux.conv w (cut K) n +
        Conjectures.Goldbach.WeightArcSplit_aux.conv (cut K) (cut K) n := by
  have hpt : ∀ k : ℕ, rest K k * rest K (n - k) =
      w k * w (n - k) - (w k * cut K (n - k)) - (cut K k * w (n - k)) +
        cut K k * cut K (n - k) := by
    intro k
    simp only [rest]
    ring
  have hcross : (Finset.sum (Finset.range (n + 1)) (fun k => cut K k * w (n - k))) =
      Finset.sum (Finset.range (n + 1)) (fun k => w k * cut K (n - k)) :=
    Conjectures.Goldbach.ConvolutionBasics_aux.conv_symm (cut K) w n
  unfold Conjectures.Goldbach.WeightArcSplit_aux.conv
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcross]
  ring

/-- The major arc of the truncated weight is controlled by the full-weight major arc. -/
lemma re_majorU_rest_le (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    (Conjectures.Goldbach.WeightArcSplit_aux.majorU n (rest K)).re ≤
      (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re + budgetMaj n K := by
  have hrestU : Conjectures.Goldbach.MajorBilinearSupport_aux.restU K w = rest K := rfl
  have hcutU : Conjectures.Goldbach.MajorBilinearSupport_aux.cutU K w = cut K := rfl
  have hmr := Conjectures.Goldbach.MajorBilinearSupport_aux.majorU_rest n K w
  rw [hrestU, hcutU] at hmr
  have hB1 := Conjectures.Goldbach.MajorBilinearSupport_aux.norm_majorB_le n w (cut K) hn
  have hB2 := Conjectures.Goldbach.MajorBilinearSupport_aux.norm_majorB_le n (cut K) (cut K) hn
  have hW := Conjectures.Goldbach.MajorBilinearSupport_aux.sum_abs_w_le n hn
  have hC := sum_abs_cut_le n K hn hK
  have hW0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => |w k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hC0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hfac : 0 ≤ 4 * (Q n : ℝ) ^ 2 / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    positivity
  have hWC : Finset.sum (Finset.range (n + 1)) (fun k => |w k|) *
      Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) ≤
      ((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul hW hC hC0 (le_trans hW0 hW)
  have hCC : Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) *
      Finset.sum (Finset.range (n + 1)) (fun k => |cut K k|) ≤
      ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 := by
    have hL : 0 ≤ (K + 1 : ℝ) * Real.log (n : ℝ) := by
      have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    nlinarith
  have h1 : ‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)‖ ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) *
        (((n + 1 : ℝ) * Real.log (n : ℝ)) * ((K + 1 : ℝ) * Real.log (n : ℝ))) :=
    le_trans hB1 (mul_le_mul_of_nonneg_left hWC hfac)
  have h2 : ‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)‖ ≤
      4 * (Q n : ℝ) ^ 2 / (n : ℝ) * (((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2) :=
    le_trans hB2 (mul_le_mul_of_nonneg_left hCC hfac)
  have hself : Conjectures.Goldbach.WeightArcSplit_aux.majorU n (cut K) =
      Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K) :=
    (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB_self n (cut K)).symm
  have hre : ∀ z : ℂ, -(‖z‖) ≤ z.re := fun z => neg_le_of_abs_le (Complex.abs_re_le_norm z)
  have hr1 : -(‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)‖) ≤
      (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)).re := hre _
  have hr2 : -(‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)‖) ≤
      (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)).re := hre _
  have hr2' : (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)).re ≤
      ‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)‖ :=
    Complex.re_le_norm _
  have hsum : 2 * ‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)‖ +
      ‖Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)‖ ≤
      budgetMaj n K := by
    unfold budgetMaj
    linarith
  have hmr' : (Conjectures.Goldbach.WeightArcSplit_aux.majorU n (rest K)).re =
      (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re -
        2 * (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)).re +
        (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n (cut K) (cut K)).re := by
    have h := congrArg Complex.re hmr
    rw [hself] at h
    rw [Complex.add_re, Complex.sub_re] at h
    have h2 : ((2 : ℂ) * Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)).re =
        2 * (Conjectures.Goldbach.MajorBilinearSupport_aux.majorB n w (cut K)).re := by
      simp [Complex.mul_re]
    rw [h2] at h
    exact h
  rw [hmr']
  linarith

/-- The full-weight convolution is controlled by the truncated-weight convolution. -/
lemma conv_w_le_conv_rest (n K : ℕ) (hn : 1 ≤ n) (hK : K ≤ n) :
    Conjectures.Goldbach.WeightArcSplit_aux.conv w w n ≤
      Conjectures.Goldbach.WeightArcSplit_aux.conv (rest K) (rest K) n + budgetConv n K := by
  have hexp := conv_rest_expand n K
  have hcc : 0 ≤ Conjectures.Goldbach.WeightArcSplit_aux.conv (cut K) (cut K) n := by
    unfold Conjectures.Goldbach.WeightArcSplit_aux.conv
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (cut_nonneg K k) (cut_nonneg K (n - k)))
  have hcs := Conjectures.Goldbach.ConvolutionBasics_aux.conv_le_sqrt_mul_sqrt w (cut K) n
  have hsw := sum_sq_w_le n hn
  have hsc := sum_sq_cut_le n K hn hK
  have hA0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hB0 : 0 ≤ Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hA : Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2) ≤
      (n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := hsw
  have hB : Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2) ≤
      (K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2 := hsc
  have hsq : Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) *
      Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2)) ≤
      Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    have h1 : Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) ≤
        Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hA
    have h2 : Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (cut K k) ^ 2)) ≤
        Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hB
    have hnn : 0 ≤ Real.sqrt (Finset.sum (Finset.range (n + 1)) (fun k => (w k) ^ 2)) :=
      Real.sqrt_nonneg _
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (le_trans hnn h1)
  have hcs' : Conjectures.Goldbach.WeightArcSplit_aux.conv w (cut K) n ≤
      Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
        Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
    have hcb : Conjectures.Goldbach.WeightArcSplit_aux.conv w (cut K) n =
        Conjectures.Goldbach.ConvolutionBasics_aux.conv w (cut K) n := rfl
    rw [hcb]
    exact le_trans hcs hsq
  have hsum : 2 * Conjectures.Goldbach.WeightArcSplit_aux.conv w (cut K) n ≤ budgetConv n K := by
    unfold budgetConv
    linarith
  linarith

/-- A major-arc upper bound for the full weight gives one for the truncated weight. -/
lemma high_major_upper_of_full (n K : ℕ) (c : ℝ) (hn : 1 ≤ n) (hK : K ≤ n)
    (hupper : (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re ≤
      Conjectures.Goldbach.WeightArcSplit_aux.conv w w n + c / 4 * (n : ℝ))
    (hb : budgetMaj n K + budgetConv n K ≤ c / 4 * (n : ℝ)) :
    (Conjectures.Goldbach.WeightArcSplit_aux.majorU n (rest K)).re ≤
      Conjectures.Goldbach.WeightArcSplit_aux.conv (rest K) (rest K) n + c / 2 * (n : ℝ) := by
  have hmaj := re_majorU_rest_le n K hn hK
  have hcv := conv_w_le_conv_rest n K hn hK
  linarith

end Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux

theorem Conjectures.Goldbach.HighWeightMajorUpperFromFull
    (n K : ℕ) (c : ℝ) (hn : 1 ≤ n) (hK : K ≤ n) (hc : 0 < c)
    (hmaj : c * (n : ℝ) ≤ (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re)
    (hupper : (Conjectures.Goldbach.WeightArcSplit_aux.majorU n w).re ≤
      Conjectures.Goldbach.WeightArcSplit_aux.conv w w n + c / 4 * (n : ℝ))
    (hbudget : Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMaj n K +
      Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetConv n K +
      Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMin n K ≤ c / 4 * (n : ℝ)) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have hbm : Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMin n K =
      ((K + 1 : ℝ) * Real.log (n : ℝ)) ^ 2 +
        2 * (Real.sqrt ((K + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2) *
          Real.sqrt ((n + 1 : ℝ) * (Real.log (n : ℝ)) ^ 2)) := rfl
  have hbm0 : 0 ≤ Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMin n K := by
    rw [hbm]
    positivity
  have hb : Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMaj n K +
      Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetConv n K ≤ c / 4 * (n : ℝ) := by
    linarith
  have hhigh := Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.high_major_upper_of_full
    n K c hn hK hupper hb
  have hmaj' : c * (n : ℝ) ≤
      (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n w u * S n w u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [← Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.majorU_eq n w]
    exact hmaj
  have hhigh' : (intervalIntegral
        (fun t => (arcs n).indicator (fun u => S n (rest K) u * S n (rest K) u * E (-(n : ℝ) * u)) t)
        (0 : ℝ) 1 MeasureTheory.volume).re ≤
      Finset.sum (Finset.range (n + 1)) (fun k => rest K k * rest K (n - k)) + c / 2 * (n : ℝ) := by
    rw [← Conjectures.Goldbach.HighWeightMajorUpperToGoldbach_aux.majorU_eq n (rest K)]
    exact hhigh
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hbmaj0 : 0 ≤ Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMaj n K := by
    unfold Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMaj
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    positivity
  have hbconv0 : 0 ≤ Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetConv n K := by
    unfold Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetConv
    positivity
  have hmin : Conjectures.Goldbach.HighWeightMajorUpperFromFull_aux.budgetMin n K ≤
      c / 4 * (n : ℝ) := by linarith
  exact Conjectures.Goldbach.HighWeightMajorUpperToGoldbach n K c hn hK hc hmaj' hhigh' (by
    rw [← hbm]
    exact hmin)
