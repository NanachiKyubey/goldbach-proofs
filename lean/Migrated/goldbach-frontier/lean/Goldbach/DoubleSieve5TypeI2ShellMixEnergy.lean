import Goldbach.DoubleSieve5TypeI2ShellSmoothingMix
import Goldbach.DoubleSieve5TypeI2ShellChartFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

/-- A positive mixture of total weight at most one preserves a square bound. -/
theorem norm_mix_sq_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (f : ι → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i ≤ 1) :
    ‖∑ i ∈ I, (w i : ℂ) * f i‖ ^ 2 ≤ ∑ i ∈ I, w i * ‖f i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ I, (w i : ℂ) * f i‖ ≤ ∑ i ∈ I, w i * ‖f i‖ := by
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  let a (i : ι) := Real.sqrt (w i)
  let b (i : ι) := Real.sqrt (w i) * ‖f i‖
  have ha (i : ι) (hi : i ∈ I) : a i ^ 2 = w i := Real.sq_sqrt (hw i hi)
  have hb (i : ι) (hi : i ∈ I) : b i ^ 2 = w i * ‖f i‖ ^ 2 := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hab (i : ι) (hi : i ∈ I) : a i * b i = w i * ‖f i‖ := by
    dsimp [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  calc
    _ ≤ (∑ i ∈ I, w i * ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (∑ i ∈ I, a i * b i) ^ 2 := by
      congr 1
      exact Finset.sum_congr rfl fun i hi => (hab i hi).symm
    _ ≤ (∑ i ∈ I, a i ^ 2) * (∑ i ∈ I, b i ^ 2) := sum_mul_sq_le_sq_mul_sq I a b
    _ = (∑ i ∈ I, w i) * (∑ i ∈ I, w i * ‖f i‖ ^ 2) := by
      rw [Finset.sum_congr rfl ha, Finset.sum_congr rfl hb]
    _ ≤ _ := mul_le_of_le_one_left
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) hsum

theorem integral_mix_sq_le {ι : Type*} (I : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i ≤ 1)
    (hf : ∀ i ∈ I, Continuous (f i)) {S : Set ℝ} {a b : ℝ}
    (hS : MeasurableSet S) (hSub : S ⊆ Set.Icc a b) :
    (∫ β in S, ‖∑ i ∈ I, (w i : ℂ) * f i β‖ ^ 2) ≤
      ∑ i ∈ I, w i * (∫ β in S, ‖f i β‖ ^ 2) := by
  have hL : IntegrableOn (fun β => ‖∑ i ∈ I, (w i : ℂ) * f i β‖ ^ (2 : ℕ)) S :=
    ((continuous_finsetSum I fun i hi => continuous_const.mul (hf i hi)).norm.pow _).integrableOn_Icc.mono_set hSub
  have hR (i : ι) (hi : i ∈ I) : IntegrableOn (fun β => w i * ‖f i β‖ ^ (2 : ℕ)) S :=
    (continuous_const.mul ((hf i hi).norm.pow _)).integrableOn_Icc.mono_set hSub
  calc
    _ ≤ ∫ β in S, ∑ i ∈ I, w i * ‖f i β‖ ^ (2 : ℕ) :=
      setIntegral_mono_on hL (integrable_finsetSum I hR) hS
        (fun β _ => norm_mix_sq_le I w (fun i => f i β) hw hsum)
    _ = _ := by rw [integral_finsetSum I hR]; simp_rw [integral_const_mul]

theorem projected_mix_energy_le {ι : Type*} {X q : ℕ} [NeZero q] (I : Finset ι)
    (w : ι → ℝ) (f : ι → ℝ → ℂ) (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i ≤ 1)
    (hf : ∀ i ∈ I, Continuous (f i)) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ i ∈ I, (∫ β in wideOffset X q,
      ∑ a : (ZMod q)ˣ, ‖project (chart (f i) β) a‖ ^ 2) ≤ M) :
    (∫ β in wideOffset X q, ∑ a : (ZMod q)ˣ,
      ‖project (chart (fun t => ∑ i ∈ I, (w i : ℂ) * f i t) β) a‖ ^ 2) ≤ M := by
  let S := wideOffset X q
  let g (i : ι) (a : (ZMod q)ˣ) (β : ℝ) := project (chart (f i) β) a
  have hg (i : ι) (hi : i ∈ I) (a : (ZMod q)ˣ) : Continuous (g i a) :=
    continuous_project_chart (hf i hi) a
  have he (β : ℝ) (a : (ZMod q)ˣ) :
      project (chart (fun t => ∑ i ∈ I, (w i : ℂ) * f i t) β) a =
        ∑ i ∈ I, (w i : ℂ) * g i a β := by
    rw [show chart (fun t => ∑ i ∈ I, (w i : ℂ) * f i t) β =
      fun a => ∑ i ∈ I, (w i : ℂ) * chart (f i) β a from rfl, project_sum]
    exact Finset.sum_congr rfl fun i _ => project_smul _ _ _
  simp_rw [he]
  have hi (a : (ZMod q)ˣ) : IntegrableOn (fun β => ‖∑ i ∈ I, (w i : ℂ) * g i a β‖ ^ (2 : ℕ)) S :=
    ((continuous_finsetSum I fun i hi => continuous_const.mul (hg i hi a)).norm.pow _).integrableOn_Icc
  change (∫ β in S, ∑ a : (ZMod q)ˣ, ‖∑ i ∈ I, (w i : ℂ) * g i a β‖ ^ (2 : ℕ)) ≤ _
  rw [integral_finsetSum univ (fun a _ => hi a)]
  calc
    _ ≤ ∑ a : (ZMod q)ˣ, ∑ i ∈ I, w i * (∫ β in S, ‖g i a β‖ ^ (2 : ℕ)) :=
      Finset.sum_le_sum fun a _ => integral_mix_sq_le I w (fun i => g i a) hw hsum
        (fun i hi => hg i hi a) measurableSet_Icc Set.Subset.rfl
    _ = ∑ i ∈ I, w i * (∫ β in S, ∑ a : (ZMod q)ˣ, ‖g i a β‖ ^ (2 : ℕ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hgi (a : (ZMod q)ˣ) : IntegrableOn (fun β => ‖g i a β‖ ^ (2 : ℕ)) S :=
        ((hg i hi a).norm.pow _).integrableOn_Icc
      rw [integral_finsetSum univ (fun a _ => hgi a), ← Finset.mul_sum]
    _ ≤ ∑ i ∈ I, w i * M := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hBound i hi) (hw i hi)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hM hsum

end

end Goldbach.DoubleSieve5TypeI2Shell
