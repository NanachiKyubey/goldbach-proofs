import Goldbach.SieveRange2BuchstabAuxDelay
import Goldbach.SieveRange2BuchstabAuxData

namespace Goldbach.SieveRange2Buchstab

open MeasureTheory
open scoped Interval

noncomputable section

def cellPoint (i : ℕ) (s : ℝ) : ℝ := (gridPoint i : ℝ) + s / 8

lemma cellPoint_eq (i : ℕ) (s : ℝ) : cellPoint i s = 1 + (i : ℝ) / 8 + s / 8 := by
  simp [cellPoint, gridPoint]

private lemma cellPoint_mem {i : ℕ} (hi : i < 40) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cellPoint i s ∈ Set.Icc (1 : ℝ) 6 := by
  have hi' : (i : ℝ) ≤ 39 := by exact_mod_cast (show i ≤ 39 by omega)
  rw [cellPoint_eq]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i, hs.1], by linarith [hs.2]⟩

lemma cell_continuous (i : ℕ) : Continuous (cellPoint i) :=
  continuous_const.add (continuous_id.div_const _)

lemma cell_integral (f : ℝ → ℝ) (i : ℕ) (a b : ℝ) :
    (∫ x in cellPoint i a..cellPoint i b, f x) = (1 / 8 : ℝ) * ∫ y in a..b, f (cellPoint i y) := by
  simpa only [cellPoint, smul_eq_mul, one_div] using
    (intervalIntegral.inv_smul_integral_comp_add_div (a := a) (b := b) f 8 (gridPoint i : ℝ)).symm

private lemma cell_previous {i : ℕ} (hi : 0 < i) : cellPoint (i - 1) 1 = cellPoint i 0 := by
  simp only [cellPoint_eq, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
  ring

private lemma cell_delayed {i : ℕ} (hi : 8 ≤ i) (s : ℝ) : cellPoint (i - 8) s = cellPoint i s - 1 := by
  simp only [cellPoint_eq, Nat.cast_sub hi, Nat.cast_ofNat]
  ring

private lemma cell_step {i : ℕ} (hi : 8 ≤ i) (hi' : i < 40) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    cellPoint i s * sr2Omega (cellPoint i s) =
      (gridPoint i : ℝ) * sr2Omega (cellPoint (i - 1) 1) +
      (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..s, sr2Omega (cellPoint (i - 8) y) := by
  have hiR : (8 : ℝ) ≤ i := by exact_mod_cast hi
  have h₀ : 2 ≤ cellPoint i 0 := by rw [cellPoint_eq]; linarith
  have h₁ : cellPoint i 0 ≤ cellPoint i s := by rw [cellPoint_eq, cellPoint_eq]; linarith [hs.1]
  rw [← cell_integral, cell_delayed hi 0, cell_delayed hi s, cell_previous (by omega : 0 < i)]
  have hStart : cellPoint i 0 = (gridPoint i : ℝ) := by simp [cellPoint]
  simpa only [hStart] using omega_step h₀ h₁ (cellPoint_mem hi' hs).2

lemma integral_sub_bound {f g : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ y ∈ Set.Icc a b, |f y - g y| ≤ d) :
    |(∫ y in a..b, f y) - ∫ y in a..b, g y| ≤ d * (b - a) := by
  rw [← intervalIntegral.integral_sub hf hg]
  have h' := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => f y - g y)
    (a := a) (b := b) (C := d) fun y hy => by
      rw [Set.uIoc_of_le hab] at hy
      simpa only [Real.norm_eq_abs] using h y (Set.Ioc_subset_Icc_self hy)
  have hLength : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  simpa only [Real.norm_eq_abs, hLength] using h'

lemma remove_positive_scale {x a b e : ℝ} (hx : 0 < x) (h : |x * a - x * b| ≤ x * e) :
    |a - b| ≤ e := by
  rw [← mul_sub, abs_mul, abs_of_pos hx] at h
  exact (mul_le_mul_iff_right₀ hx).mp h

def layerPolynomial (i : ℕ) : ℝ → ℝ := polyEval coefficientCount (fun k => (layerRow i k : ℝ))

private lemma layer_residual {i : ℕ} (hi : i < 40) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |cellPoint i s * layerPolynomial i s - ((layerStart i : ℝ) + (1 / 8 : ℝ) *
      ∫ y in (0 : ℝ)..s, polyEval coefficientCount (fun k => (layerHistory i k : ℝ)) y)| ≤
      (residualBudget : ℝ) := by
  have h := rational_residual (layer_checked ⟨i, hi⟩) hs
  simpa only [layerRhs, cast_primitiveCoeff, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    eval_primitiveCoeff, show (1 / 8 : ℝ) * s = s / 8 by ring, cellPoint, layerPolynomial] using h

/-- The weighted delay equation lets the uniform error increase by at most one
residual budget per cell. The weights of the inherited errors sum to `cellPoint i s`. -/
lemma layer_approx (i : ℕ) : i < 40 → ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
    |sr2Omega (cellPoint i s) - layerPolynomial i s| ≤ ((i : ℝ) + 1) * (residualBudget : ℝ) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi s hs
    let ε : ℝ := residualBudget
    let E : ℝ := (i : ℝ) * ε
    let u := cellPoint i s
    have hε : 0 ≤ ε := by norm_num [ε, residualBudget]
    have hu := cellPoint_mem hi hs
    have hu₀ : 0 < u := zero_lt_one.trans_le hu.1
    have hεu : ε ≤ u * ε := le_mul_of_one_le_left hε hu.1
    have hE : 0 ≤ E := mul_nonneg (Nat.cast_nonneg _) hε
    have hRes := layer_residual hi hs
    change |sr2Omega u - layerPolynomial i s| ≤ ((i : ℝ) + 1) * ε
    apply remove_positive_scale hu₀
    by_cases hSmall : i < 8
    · have hiR : (i : ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
      have hu₂ : u ≤ 2 := by dsimp only [u]; rw [cellPoint_eq]; linarith [hs.2]
      have hInit : u * sr2Omega u = 1 := by
        rw [omega_initial ⟨hu.1, hu₂⟩, mul_one_div_cancel hu₀.ne']
      simp only [layerStart, layerHistory, if_pos hSmall, Rat.cast_one, Rat.cast_zero,
        polyEval, zero_mul, Finset.sum_const_zero, intervalIntegral.integral_zero, mul_zero,
        add_zero] at hRes
      rw [hInit, abs_sub_comm]
      calc
        |u * layerPolynomial i s - 1| ≤ ε := hRes
        _ ≤ u * (((i : ℝ) + 1) * ε) := by
          have := mul_nonneg hu₀.le hE
          nlinarith only [hεu, this]
    · have hi₈ : 8 ≤ i := Nat.le_of_not_gt hSmall
      have hPrior (j : ℕ) (hj : j < i) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
          |sr2Omega (cellPoint j y) - layerPolynomial j y| ≤ E := by
        have hjR : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        exact (ih j hj (hj.trans hi) hy).trans (mul_le_mul_of_nonneg_right hjR hε)
      let F := fun y => sr2Omega (cellPoint (i - 8) y)
      let P := layerPolynomial (i - 8)
      have hF : IntervalIntegrable F volume 0 s := by
        refine (omega_continuousOn.comp (cell_continuous (i - 8)).continuousOn ?_).intervalIntegrable_of_Icc hs.1
        exact fun y hy => cellPoint_mem (by omega) ⟨hy.1, hy.2.trans hs.2⟩
      have hP : IntervalIntegrable P volume 0 s := (polyEval_continuous _ _).intervalIntegrable _ _
      have hInt : |(∫ y in (0 : ℝ)..s, F y) - ∫ y in (0 : ℝ)..s, P y| ≤ E * s := by
        simpa only [sub_zero] using integral_sub_bound hs.1 hF hP
          (fun y hy => hPrior (i - 8) (by omega) ⟨hy.1, hy.2.trans hs.2⟩)
      have hPrev := hPrior (i - 1) (by omega) (y := 1) (by norm_num)
      let z : ℝ := gridPoint i
      have hz : 0 ≤ z := by dsimp [z, gridPoint]; positivity
      have hRes' : |u * layerPolynomial i s -
          (z * layerPolynomial (i - 1) 1 + (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..s, P y)| ≤ ε := by
        simpa only [layerStart, layerHistory, if_neg hSmall, Rat.cast_mul, cast_polyEval,
          Rat.cast_one, layerPolynomial, P] using hRes
      have hStep : u * sr2Omega u = z * sr2Omega (cellPoint (i - 1) 1) +
          (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..s, F y := cell_step hi₈ hi hs
      have hHead : |z * (sr2Omega (cellPoint (i - 1) 1) - layerPolynomial (i - 1) 1) +
          (1 / 8 : ℝ) * ((∫ y in (0 : ℝ)..s, F y) - ∫ y in (0 : ℝ)..s, P y)| ≤ u * E := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hz, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 8 : ℝ))]
        calc
          _ ≤ z * E + (1 / 8 : ℝ) * (E * s) := add_le_add
            (mul_le_mul_of_nonneg_left hPrev hz) (mul_le_mul_of_nonneg_left hInt (by norm_num))
          _ = u * E := by dsimp only [u, cellPoint, z]; ring
      have hSplit : u * sr2Omega u - u * layerPolynomial i s =
          (z * (sr2Omega (cellPoint (i - 1) 1) - layerPolynomial (i - 1) 1) +
            (1 / 8 : ℝ) * ((∫ y in (0 : ℝ)..s, F y) - ∫ y in (0 : ℝ)..s, P y)) +
          ((z * layerPolynomial (i - 1) 1 + (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..s, P y) -
            u * layerPolynomial i s) := by rw [hStep]; ring
      have hResRev : |(z * layerPolynomial (i - 1) 1 + (1 / 8 : ℝ) * ∫ y in (0 : ℝ)..s, P y) -
          u * layerPolynomial i s| ≤ ε := by rw [abs_sub_comm]; exact hRes'
      have hBudget : u * E + ε ≤ u * (((i : ℝ) + 1) * ε) := by
        dsimp only [E]
        nlinarith only [hεu]
      rw [hSplit]
      exact (abs_add_le _ _).trans ((add_le_add hHead hResRev).trans hBudget)

end
end Goldbach.SieveRange2Buchstab
