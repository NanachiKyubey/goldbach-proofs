import Goldbach.PowerSavingDefs
import Goldbach.ModelMajorAux2

/-! Choose the discrete window length and bound its Fourier multiplier near an integer. -/

namespace Goldbach.PowerSavingRankRange

open Finset
open scoped Classical

noncomputable section

lemma rankWindowLength_bounds {X d : ℕ} (hX : 0 < X) (hd : 0 < d) (hdX : d ≤ X) (t : ℝ) :
    let z := max t ((d : ℝ) / x X)
    let length := rankWindowLength X d t
    1 ≤ length ∧ d * length ≤ X ∧ 1 ≤ 16 * z * (length : ℝ) ∧
      (1 < length → (length : ℝ) * t ≤ 1 / 8) := by
  dsimp only
  let z := max t ((d : ℝ) / x X)
  let q := 1 / (8 * z)
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hz : 0 < z := (div_pos hdr hx).trans_le (le_max_right _ _)
  have hden : 0 < 8 * z := by positivity
  have hq : 0 ≤ q := (one_div_pos.mpr hden).le
  change 1 ≤ max 1 ⌊q⌋₊ ∧ d * max 1 ⌊q⌋₊ ≤ X ∧ 1 ≤ 16 * z * (max 1 ⌊q⌋₊ : ℕ) ∧
    (1 < max 1 ⌊q⌋₊ → (max 1 ⌊q⌋₊ : ℕ) * t ≤ 1 / 8)
  by_cases hlarge : 2 ≤ q
  · have hf : 2 ≤ ⌊q⌋₊ := (Nat.le_floor_iff hq).mpr (by simpa using hlarge)
    rw [max_eq_right (show 1 ≤ ⌊q⌋₊ by omega)]
    have hcap : (⌊q⌋₊ : ℝ) * z ≤ 1 / 8 := by
      have h := (le_div_iff₀ hden).mp (Nat.floor_le hq)
      linarith only [h]
    have hmul : d * ⌊q⌋₊ ≤ X := by
      have h := mul_le_mul_of_nonneg_left (show (d : ℝ) / x X ≤ z from le_max_right _ _)
        (Nat.cast_nonneg ⌊q⌋₊)
      have hdiv : (⌊q⌋₊ : ℝ) * (d : ℝ) / x X ≤ 1 := by
        rw [mul_div_assoc]
        exact h.trans (hcap.trans (by norm_num))
      have hprod := (div_le_iff₀ hx).mp hdiv
      simpa only [one_mul, x, mul_comm (⌊q⌋₊ : ℝ) (d : ℝ), ← Nat.cast_mul, Nat.cast_le] using hprod
    have hhalf : q ≤ 2 * (⌊q⌋₊ : ℝ) := by
      have hf' := Nat.lt_floor_add_one q
      linarith only [hlarge, hf']
    have hscale := (div_le_iff₀ hden).mp hhalf
    refine ⟨by omega, hmul, by linarith only [hscale], fun _ => ?_⟩
    exact (mul_le_mul_of_nonneg_left (show t ≤ z from le_max_left _ _) (Nat.cast_nonneg _)).trans hcap
  · have hf : ⌊q⌋₊ < 2 := by
      have h : (⌊q⌋₊ : ℝ) < 2 := (Nat.floor_le hq).trans_lt (lt_of_not_ge hlarge)
      exact_mod_cast h
    rw [max_eq_left (show ⌊q⌋₊ ≤ 1 by omega)]
    have hscale := (div_lt_iff₀ hden).mp (lt_of_not_ge hlarge)
    refine ⟨le_rfl, by simpa using hdX, ?_, by omega⟩
    push_cast
    linarith only [hscale]

lemma torusDist_neg (y : ℝ) : torusDist (-y) = torusDist y := by
  have h (z : ℝ) : torusDist (-z) ≤ torusDist z := calc
    _ ≤ |-z - ((-round z : ℤ) : ℝ)| := round_le (-z) (-round z)
    _ = _ := by
      rw [Int.cast_neg, show -z - -(round z : ℝ) = -(z - (round z : ℝ)) by ring, abs_neg]
      rfl
  exact le_antisymm (h y) (by simpa only [neg_neg] using h (-y))

lemma negativeBlock_norm_lower (length : ℕ) (y : ℝ)
    (hwidth : length = 1 ∨ (length : ℝ) * torusDist y ≤ 1 / 8) :
    (length : ℝ) / 2 ≤ ‖negativeBlock length y‖ := by
  rcases hwidth with rfl | hy
  · have he : e 0 = 1 := (Fourier.e_eq_one_iff 0).mpr ⟨0, by simp⟩
    norm_num [negativeBlock, range_one, he]
  let z : ℝ := y - (round y : ℝ)
  have hphase (j : ℕ) : e (-(j : ℝ) * y) = e (-(j : ℝ) * z) := by
    let m : ℤ := -(j : ℤ) * round y
    have he : e (m : ℝ) = 1 := (Fourier.e_eq_one_iff _).mpr ⟨m, rfl⟩
    have hshift : -(j : ℝ) * y = -(j : ℝ) * z + (m : ℝ) := by
      dsimp [z, m]
      push_cast
      ring
    rw [hshift, Fourier.e_add, he, mul_one]
  have hre (j : ℕ) (hj : j ∈ range length) : 1 / 2 ≤ (e (-(j : ℝ) * y)).re := by
    have hjr : (j : ℝ) ≤ length := Nat.cast_le.mpr (mem_range.mp hj).le
    have hz : (j : ℝ) * |z| ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right hjr (abs_nonneg z)).trans hy
    have hangle : |2 * Real.pi * (-(j : ℝ) * z)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg j)]
      have h := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2 * Real.pi)
      linarith only [h, Real.pi_pos]
    rw [hphase, ModelMajor.e_eq_exp_I_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      ← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [Real.pi_pos]) hangle
  calc
    _ = ∑ _j ∈ range length, (1 / 2 : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ j ∈ range length, (e (-(j : ℝ) * y)).re := sum_le_sum hre
    _ = (negativeBlock length y).re := by
      change (∑ j ∈ range length, Complex.reCLM (e (-(j : ℝ) * y))) =
        Complex.reCLM (∑ j ∈ range length, e (-(j : ℝ) * y))
      rw [map_sum]
    _ ≤ _ := Complex.re_le_norm _

end
end Goldbach.PowerSavingRankRange
