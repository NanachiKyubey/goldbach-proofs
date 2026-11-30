import Mathlib

open Finset

namespace Cut3033Refutation

theorem not_cut :
    ¬ (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (132 : ℝ) < Real.log x2 → Real.log (Real.log x2) + x1 - (1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) - (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)) ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  intro h
  dsimp only at h
  set B : ℝ := Real.eulerMascheroniConstant +
    ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) +
      (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) with hB
  let E : ℝ := Real.exp (|B| + 1)
  let L : ℝ := Real.exp (E + 10)
  let x2 : ℝ := -(Real.exp L)
  have hBabs : (0 : ℝ) ≤ |B| := abs_nonneg B
  have hE : |B| + 2 ≤ E := by
    have := Real.add_one_le_exp (|B| + 1)
    dsimp [E]; linarith
  have hL1 : (1 : ℝ) ≤ L := by
    have := Real.add_one_le_exp (E + 10)
    dsimp [L]; linarith [hE, hBabs]
  have hexp11 : (132 : ℝ) < Real.exp 11 := by
    have h1 : Real.exp (11 : ℝ) = Real.exp 1 ^ (11 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2 : ℝ) ^ (11 : ℕ) ≤ Real.exp 1 ^ (11 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 11
    rw [h1]
    have : (2048 : ℝ) = 2 ^ (11 : ℕ) := by norm_num
    linarith
  have hL132 : (132 : ℝ) < L := by
    have h11 : (11 : ℝ) ≤ E + 10 := by linarith [hE, hBabs]
    have := Real.exp_le_exp.mpr h11
    dsimp [L]; linarith
  have hx2 : x2 < 0 := by
    dsimp [x2]; linarith [Real.exp_pos L]
  have hceil : (⌈x2⌉₊ : ℕ) = 0 := by
    have hle : ⌈x2⌉₊ ≤ 0 := Nat.ceil_le.mpr hx2.le
    omega
  have hlog : Real.log x2 = L := by
    dsimp [x2]
    rw [Real.log_neg_eq_log, Real.log_exp]
  have hlogL : Real.log L = E + 10 := by
    dsimp [L]; rw [Real.log_exp]
  have h132 : (132 : ℝ) < Real.log x2 := by rw [hlog]; exact hL132
  have hsum : (∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) = 0 := by
    rw [hceil]; simp
  have hpos : 0 < Real.log (Real.log x2) + B - (1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) -
      (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)) := by
    rw [hlog, hlogL]
    have hmain : (12 : ℝ) ≤ E + 10 + B := by
      have := neg_le_abs B
      linarith [hE]
    have h3' : (1 : ℝ) ≤ L ^ (3 : ℕ) := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL1 3
    have h4' : (1 : ℝ) ≤ L ^ (4 : ℕ) := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL1 4
    have h3 : (1 : ℝ) / ((20 : ℝ) * L ^ (3 : ℕ)) ≤ 1 / 20 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      nlinarith
    have h4 : (3 : ℝ) / ((16 : ℝ) * L ^ (4 : ℕ)) ≤ 3 / 16 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      nlinarith
    linarith
  have hh := h x2 h132
  rw [hsum] at hh
  linarith

end Cut3033Refutation

theorem refutation_main :
    ¬ (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (132 : ℝ) < Real.log x2 → Real.log (Real.log x2) + x1 - (1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) - (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)) ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) :=
  Cut3033Refutation.not_cut

open Cut3033Refutation in
theorem Conjectures.Cuts.Refutef1c6f1aab3d35212d9e49635 : ¬ (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (132 : ℝ) < Real.log x2 → Real.log (Real.log x2) + x1 - (1 : ℝ) / ((20 : ℝ) * Real.log x2 ^ (3 : ℕ)) - (3 : ℝ) / ((16 : ℝ) * Real.log x2 ^ (4 : ℕ)) ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / (↑x4 : ℝ)) := by
  first
  | exact refutation_main
