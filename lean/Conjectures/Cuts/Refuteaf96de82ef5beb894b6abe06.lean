import Mathlib

open Finset

namespace Cut6173Refutation

theorem sum_neg (y : ℝ) (hy : 0 < y) :
    (∑ x4 ∈ Finset.range (⌊-y⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4) = 0 := by
  have hfloor : ⌊-y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  have hfilter : (Finset.range (⌊-y⌋₊ + (1 : ℕ))).filter Nat.Prime = ∅ := by
    rw [hfloor]
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨hn, hp⟩
    have hn0 : n = 0 := by omega
    exact Nat.not_prime_zero (hn0 ▸ hp)
  rw [hfilter, Finset.sum_empty]

theorem not_cut :
    ¬ (∃ (x1 : ℝ), ∀ (x2 : ℝ), (1500 : ℝ) ≤ Real.log x2 →
      |∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4
        - Real.log (Real.log x2) - x1| ≤ (1 : ℝ) / ((5 : ℝ) * Real.log x2 ^ (3 : ℕ))) := by
  rintro ⟨x1, h⟩

  have hy1 : (0 : ℝ) < Real.exp 1500 := Real.exp_pos _
  have hy2 : (0 : ℝ) < Real.exp 3000 := Real.exp_pos _
  have hlog1 : Real.log (-(Real.exp 1500)) = 1500 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  have hlog2 : Real.log (-(Real.exp 3000)) = 3000 := by
    rw [Real.log_neg_eq_log, Real.log_exp]
  have h1 := h (-(Real.exp 1500)) (by rw [hlog1])
  have h2 := h (-(Real.exp 3000)) (by rw [hlog2]; norm_num)

  rw [sum_neg (Real.exp 1500) hy1, hlog1] at h1
  rw [sum_neg (Real.exp 3000) hy2, hlog2] at h2

  have hb1 : |Real.log 1500 + x1| ≤ 1 / ((5 : ℝ) * (1500 : ℝ) ^ (3 : ℕ)) := by
    rw [show (0 : ℝ) - Real.log 1500 - x1 = -(Real.log 1500 + x1) by ring, abs_neg] at h1
    exact h1
  have hb2 : |Real.log 3000 + x1| ≤ 1 / ((5 : ℝ) * (3000 : ℝ) ^ (3 : ℕ)) := by
    rw [show (0 : ℝ) - Real.log 3000 - x1 = -(Real.log 3000 + x1) by ring, abs_neg] at h2
    exact h2

  have hdiff : Real.log 3000 - Real.log 1500 = Real.log 2 := by
    have hd := Real.log_div (by norm_num : (3000 : ℝ) ≠ 0) (by norm_num : (1500 : ℝ) ≠ 0)
    have hq : (3000 : ℝ) / 1500 = 2 := by norm_num
    rw [hq] at hd
    linarith

  have htri : |Real.log 3000 - Real.log 1500| ≤
      1 / ((5 : ℝ) * (1500 : ℝ) ^ (3 : ℕ)) + 1 / ((5 : ℝ) * (3000 : ℝ) ^ (3 : ℕ)) := by
    have hsub : Real.log 3000 - Real.log 1500 = (Real.log 3000 + x1) - (Real.log 1500 + x1) := by
      ring
    rw [hsub]
    calc |(Real.log 3000 + x1) - (Real.log 1500 + x1)|
        ≤ |Real.log 3000 + x1| + |Real.log 1500 + x1| := abs_sub _ _
      _ ≤ 1 / ((5 : ℝ) * (3000 : ℝ) ^ (3 : ℕ)) + 1 / ((5 : ℝ) * (1500 : ℝ) ^ (3 : ℕ)) := add_le_add hb2 hb1
      _ = _ := by ring
  have hup : 1 / ((5 : ℝ) * (1500 : ℝ) ^ (3 : ℕ)) +
      1 / ((5 : ℝ) * (3000 : ℝ) ^ (3 : ℕ)) < Real.log 2 := by
    have hgt := Real.log_two_gt_d9
    have hnum : 1 / ((5 : ℝ) * (1500 : ℝ) ^ (3 : ℕ)) +
        1 / ((5 : ℝ) * (3000 : ℝ) ^ (3 : ℕ)) < 0.69 := by norm_num
    linarith
  have hpos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [hdiff, abs_of_pos hpos] at htri
  linarith

end Cut6173Refutation

open Cut6173Refutation in
theorem Conjectures.Cuts.Refuteaf96de82ef5beb894b6abe06 : ¬ (∃ (x1 : ℝ), ∀ (x2 : ℝ), (1500 : ℝ) ≤ Real.log x2 → |∑ x4 ∈ Finset.range (⌊x2⌋₊ + (1 : ℕ)) with Nat.Prime x4, (1 : ℝ) / ↑x4 - Real.log (Real.log x2) - x1| ≤ (1 : ℝ) / ((5 : ℝ) * Real.log x2 ^ (3 : ℕ))) := by
  first
  | exact Cut6173Refutation.not_cut
  | exact Cut6173Refutation.sum_neg
