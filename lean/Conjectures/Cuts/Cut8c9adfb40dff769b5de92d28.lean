import Mathlib

-- child 1 zh: 中央奇数窗内素数对的对数权质量至少为二的 n 次方的四分之一，这是本题的核心配对质量下界（哥德巴赫型解析输入）。
-- child 1 en: The prime-pair logarithmic mass over the central odd window is at least a quarter of two to the n, the hard Goldbach-type pairing input.
-- child 2 zh: 同一窗内两个单边素数对数权之和减去窗长修正后不超过二的 n 次方的 19/24，这是素数定理量级的软估计。
-- child 2 en: The two one-sided prime-log masses over the same window minus the window-length correction is at most 19/24 of two to the n, a prime-number-theorem level soft estimate.

theorem Conjectures.Cuts.Cut8c9adfb40dff769b5de92d28
    (h₁ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
      (1 / 4 : ℝ) * (2 : ℝ) ^ n ≤
        ∑ x ∈ ({x ∈ Finset.range ((2 : ℕ) ^ n + 1) | (2 : ℕ) ^ n ≤ 3 * x ∧ 3 * x ≤ 2 * (2 : ℕ) ^ n ∧ x % 2 = 1} : Finset ℕ), (if Nat.Prime x then Real.log (x : ℝ) else 0) * (if Nat.Prime ((2 : ℕ) ^ n - x) then Real.log ((((2 : ℕ) ^ n - x : ℕ)) : ℝ) else 0))
    (h₂ : ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
      (∑ x ∈ ({x ∈ Finset.range ((2 : ℕ) ^ n + 1) | (2 : ℕ) ^ n ≤ 3 * x ∧ 3 * x ≤ 2 * (2 : ℕ) ^ n ∧ x % 2 = 1} : Finset ℕ), (2 * (if Nat.Prime x then Real.log (x : ℝ) else 0) + 2 * (if Nat.Prime ((2 : ℕ) ^ n - x) then Real.log ((((2 : ℕ) ^ n - x : ℕ)) : ℝ) else 0) - 4)) ≤ (19 / 24 : ℝ) * (2 : ℝ) ^ n) :
    (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log ↑x1 else (0 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         have x6 : ℕ := (2 : ℕ) ^ x4;         have x7 : Finset ℕ := {x7 ∈ Finset.range (x6 + (1 : ℕ)) | x6 ≤ (3 : ℕ) * x7 ∧ (3 : ℕ) * x7 ≤ (2 : ℕ) * x6 ∧ x7 % (2 : ℕ) = (1 : ℕ)};         ((-2 / 3 : ℝ) + x2) * ↑x6 ≤ ∑ x8 ∈ x7, (x1 x8 - (2 : ℝ)) * (x1 (x6 - x8) - (2 : ℝ))) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨1 / 8, by norm_num, max N₁ N₂, ?_⟩
  intro n hn
  dsimp only
  have hcast : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by rw [Nat.cast_pow]; norm_num
  have key : ∀ (Wf : Finset ℕ) (m : ℕ),
      (∑ x ∈ Wf, ((if Nat.Prime x then Real.log (x : ℝ) else 0) - 2) *
          ((if Nat.Prime (m - x) then Real.log ((m - x : ℕ) : ℝ) else 0) - 2))
        = (∑ x ∈ Wf, (if Nat.Prime x then Real.log (x : ℝ) else 0) *
            (if Nat.Prime (m - x) then Real.log ((m - x : ℕ) : ℝ) else 0))
          - (∑ x ∈ Wf, (2 * (if Nat.Prime x then Real.log (x : ℝ) else 0) +
              2 * (if Nat.Prime (m - x) then Real.log ((m - x : ℕ) : ℝ) else 0) - 4)) := by
    intro Wf m
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hP := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hC := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [hcast]
  rw [key]
  linarith
