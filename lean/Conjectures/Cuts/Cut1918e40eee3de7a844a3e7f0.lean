import Mathlib

-- child 1 zh: 窗口长度是 3 的倍数时，模 6 余 4 且不能写成两素数和的数的个数有幂节省上界。
-- child 1 en: When the window length is a multiple of three, the count of numbers congruent to four modulo six that are not a sum of two primes has a power saving bound.
-- child 2 zh: 窗口长度不是 3 的倍数时的同一幂节省上界。
-- child 2 en: The same power saving bound when the window length is not a multiple of three.

theorem Conjectures.Cuts.Cut1918e40eee3de7a844a3e7f0
  (h₁ : by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → x7 % (3 : ℕ) = (0 : ℕ) → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3))
  (h₂ : by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → ¬(x7 % (3 : ℕ) = (0 : ℕ)) → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) :
  (by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∀ (x7 : ℕ), x5 ≤ x7 ^ (2 : ℕ) → x7 ≤ x5 → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x7))).card ≤ (1 / 2 : ℝ) * ↑x7 ^ ((1 : ℝ) - x3)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x2
  obtain ⟨d₁, hd₁, hd₁lt, N₁, h₁'⟩ := @h₁ x2
  obtain ⟨d₂, hd₂, hd₂lt, N₂, h₂'⟩ := @h₂ x2
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, lt_of_le_of_lt (min_le_left d₁ d₂) hd₁lt, max N₁ N₂, ?_⟩
  intro x5 hx5 x7 hsq hle
  rcases Nat.eq_zero_or_pos x7 with rfl | hx7
  · have hc : (0 : ℕ) % (3 : ℕ) = (0 : ℕ) := by omega
    have hb := h₁' x5 ((le_max_left N₁ N₂).trans hx5) 0 hsq hle hc
    simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 - d₁)), mul_zero] at hb
    simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith [min_le_left d₁ d₂, hd₁lt] : (0 : ℝ) < 1 - min d₁ d₂)), mul_zero]
    exact hb
  · by_cases hc : x7 % (3 : ℕ) = (0 : ℕ)
    · have hb := h₁' x5 ((le_max_left N₁ N₂).trans hx5) x7 hsq hle hc
      refine hb.trans ?_
      have hexp : (1 : ℝ) - d₁ ≤ 1 - min d₁ d₂ := by linarith [min_le_left d₁ d₂]
      have hbase : (1 : ℝ) ≤ ↑x7 := by exact_mod_cast (by omega : 1 ≤ x7)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · have hb := h₂' x5 ((le_max_right N₁ N₂).trans hx5) x7 hsq hle hc
      refine hb.trans ?_
      have hexp : (1 : ℝ) - d₂ ≤ 1 - min d₁ d₂ := by linarith [min_le_right d₁ d₂]
      have hbase : (1 : ℝ) ≤ ↑x7 := by exact_mod_cast (by omega : 1 ≤ x7)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
