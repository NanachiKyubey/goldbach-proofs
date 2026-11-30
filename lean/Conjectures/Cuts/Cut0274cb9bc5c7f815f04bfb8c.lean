import Mathlib

-- child 1 zh: 窗口起点为偶数时，模 6 余 4、不能写成两素数和、也不能写成两个陈素数之和的数的个数有幂节省上界。
-- child 1 en: When the window start is even, the count of numbers congruent to four modulo six that are neither a sum of two primes nor a sum of two Chen primes has a power saving bound.
-- child 2 zh: 窗口起点为奇数时的同一幂节省上界。
-- child 2 en: The same power saving bound when the window start is odd.

theorem Conjectures.Cuts.Cut0274cb9bc5c7f815f04bfb8c
  (h₁ : by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ (∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = x2) ∧ ¬∃ (x3 : ℕ) (x4 : ℕ), x1 x3 ∧ x1 x4 ∧ x3 + x4 = x2; ∀ [x3 : DecidablePred x2], ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 % (2 : ℕ) = (0 : ℕ) → ∀ (x8 : ℕ), x6 ≤ x8 ^ (2 : ℕ) → x8 ≤ x6 → ↑(Finset.filter x2 (Finset.Icc x6 (x6 + x8))).card ≤ (1 / 2 : ℝ) * ↑x8 ^ ((1 : ℝ) - x4))
  (h₂ : by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ (∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = x2) ∧ ¬∃ (x3 : ℕ) (x4 : ℕ), x1 x3 ∧ x1 x4 ∧ x3 + x4 = x2; ∀ [x3 : DecidablePred x2], ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 % (2 : ℕ) = (1 : ℕ) → ∀ (x8 : ℕ), x6 ≤ x8 ^ (2 : ℕ) → x8 ≤ x6 → ↑(Finset.filter x2 (Finset.Icc x6 (x6 + x8))).card ≤ (1 / 2 : ℝ) * ↑x8 ^ ((1 : ℝ) - x4)) :
  (by
    classical
    exact have x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Prop := fun (x2 : ℕ) => x2 % (6 : ℕ) = (4 : ℕ) ∧ (∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 + x4 = x2) ∧ ¬∃ (x3 : ℕ) (x4 : ℕ), x1 x3 ∧ x1 x4 ∧ x3 + x4 = x2; ∀ [x3 : DecidablePred x2], ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ∀ (x8 : ℕ), x6 ≤ x8 ^ (2 : ℕ) → x8 ≤ x6 → ↑(Finset.filter x2 (Finset.Icc x6 (x6 + x8))).card ≤ (1 / 2 : ℝ) * ↑x8 ^ ((1 : ℝ) - x4)) := by
  classical
  dsimp only at h₁ h₂ ⊢
  intro x3
  obtain ⟨d₁, hd₁, hd₁lt, N₁, h₁'⟩ := @h₁ x3
  obtain ⟨d₂, hd₂, hd₂lt, N₂, h₂'⟩ := @h₂ x3
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, lt_of_le_of_lt (min_le_left d₁ d₂) hd₁lt, max N₁ N₂, ?_⟩
  intro x6 hx6 x8 hsq hle
  by_cases hc : x6 % (2 : ℕ) = (0 : ℕ)
  · rcases Nat.eq_zero_or_pos x8 with rfl | hx8
    · have hb := h₁' x6 ((le_max_left N₁ N₂).trans hx6) hc 0 hsq hle
      simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 - d₁)), mul_zero] at hb
      simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith [min_le_left d₁ d₂, hd₁lt] : (0 : ℝ) < 1 - min d₁ d₂)), mul_zero]
      exact hb
    · have hb := h₁' x6 ((le_max_left N₁ N₂).trans hx6) hc x8 hsq hle
      refine hb.trans ?_
      have hexp : (1 : ℝ) - d₁ ≤ 1 - min d₁ d₂ := by linarith [min_le_left d₁ d₂]
      have hbase : (1 : ℝ) ≤ ↑x8 := by exact_mod_cast (by omega : 1 ≤ x8)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
  · have hc' : x6 % (2 : ℕ) = (1 : ℕ) := by omega
    rcases Nat.eq_zero_or_pos x8 with rfl | hx8
    · have hb := h₂' x6 ((le_max_right N₁ N₂).trans hx6) hc' 0 hsq hle
      simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith : (0 : ℝ) < 1 - d₂)), mul_zero] at hb
      simp only [Nat.cast_zero, Real.zero_rpow (ne_of_gt (by linarith [min_le_left d₁ d₂, hd₁lt] : (0 : ℝ) < 1 - min d₁ d₂)), mul_zero]
      exact hb
    · have hb := h₂' x6 ((le_max_right N₁ N₂).trans hx6) hc' x8 hsq hle
      refine hb.trans ?_
      have hexp : (1 : ℝ) - d₂ ≤ 1 - min d₁ d₂ := by linarith [min_le_right d₁ d₂]
      have hbase : (1 : ℝ) ≤ ↑x8 := by exact_mod_cast (by omega : 1 ≤ x8)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase hexp)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
