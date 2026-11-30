import Mathlib

-- child 1 zh: 短窗口 h ≤ n/2 时例外集在固定指数 1/2 下的幂节省上界
-- child 1 en: power saving bound with fixed exponent 1/2 for short windows
-- child 2 zh: 长窗口 n/2 < h 时例外集在固定指数 1/2 下的幂节省上界
-- child 2 en: power saving bound with fixed exponent 1/2 for long windows

theorem Conjectures.Cuts.Cut9383fe02d275ab83cb1294e7
    (h₁ : ∀ [d : DecidablePred (fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 1 → ∀ h : ℕ, n ≤ h ^ 2 → h ≤ n → h ≤ n / 2 →
        ((Finset.filter (fun m : ℕ => m % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m)
          (Finset.Icc n (n + h))).card : ℝ) ≤ (1 / 2 : ℝ) * (h : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 2))
    (h₂ : ∀ [d : DecidablePred (fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)],
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 1 → ∀ h : ℕ, n ≤ h ^ 2 → h ≤ n → n / 2 < h →
        ((Finset.filter (fun m : ℕ => m % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = m)
          (Finset.Icc n (n + h))).card : ℝ) ≤ (1 / 2 : ℝ) * (h : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 2)) :
    (have x1 : ℕ → Prop := fun (x1 : ℕ) => x1 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ (x2 : ℕ) (x3 : ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x2 + x3 = x1; ∀ [x2 : DecidablePred x1], ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → x5 % (2 : ℕ) = (1 : ℕ) → ∀ (x8 : ℕ), x5 ≤ x8 ^ (2 : ℕ) → x8 ≤ x5 → ↑(Finset.filter x1 (Finset.Icc x5 (x5 + x8))).card ≤ (1 / 2 : ℝ) * ↑x8 ^ ((1 : ℝ) - x3)) := by
  intro x1 d
  obtain ⟨N₁, H₁⟩ := @h₁ d
  obtain ⟨N₂, H₂⟩ := @h₂ d
  refine ⟨(1 : ℝ) / 2, by norm_num, by norm_num, max N₁ N₂, ?_⟩
  intro n hn hnodd h hsq hle
  have hn₁ : N₁ ≤ n := le_trans (Nat.le_max_left N₁ N₂) hn
  have hn₂ : N₂ ≤ n := le_trans (Nat.le_max_right N₁ N₂) hn
  by_cases hhalf : h ≤ n / 2
  · dsimp only [x1]
    simpa using H₁ n hn₁ hnodd h hsq hle hhalf
  · dsimp only [x1]
    simpa using H₂ n hn₂ hnodd h hsq hle (Nat.lt_of_not_le hhalf)
