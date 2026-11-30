import Mathlib

-- child 1 zh: 偶数上界时，无素数对的偶数计数有幂次节省。
-- child 1 en: For even upper bounds the count of even targets without a prime pair enjoys a power saving.
-- child 2 zh: 奇数上界时同样有幂次节省。
-- child 2 en: For odd upper bounds the same power saving holds.

theorem Conjectures.Cuts.Cut86aeb71ab6a8967e750f0942
    (h0 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (Even x3) → (↑{x5 ∈ Finset.Icc (4 : ℕ) x3 | Even x5 ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}.card = (0 : ℕ)}.card : ℝ) ≤ (↑x3 : ℝ) ^ ((1 : ℝ) - x1))
    (h2 : ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (Odd x3) → (↑{x5 ∈ Finset.Icc (4 : ℕ) x3 | Even x5 ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}.card = (0 : ℕ)}.card : ℝ) ≤ (↑x3 : ℝ) ^ ((1 : ℝ) - x1)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 → (↑{x5 ∈ Finset.Icc (4 : ℕ) x3 | Even x5 ∧ {x6 ∈ Finset.range (x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x5 - x6)}.card = (0 : ℕ)}.card : ℝ) ≤ (↑x3 : ℝ) ^ ((1 : ℝ) - x1)) := by
  obtain ⟨d0, hd0, hd1, N0, h0'⟩ := h0
  obtain ⟨d2, hd2, hd3, N2, h2'⟩ := h2
  have hdpos : (0:ℝ) < min d0 d2 := lt_min hd0 hd2
  have hdlt : min d0 d2 < 1 := lt_of_le_of_lt (min_le_left _ _) hd1
  have hle0 : min d0 d2 ≤ d0 := min_le_left _ _
  refine ⟨min d0 d2, hdpos, hdlt, max (max N0 N2) 4, ?_⟩
  intro x3 hx
  have hx0 : N0 ≤ x3 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : N2 ≤ x3 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x3 := le_trans (le_max_right _ _) hx
  have hbase : (1:ℝ) ≤ (x3:ℝ) := by
    have h1 : (1:ℕ) ≤ x3 := le_trans (by norm_num) hx4
    exact_mod_cast h1
  have hexp : (1:ℝ) - d0 ≤ 1 - min d0 d2 := by linarith
  have hmono : (x3:ℝ) ^ ((1:ℝ) - d0) ≤ (x3:ℝ) ^ ((1:ℝ) - min d0 d2) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hmono2 : (x3:ℝ) ^ ((1:ℝ) - d2) ≤ (x3:ℝ) ^ ((1:ℝ) - min d0 d2) := by
    apply Real.rpow_le_rpow_of_exponent_le hbase
    have : min d0 d2 ≤ d2 := min_le_right _ _
    linarith
  rcases Nat.even_or_odd x3 with hev | hodd
  · exact le_trans (h0' x3 hx0 hev) hmono
  · exact le_trans (h2' x3 hx2 hodd) hmono2
