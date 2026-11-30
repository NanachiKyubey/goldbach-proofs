import Mathlib

-- child 1 zh: 对充分大的六次幂指标 n，在 T = 2n⁶ 处，素数幂有序表示数超过 2⌊√T⌋⌊log₂ T⌋。
-- child 1 en: At every sufficiently late target T = 2 n^6, the number of ordered prime power representations exceeds twice the integer square root times the binary logarithm of T.
-- child 2 zh: 对任意自然数 T，两端均为素数幂且至少一端不是素数的有序表示，至多有 2⌊√T⌋⌊log₂ T⌋ 个。
-- child 2 en: At any natural target T, at most twice its integer square root times its binary logarithm ordered prime power representations contain a composite summand.

theorem Conjectures.Cuts.Cut584ede169c1cf43f6e5d85b1
    (mass : by
      classical
      exact ∃ N : ℕ, ∀ n ≥ N, let T := 2 * n ^ 6
        2 * T.sqrt * Nat.log 2 T <
          ((Finset.range (T + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T - p))).card)
    (errorBound : by
      classical
      exact ∀ T : ℕ,
        ((Finset.range (T + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T - p) ∧
          ¬ (Nat.Prime p ∧ Nat.Prime (T - p)))).card ≤ 2 * T.sqrt * Nat.log 2 T) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card) := by
  classical
  obtain ⟨N, hN⟩ := mass
  refine ⟨N, ?_⟩
  intro n hn
  let T := 2 * n ^ 6
  change 0 < ((Finset.range (T + 1)).filter (fun p => Nat.Prime p ∧ Nat.Prime (T - p))).card
  by_contra h
  have incl : ((Finset.range (T + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T - p))) ⊆
      ((Finset.range (T + 1)).filter (fun p => IsPrimePow p ∧ IsPrimePow (T - p) ∧
        ¬ (Nat.Prime p ∧ Nat.Prime (T - p)))) := by
    intro p hp
    obtain ⟨hmem, hleft, hright⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hmem, hleft, hright, ?_⟩
    intro good
    exact h (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hmem, good⟩⟩)
  exact (not_lt_of_ge ((Finset.card_le_card incl).trans (errorBound T))) (hN n hn)
