import Mathlib

-- child 1 zh: 仅保留两端皆为素数的带权对，控制平方模位移与素模平均之差。
-- child 1 en: Bound the signed correlation difference restricted to pairs of primes.
-- child 2 zh: 在平方模正位移上，控制至少一端为真素数幂的带权对的总贡献。
-- child 2 en: Bound the total square-modulus shifted mass with at least one proper prime power.

theorem Conjectures.Cuts.Cutb728219003cf2b499093d05b
    (primePairs :
      let S := fun (w : ℕ → ℕ → ℝ) (M d : ℕ) =>
        ∑ k ∈ Finset.Icc 1 ((M - 1) / d), ∑ m ∈ Finset.range (M - d * k), w m (m + d * k)
      let product := fun m n : ℕ => ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
      let main := fun m n : ℕ => if Nat.Prime m ∧ Nat.Prime n then product m n else 0
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N p : ℕ, T ≤ N → 2 ≤ N → Nat.Prime p →
        (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 → ∀ M ≤ N,
          S main M (p ^ 2) - S main M p / p ≤ (N : ℝ) ^ (1 + ε) / 2)
    (primePowers :
      let S := fun (w : ℕ → ℕ → ℝ) (M d : ℕ) =>
        ∑ k ∈ Finset.Icc 1 ((M - 1) / d), ∑ m ∈ Finset.range (M - d * k), w m (m + d * k)
      let product := fun m n : ℕ => ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
      let remn := fun m n : ℕ => if Nat.Prime m ∧ Nat.Prime n then 0 else product m n
      ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N p : ℕ, T ≤ N → 2 ≤ N → Nat.Prime p →
        (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 → ∀ M ≤ N,
          S remn M (p ^ 2) ≤ (N : ℝ) ^ (1 + ε) / 2) : (have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → (2 : ℕ) ≤ x5 → Nat.Prime x6 → (x6 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x5 → x5 ≤ (4 : ℕ) * (x6 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x12 ≤ x5, x1 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x12 (x6 ^ (2 : ℕ)) - x1 (fun (x14 : ℕ) => ArithmeticFunction.vonMangoldt x14) x12 x6 / ↑x6 ≤ ↑x5 ^ ((1 : ℝ) + x2)) := by
  classical
  let S := fun (w : ℕ → ℕ → ℝ) (M d : ℕ) =>
        ∑ k ∈ Finset.Icc 1 ((M - 1) / d), ∑ m ∈ Finset.range (M - d * k), w m (m + d * k)
  let product := fun m n : ℕ => ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt n
  let main := fun m n : ℕ => if Nat.Prime m ∧ Nat.Prime n then product m n else 0
  let remn := fun m n : ℕ => if Nat.Prime m ∧ Nat.Prime n then 0 else product m n
  change ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N p : ℕ, T ≤ N → 2 ≤ N → Nat.Prime p →
        (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 → ∀ M ≤ N, S main M (p ^ 2) - S main M p / p ≤ (N : ℝ) ^ (1 + ε) / 2 at primePairs
  change ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N p : ℕ, T ≤ N → 2 ≤ N → Nat.Prime p →
        (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 → ∀ M ≤ N, S remn M (p ^ 2) ≤ (N : ℝ) ^ (1 + ε) / 2 at primePowers
  change ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ N p : ℕ, T ≤ N → 2 ≤ N → Nat.Prime p →
        (p ^ 2) ^ 2 ≤ N → N ≤ 4 * (p ^ 2) ^ 2 → ∀ M ≤ N,
    S product M (p ^ 2) - S product M p / p ≤ (N : ℝ) ^ (1 + ε)
  have split (M d : ℕ) : S product M d = S main M d + S remn M d := by
    unfold S
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : Nat.Prime m ∧ Nat.Prime (m + d * k) <;> simp [main, remn, h]
  have positiveRemainder (M d : ℕ) : 0 ≤ S remn M d := by
    apply Finset.sum_nonneg
    intro k hk
    apply Finset.sum_nonneg
    intro m hm
    dsimp [remn]
    split
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  intro ε hε
  obtain ⟨T₁, h₁⟩ := primePairs ε hε
  obtain ⟨T₂, h₂⟩ := primePowers ε hε
  refine ⟨max T₁ T₂, ?_⟩
  intro N p hT hN hp hlo hhi M hM
  have a := h₁ N p (le_trans (le_max_left _ _) hT) hN hp hlo hhi M hM
  have b := h₂ N p (le_trans (le_max_right _ _) hT) hN hp hlo hhi M hM
  have c : 0 ≤ S remn M p / (p : ℝ) := div_nonneg (positiveRemainder M p) (Nat.cast_nonneg p)
  rw [split M (p ^ 2), split M p, add_div]
  linarith
