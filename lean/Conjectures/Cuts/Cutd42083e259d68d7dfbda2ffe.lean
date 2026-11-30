import Mathlib

-- child 1 zh: 分子在前半的情形：对每个素分母 p 选定的分子满足 2a(p) ≤ p 时，振幅 |S(a(p)/p)| 落在 (N^(17/24), N^(3/4)] 的分母个数最终至多 N^(5/12+δ)。
-- child 1 en: Numerators in the lower half: among the prime denominators whose chosen numerator satisfies 2a(p) ≤ p, the number with amplitude |S(a(p)/p)| in (N^(17/24), N^(3/4)] is eventually at most N^(5/12+δ).
-- child 2 zh: 分子在后半的情形：2a(p) > p 的分母上的同一计数界。由共轭对称 |S(a/p)| = |S((p−a)/p)|，这一段可以化归到前半的情形。
-- child 2 en: Numerators in the upper half: the same count bound for denominators with 2a(p) > p. By the conjugation symmetry |S(a/p)| = |S((p−a)/p)| this case reduces to the lower half.

theorem Conjectures.Cuts.Cutd42083e259d68d7dfbda2ffe
    (h₁ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x8 : ℕ → ℕ),               (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →                 have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;                 (↑{x12 ∈ x10 | (2 : ℕ) * x8 x12 ≤ x12 ∧ (↑x5 : ℝ) ^ (17 / 24 : ℝ) < x11 x12 ∧ x11 x12 ≤ (↑x5 : ℝ) ^ (3 / 4 : ℝ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((5 / 12 : ℝ) + x2))
    (h₂ : have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x8 : ℕ → ℕ),               (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →                 have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;                 (↑{x12 ∈ x10 | ¬(2 : ℕ) * x8 x12 ≤ x12 ∧ (↑x5 : ℝ) ^ (17 / 24 : ℝ) < x11 x12 ∧ x11 x12 ≤ (↑x5 : ℝ) ^ (3 / 4 : ℝ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((5 / 12 : ℝ) + x2)) :
    (have x1 : ℕ → ℝ → ℂ := fun (x1 : ℕ) (x2 : ℝ) => ∑ x3 ∈ Finset.range x1, (↑((ArithmeticFunction.vonMangoldt : ℕ → ℝ) x3) : ℂ) * Complex.exp ((↑((2 : ℝ) * Real.pi * (↑x3 : ℝ) * x2) : ℂ) * Complex.I); ∀ (x2 : ℝ),   (0 : ℝ) < x2 →     ∃ (x4 : ℕ),       ∀ (x5 : ℕ),         x4 ≤ x5 →           (2 : ℕ) ≤ x5 →             ∀ (x8 : ℕ → ℕ),               (∀ (x9 : ℕ), Nat.Prime x9 → x8 x9 < x9 ∧ (x8 x9).Coprime x9) →                 have x10 : Finset ℕ := {x10 ∈ Finset.Icc (2 : ℕ) x5.sqrt | Nat.Prime x10 ∧ x5 ≤ (4 : ℕ) * x10 ^ (2 : ℕ)};                 have x11 : ℕ → ℝ := fun (x11 : ℕ) => ‖x1 x5 ((↑(x8 x11) : ℝ) / (↑x11 : ℝ))‖;                 (↑{x12 ∈ x10 | (↑x5 : ℝ) ^ (17 / 24 : ℝ) < x11 x12 ∧ x11 x12 ≤ (↑x5 : ℝ) ^ (3 / 4 : ℝ)}.card : ℝ) ≤ (↑x5 : ℝ) ^ ((5 / 12 : ℝ) + x2)) := by
  dsimp only at h₁ h₂ ⊢
  intro δ hδ
  obtain ⟨N₁, k₁⟩ := h₁ (δ / 2) (by positivity)
  obtain ⟨N₂, k₂⟩ := h₂ (δ / 2) (by positivity)
  refine ⟨max (max N₁ N₂) (max 1 ⌈(4 : ℝ) ^ (1 / δ)⌉₊), fun N hN hN2 a ha => ?_⟩
  have hNN : max N₁ N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hNc : max 1 ⌈(4 : ℝ) ^ (1 / δ)⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hNc
  have hN4 : (4 : ℝ) ^ (1 / δ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hNc)
  have b₁ := k₁ N (le_trans (le_max_left _ _) hNN) hN2 a ha
  have b₂ := k₂ N (le_trans (le_max_right _ _) hNN) hN2 a ha
  refine le_trans ?_ (le_trans (add_le_add b₁ b₂) ?_)
  · norm_cast
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [Finset.mem_union]
    by_cases hs : (2 : ℕ) * a q ≤ q
    · exact Or.inl (Finset.mem_filter.2 ⟨hq.1, hs, hq.2⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hq.1, hs, hq.2⟩)
  · have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_pos hN1
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
      have hq : ((4 : ℝ) ^ (1 / δ)) ^ (δ / 2) = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        have : 1 / δ * (δ / 2) = (1 / 2 : ℝ) := by field_simp
        rw [this, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc (2 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ (δ / 2) := hq.symm
        _ ≤ (N : ℝ) ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hN4 (by positivity)
    have hsplit : (N : ℝ) ^ ((5 / 12 : ℝ) + δ)
        = (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2) := by
      rw [← Real.rpow_add hN0]
      congr 1
      ring
    have hpos : 0 ≤ (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2) := Real.rpow_nonneg hN0.le _
    rw [hsplit]
    calc (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2) + (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2)
        = 2 * (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2) := by ring
      _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ ((5 / 12 : ℝ) + δ / 2) := mul_le_mul_of_nonneg_right h2 hpos
