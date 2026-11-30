import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

-- child 1 zh: 解析核心：偶数 x2 的每个合格指数 x5 都给出 x2 减 2 的 x5 次幂的一个哥德巴赫表示，且见证落在计数范围内。
-- child 1 en: Analytic core: for an even x2, every admissible exponent x5 yields a Goldbach
-- representation of x2 minus 2 to the x5 whose witness lies in the counted range.
-- child 2 zh: 上移非空：x2 至少为 16 时，存在合格指数 x5 给出 x2 加 2 减 2 的 x5 次幂的哥德巴赫表示。
-- child 2 en: The shifted set is nonempty: once x2 is at least 16 there is an admissible exponent x5
-- with a Goldbach representation of x2 plus 2 minus 2 to the x5.

theorem Conjectures.Cuts.Cutf0ec93ee564f9fac82560e73
    (h₁ : ∀ (x2 : ℕ), Even x2 → ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 → ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 → ∃ (x6 : ℕ), x6 ≤ x2 - (2 : ℕ) ^ x5 ∧ Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6))
    (h₂ : ∀ (x2 : ℕ), (16 : ℕ) ≤ x2 → ∃ (x5 : ℕ), (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ x5 ≤ x2 ∧ ∃ (x6 : ℕ), x6 ≤ x2 + (2 : ℕ) - (2 : ℕ) ^ x5 ∧ Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) := by
  refine ⟨16, ?_⟩
  intro x2 hx hev
  set G : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2} with hG
  set A : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card} with hA
  set B : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card} with hB
  have hAG : A ⊆ G := by
    intro y hy
    simp only [hA, Finset.mem_filter, Finset.mem_Icc] at hy
    simp only [hG, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
  have hGA : G ⊆ A := by
    intro y hy
    simp only [hG, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨x6, hle, hpr1, hpr2⟩ := h₁ x2 hev y hy.2.1 hy.2.2
    simp only [hA, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨hy.1, hy.2.1, hy.2.2, ?_⟩
    exact Finset.card_pos.mpr ⟨x6, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr1, hpr2⟩⟩
  have hcardA : A.card = G.card :=
    le_antisymm (Finset.card_le_card hAG) (Finset.card_le_card hGA)
  obtain ⟨y, hy1, hy2, hy3, x6, hle, hpr1, hpr2⟩ := h₂ x2 hx
  have hyB : y ∈ B := by
    simp only [hB, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hy3⟩, hy1, hy2, ?_⟩
    exact Finset.card_pos.mpr ⟨x6, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr1, hpr2⟩⟩
  have hcardB : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
  omega
