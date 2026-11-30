import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

-- child 1 zh: 解析核心：偶数 x2 的每个合格指数 x5 都给出 x2 减 2 的 x5 次幂的一个平衡哥德巴赫表示。
-- child 1 en: Analytic core: for an even x2, every admissible exponent x5 yields a balanced Goldbach
-- representation of x2 minus 2 to the x5.
-- child 2 zh: 指数集非空：x2 至少为 4 时，存在指数 x5 落在 [1, x2] 内且 2 的 2 x5 次幂不超过 x2。
-- child 2 en: The exponent set is nonempty: once x2 is at least 4 there is an exponent x5 in [1, x2]
-- with 2 to the 2 x5 at most x2.

theorem Conjectures.Cuts.Cut7d627e3b5bebe393099f3e18
    (h₁ : ∀ (x2 : ℕ), Even x2 → ∀ (x5 : ℕ), (1 : ℕ) ≤ x5 → ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 → ∃ (x6 : ℕ), Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6)))
    (h₂ : ∀ (x2 : ℕ), (4 : ℕ) ≤ x2 → ∃ (x5 : ℕ), (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ x5 ≤ x2) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)}.card < {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) := by
  refine ⟨4, ?_⟩
  intro x2 hx hev
  set G : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2} with hG
  set B : Finset ℕ := {x5 ∈ Finset.Icc (1 : ℕ) x2 | (1 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6) ∧ x6 + (x2 - (2 : ℕ) ^ x5 - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ x5 - x6))}.card = (0 : ℕ)} with hB
  have hsub : B ⊆ G := by
    intro y hy
    simp only [hB, hG, Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := h₂ x2 hx
  have hyG : y ∈ G := by
    simp only [hG, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hy1, hy3⟩, hy1, hy2⟩
  have hyB : y ∉ B := by
    intro hy
    simp only [hB, Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨x6, hpr1, hpr2, hb1, hb2⟩ := h₁ x2 hev y hy1 hy2
    have hle : x6 ≤ x2 := by
      have htwo : 2 ≤ x2 - (2 : ℕ) ^ y - x6 := Nat.Prime.two_le hpr2
      generalize (2 : ℕ) ^ y = p at htwo
      omega
    have hmem : x6 ∈ Finset.range (x2 + (1 : ℕ)) := Finset.mem_range.mpr (by omega)
    have hpos : 0 < {x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ y - x6) ∧ x6 + (x2 - (2 : ℕ) ^ y - x6) ≤ (3 : ℕ) * x6 ∧ (3 : ℕ) * x6 ≤ (2 : ℕ) * (x6 + (x2 - (2 : ℕ) ^ y - x6))}.card :=
      Finset.card_pos.mpr ⟨x6, Finset.mem_filter.mpr ⟨hmem, hpr1, hpr2, hb1, hb2⟩⟩
    omega
  have hne : B ≠ G := by
    intro hEq
    rw [hEq] at hyB
    exact hyB hyG
  exact Finset.card_lt_card ⟨hsub, fun hGB => hne (Finset.Subset.antisymm hsub hGB)⟩
