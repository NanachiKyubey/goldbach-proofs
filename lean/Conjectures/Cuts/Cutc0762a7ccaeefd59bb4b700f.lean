import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 严格短窗包含以 X 为起点的百分之一内壳，这是纯组合的包含关系。
-- child 1 en: The strict short window contains the one-percent inner shell based at X, a purely combinatorial inclusion.
-- child 2 zh: 该内壳内的孪生素数对数在无界尺度上至少为 c 乘 X 再除以 log X 的平方。
-- child 2 en: The twin-pair count inside that inner shell is at least c times X over squared log X on unbounded scales.

theorem Conjectures.Cuts.Cutc0762a7ccaeefd59bb4b700f
    (h₁ : ∀ (X n : ℕ), 1 ≤ X → X < n → 100 * n ≤ 101 * X →
      n ∈ Finset.range (2 * X + 1) ∧ X < n ∧ 50 * n < 51 * X)
    (h₂ : ∃ (c : ℝ), (0 : ℝ) < c ∧ ∀ (B : ℕ), ∃ (X : ℕ), B < X ∧ 100 ≤ X ∧
      c * (X : ℝ) / Real.log (X : ℝ) ^ (2 : ℕ) ≤
        ↑{x4 ∈ Finset.Ioc X (X + X / 100) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ (∀ (x2 : ℕ), (0 : ℤ) ≤ ↑x2) ∧ ∀ (x2 : ℕ), ∃ (x3 : ℕ), x2 < x3 ∧ x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x4 ∈ Finset.range ((2 : ℕ) * x3 + (1 : ℕ)) | x3 < x4 ∧ (50 : ℕ) * x4 < (51 : ℕ) * x3 ∧ Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card) := by
  obtain ⟨c, hc, hshell⟩ := h₂
  refine ⟨c, hc, fun n => ?_, ?_⟩
  · exact_mod_cast Nat.zero_le n
  · intro B
    obtain ⟨X, hBX, hX100, hbound⟩ := hshell B
    have hsub : {x4 ∈ Finset.Ioc X (X + X / 100) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))} ⊆
        {x4 ∈ Finset.range (2 * X + 1) | X < x4 ∧ 50 * x4 < 51 * X ∧
          Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))} := by
      intro n hn
      obtain ⟨hnIoc, hp, hp2⟩ := Finset.mem_filter.mp hn
      obtain ⟨hXn, hXn100⟩ := Finset.mem_Ioc.mp hnIoc
      have h100 : 100 * n ≤ 101 * X := by omega
      obtain ⟨hr, hXr, hW⟩ := h₁ X n (by omega) hXn h100
      exact Finset.mem_filter.mpr ⟨hr, hXr, hW, hp, hp2⟩
    have hcard : ({x4 ∈ Finset.Ioc X (X + X / 100) | Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card : ℝ)
        ≤ ↑{x4 ∈ Finset.range (2 * X + 1) | X < x4 ∧ 50 * x4 < 51 * X ∧
            Nat.Prime x4 ∧ Nat.Prime (x4 + (2 : ℕ))}.card := by
      exact_mod_cast Finset.card_le_card hsub
    refine ⟨X, hBX, ?_⟩
    linarith
