import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Cute6cd4e2560af0337ef5eeded :
    (∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (T : ℕ), 0 < C ∧ ∀ k : ℕ, T ≤ (2 : ℕ) ^ k →
      let d : ℕ := 2 ^ k
      let E := fun t : ℕ => (((Finset.range (t + 1)).filter fun n =>
        4 ≤ n ∧ Even n ∧ ¬∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)).card : ℝ)
      E (3 * d) - E (2 * d) ≤ C * (d : ℝ) ^ ((4 / 7 : ℝ) + ε)) →
    (∀ ε : ℝ, 0 < ε → ∃ (C : ℝ) (T : ℕ), 0 < C ∧ ∀ k : ℕ, T ≤ (2 : ℕ) ^ k →
      let d : ℕ := 2 ^ k
      let E := fun t : ℕ => (((Finset.range (t + 1)).filter fun n =>
        4 ≤ n ∧ Even n ∧ ¬∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)).card : ℝ)
      E (4 * d) - E (3 * d) ≤ C * (d : ℝ) ^ ((4 / 7 : ℝ) + ε)) →
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) ((3 : ℕ) * x5 / (4 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
  intro firstHalf secondHalf ε hε
  obtain ⟨C, T, hC, first⟩ := firstHalf ε hε
  obtain ⟨D, V, hD, second⟩ := secondHalf ε hε
  let F := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬∃ p ∈ Finset.range (n + 1), Nat.Prime p ∧ Nat.Prime (n - p)
  let P := fun t : ℕ => (Finset.range (t + 1)).filter F
  let E := fun t : ℕ => ((P t).card : ℝ)
  let s := (4 / 7 : ℝ) + ε
  have hs : 0 ≤ s := by dsimp [s]; linarith only [hε]
  have monoE {a b : ℕ} (hab : a ≤ b) : E a ≤ E b := by
    have sub : P a ⊆ P b := by
      intro n hn
      simp only [P, Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨hn, hf⟩ := hn
      exact ⟨by omega, hf⟩
    change ((P a).card : ℝ) ≤ ((P b).card : ℝ)
    exact_mod_cast Finset.card_le_card sub
  have window (l u : ℕ) (hlu : l ≤ u) :
      (((Finset.Icc (l + 1) u).filter F).card : ℝ) = E u - E l := by
    let W := (Finset.Icc (l + 1) u).filter F
    have apart : Disjoint (P l) W := by
      refine Finset.disjoint_left.mpr ?_
      intro n hn hw
      simp only [P, Finset.mem_filter, Finset.mem_range] at hn
      simp only [W, Finset.mem_filter, Finset.mem_Icc] at hw
      omega
    have part : P l ∪ W = P u := by
      ext n
      simp only [P, W, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro (⟨hn, hf⟩ | ⟨⟨_, hn⟩, hf⟩)
        · exact ⟨by omega, hf⟩
        · exact ⟨by omega, hf⟩
      · rintro ⟨hu, hf⟩
        by_cases h : n ≤ l
        · exact Or.inl ⟨by omega, hf⟩
        · exact Or.inr ⟨⟨by omega, by omega⟩, hf⟩
    have count : (P u).card = (P l).card + W.card := by
      rw [← part, Finset.card_union_of_disjoint apart]
    have realCount : ((P u).card : ℝ) = ((P l).card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast count
    change (W.card : ℝ) = ((P u).card : ℝ) - ((P l).card : ℝ)
    linarith only [realCount]
  refine ⟨C + D + C, 8 * (max T V + 1), by linarith only [hC, hD], ?_⟩
  intro N hN
  let k := Nat.log 2 (N / 4)
  let d : ℕ := 2 ^ k
  have hp : N / 4 ≠ 0 := by omega
  have low : d ≤ N / 4 := Nat.pow_log_le_self 2 hp
  have dbl : (2 : ℕ) ^ (k + 1) = 2 * d := (pow_succ (2 : ℕ) k).trans (Nat.mul_comm _ _)
  have high : N / 4 < 2 * d := by
    rw [← dbl]
    exact Nat.lt_pow_succ_log_self (by decide) (N / 4)
  have hT : max T V ≤ d := by omega
  have ht : T ≤ d := (le_max_left T V).trans hT
  have hv : V ≤ d := (le_max_right T V).trans hT
  have ht' : T ≤ (2 : ℕ) ^ (k + 1) := by rw [dbl]; omega
  have a : E (3 * d) - E (2 * d) ≤ C * (d : ℝ) ^ s := first k ht
  have b : E (4 * d) - E (3 * d) ≤ D * (d : ℝ) ^ s := second k hv
  have c : E (6 * d) - E (4 * d) ≤ C * ((2 * d : ℕ) : ℝ) ^ s := by
    have jump : E (3 * (2 : ℕ) ^ (k + 1)) - E (2 * (2 : ℕ) ^ (k + 1)) ≤
        C * (((2 : ℕ) ^ (k + 1) : ℕ) : ℝ) ^ s := first (k + 1) ht'
    rw [dbl] at jump
    simpa only [← Nat.mul_assoc] using jump
  have xlo := monoE (show 2 * d ≤ N / 2 by omega)
  have xhi := monoE (show 3 * N / 4 ≤ 6 * d by omega)
  have powBound (t : ℕ) (htN : t ≤ N) : (t : ℝ) ^ s ≤ (N : ℝ) ^ s :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast htN) hs
  have p := powBound d (by omega)
  have q := powBound (2 * d) (by omega)
  have h₁ := a.trans (mul_le_mul_of_nonneg_left p hC.le)
  have h₂ := b.trans (mul_le_mul_of_nonneg_left p hD.le)
  have h₃ := c.trans (mul_le_mul_of_nonneg_left q hC.le)
  change (((Finset.Icc (N / 2 + 1) (3 * N / 4)).filter F).card : ℝ) ≤ (C + D + C) * (N : ℝ) ^ s
  rw [window (N / 2) (3 * N / 4) (by omega)]
  simp only [add_mul]
  linarith only [xlo, xhi, h₁, h₂, h₃]
