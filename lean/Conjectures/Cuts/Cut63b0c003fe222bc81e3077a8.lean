import Mathlib

open scoped Classical

-- child 1 zh: 两个二的幂移位同时为素数幂的整数在倍长区间上具有一致的下界。
-- child 1 en: Simultaneous prime powers at the two power-of-two shifts have a uniform lower bound on dyadic intervals.
-- child 2 zh: 倍长区间中单个自然数移位后为非素数的素数幂的个数一致地为 o(X / log² X)。
-- child 2 en: On dyadic intervals the count of nonprime prime powers after one natural-number shift is uniformly o(X / log² X).

theorem Conjectures.Cuts.Cut63b0c003fe222bc81e3077a8
    (h₁ : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X ≥ N,
      ∀ a ∈ Finset.Icc 1 (Nat.log 2 X / 2 / 2),
      ∀ b ∈ Finset.Icc (Nat.log 2 X / 2 / 2 + 1) (Nat.log 2 X / 2),
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        ((Finset.Ico X (2 * X)).filter fun n =>
          IsPrimePow (n - 2 ^ a) ∧ IsPrimePow (n - 2 ^ b)).card)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X ≥ N, ∀ s : ℕ,
      (((Finset.Ico X (2 * X)).filter fun n =>
        IsPrimePow (n - s) ∧ ¬ Nat.Prime (n - s)).card : ℝ) ≤
          ε * (X : ℝ) / Real.log (X : ℝ) ^ 2) : (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ x2, ∀ x5 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x7 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x9 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x9 - (2 : ℕ) ^ x5) ∧ Nat.Prime (x9 - (2 : ℕ) ^ x7)}.card) := by

  obtain ⟨c, hc, N, hlower⟩ := h₁
  obtain ⟨M, herr⟩ := h₂ (c / 4) (by positivity)
  refine ⟨c / 2, by positivity, max N M, ?_⟩
  intro X hX a ha b hb
  let interval := Finset.Ico X (2 * X)
  let powers := interval.filter fun n => IsPrimePow (n - 2 ^ a) ∧ IsPrimePow (n - 2 ^ b)
  let primes := interval.filter fun n => Nat.Prime (n - 2 ^ a) ∧ Nat.Prime (n - 2 ^ b)
  let bad (s : ℕ) := interval.filter fun n => IsPrimePow (n - s) ∧ ¬ Nat.Prime (n - s)
  have hsubset : powers ⊆ (primes ∪ bad (2 ^ a)) ∪ bad (2 ^ b) := by
    intro n hn
    obtain ⟨hnInt, hna, hnb⟩ := Finset.mem_filter.mp hn
    by_cases hpa : Nat.Prime (n - 2 ^ a)
    · by_cases hpb : Nat.Prime (n - 2 ^ b)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnInt, hpa, hpb⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnInt, hnb, hpb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnInt, hna, hpa⟩))
  have hcard : powers.card ≤ primes.card + (bad (2 ^ a)).card + (bad (2 ^ b)).card :=
    (Finset.card_le_card hsubset).trans <|
      (Finset.card_union_le _ _).trans <|
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hcover : (powers.card : ℝ) ≤ (primes.card : ℝ) +
      ((bad (2 ^ a)).card : ℝ) + ((bad (2 ^ b)).card : ℝ) := by exact_mod_cast hcard
  have hmain : c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ (powers.card : ℝ) :=
    hlower X ((le_max_left N M).trans hX) a ha b hb
  have hMa := herr X ((le_max_right N M).trans hX) (2 ^ a)
  have hMb := herr X ((le_max_right N M).trans hX) (2 ^ b)
  change ((bad (2 ^ a)).card : ℝ) ≤ c / 4 * (X : ℝ) / Real.log (X : ℝ) ^ 2 at hMa
  change ((bad (2 ^ b)).card : ℝ) ≤ c / 4 * (X : ℝ) / Real.log (X : ℝ) ^ 2 at hMb
  change c / 2 * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ (primes.card : ℝ)
  calc
    _ = c * (X : ℝ) / Real.log (X : ℝ) ^ 2 -
          c / 4 * (X : ℝ) / Real.log (X : ℝ) ^ 2 -
          c / 4 * (X : ℝ) / Real.log (X : ℝ) ^ 2 := by ring
    _ ≤ _ := by linarith only [hmain, hcover, hMa, hMb]
