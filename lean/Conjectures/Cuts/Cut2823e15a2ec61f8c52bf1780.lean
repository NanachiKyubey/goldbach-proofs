import Mathlib

theorem Conjectures.Cuts.Cut2823e15a2ec61f8c52bf1780
    (h1 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | x9 ≤ x6 / 2 ∧ x6 - x9 ∈ x3 x6}.card : ℝ) ≤ (23 / 100 : ℝ) * x4 x6)
    (h2 : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | x6 / 2 < x9 ∧ x6 - x9 ∈ x3 x6}.card : ℝ) ≤ (23 / 100 : ℝ) * x4 x6) :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | x6 - x9 ∈ x3 x6}.card : ℝ) ≤ (23 / 50 : ℝ) * x4 x6 := by
  -- A set covered by two halves has cardinality at most the sum of theirs,
  -- so 23/100 + 23/100 bounds the total by 23/50.
  have hsplit : ∀ (V : ℝ) (S A B : Finset ℕ), S ⊆ A ∪ B →
      (↑A.card : ℝ) ≤ (23 / 100 : ℝ) * V →
      (↑B.card : ℝ) ≤ (23 / 100 : ℝ) * V →
      (↑S.card : ℝ) ≤ (23 / 50 : ℝ) * V := by
    intro V S A B hsub ha hb
    have hle := Finset.card_le_card hsub
    have hu := Finset.card_union_le A B
    have hreal : (↑S.card : ℝ) ≤ (↑A.card : ℝ) + (↑B.card : ℝ) := by
      exact_mod_cast le_trans hle hu
    linarith
  obtain ⟨N1, hN1⟩ := h1
  obtain ⟨N2, hN2⟩ := h2
  refine ⟨max N1 N2, fun n hn he => ?_⟩
  have b1 := hN1 n (le_trans (le_max_left _ _) hn) he
  have b2 := hN2 n (le_trans (le_max_right _ _) hn) he
  refine hsplit _ _ _ _ ?_ b1 b2
  intro u hu
  rcases Finset.mem_filter.mp hu with ⟨hmem, hf⟩
  by_cases hP : u ≤ n / 2
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, hP, hf⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, Nat.lt_of_not_le hP, hf⟩)

/- L-goldbach-cut-9e510890f78b98c699cd88c9, module Conjectures.Cuts.Cut2823e15a2ec61f8c52bf1780.
   child 1 zh: 对每个充分大的偶数 n，中央窗内满足 u 和 n-u 各为两个均大于立方根截点的素数之积且 u 落在下半窗（u ≤ n/2）的 u 数目，至多为终筛体积的 23/100。
   child 1 en: For every sufficiently large even n, the count of central u with u and n-u each a product of two primes above the cube-root cutoff and u in the lower half of the window (u ≤ n/2) is at most 23/100 of the terminal sieve volume.
   child 2 zh: 对每个充分大的偶数 n，同一计数限制在上半窗（n/2 < u）时，至多为终筛体积的 23/100。
   child 2 en: The same count restricted to the upper half of the window (n/2 < u) is at most 23/100 of the terminal sieve volume.
   The map u ↦ n - u exchanges the two halves, so each child is the natural
   half of the 23/50 budget. The parent follows from card_le_card and
   card_union_le since 23/100 + 23/100 = 23/50. -/
