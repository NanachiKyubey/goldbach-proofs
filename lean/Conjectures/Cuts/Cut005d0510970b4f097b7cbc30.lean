import Mathlib

/- L-goldbach-cut-27305a17163572cfdaf1ad79, module Conjectures.Cuts.Cut005d0510970b4f097b7cbc30.
   child 1 zh: 对偶数目标，两个最小素因子都不超过指定平方根截断且第一个因子超过 n 的 2/5 次幂的配对，其贡献最终至多为终值的 189/1000。
   child 1 en: For even targets, the pairs whose two least prime factors are both at most the stated square-root cutoff and whose first factor exceeds the 2/5 power of n contribute eventually at most 189/1000 of the terminal volume.
   child 2 zh: 对偶数目标，两个最小素因子都不超过指定平方根截断且第二个因子超过 n 的 2/5 次幂的配对，其贡献最终至多为终值的 189/1000。
   child 2 en: For even targets, the pairs whose two least prime factors are both at most the stated square-root cutoff and whose second factor exceeds the 2/5 power of n contribute eventually at most 189/1000 of the terminal volume.
   The full disjunction is covered by the two children, so the parent follows from
   card_le_card, card_union_le and 189/1000 + 189/1000 = 189/500. -/

theorem Conjectures.Cuts.Cut005d0510970b4f097b7cbc30
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ x7 x9 < x12.minFac}.card : ℝ) ≤ (189 / 1000 : ℝ) * x4 x9)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ x7 x9 < (x9 - x12).minFac}.card : ℝ) ≤ (189 / 1000 : ℝ) * x4 x9) :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ x2 x4.sqrt with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ x3 x5 | x5 - x6 ∈ x3 x5}; have x6 : ℕ → ℕ := fun (x6 : ℕ) => ⌊Real.exp (Real.log (↑x6 : ℝ) / (2 : ℝ) - (2 : ℝ) * Real.log (↑x6 : ℝ) ^ (2 / 3 : ℝ))⌋₊; have x7 : ℕ → ℕ := fun (x7 : ℕ) => ⌊(↑x7 : ℝ) ^ (2 / 5 : ℝ)⌋₊; ∃ (x8 : ℕ), ∀ (x9 : ℕ), x8 ≤ x9 → Even x9 → (↑{x12 ∈ x5 x9 | x12.minFac ≤ x6 x9 ∧ (x9 - x12).minFac ≤ x6 x9 ∧ (x7 x9 < x12.minFac ∨ x7 x9 < (x9 - x12).minFac)}.card : ℝ) ≤ (189 / 500 : ℝ) * x4 x9 := by
  have hsplit : ∀ (E : Finset ℕ) (V : ℝ) (p q r s : ℕ → Prop)
      [DecidablePred p] [DecidablePred q] [DecidablePred r] [DecidablePred s],
      (↑(E.filter fun x => p x ∧ q x ∧ r x).card : ℝ) ≤ (189 / 1000 : ℝ) * V →
      (↑(E.filter fun x => p x ∧ q x ∧ s x).card : ℝ) ≤ (189 / 1000 : ℝ) * V →
      (↑(E.filter fun x => p x ∧ q x ∧ (r x ∨ s x)).card : ℝ) ≤ (189 / 500 : ℝ) * V := by
    intro E V p q r s _ _ _ _ hb1 hb2
    have hsub : E.filter (fun x => p x ∧ q x ∧ (r x ∨ s x)) ⊆
        E.filter (fun x => p x ∧ q x ∧ r x) ∪ E.filter (fun x => p x ∧ q x ∧ s x) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxE, hp, hq, hr | hs⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxE, hp, hq, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxE, hp, hq, hs⟩)
    have hcard : (↑(E.filter fun x => p x ∧ q x ∧ (r x ∨ s x)).card : ℝ) ≤
        (↑(E.filter fun x => p x ∧ q x ∧ r x).card : ℝ) +
          (↑(E.filter fun x => p x ∧ q x ∧ s x).card : ℝ) := by
      have hle := Finset.card_le_card hsub
      have hu := Finset.card_union_le (E.filter fun x => p x ∧ q x ∧ r x)
        (E.filter fun x => p x ∧ q x ∧ s x)
      exact_mod_cast le_trans hle hu
    linarith
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨max N₁ N₂, fun n hn he => ?_⟩
  have b1 := hN₁ n (le_trans (le_max_left _ _) hn) he
  have b2 := hN₂ n (le_trans (le_max_right _ _) hn) he
  exact hsplit _ _ _ _ _ _ b1 b2
