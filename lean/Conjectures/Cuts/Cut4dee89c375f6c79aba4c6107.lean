import Mathlib

-- child 1 zh: 小 cofactor 区间的误差和具有任意对数幂节省。
-- child 1 en: The error sum for small cofactors has arbitrary logarithmic saving.
-- child 2 zh: 大 cofactor 区间的误差和具有任意对数幂节省。
-- child 2 en: The error sum for large cofactors has arbitrary logarithmic saving.
theorem Conjectures.Cuts.Cut4dee89c375f6c79aba4c6107
    (h₁ : (let collarMaxError : ℕ → ℕ → NNReal := fun X q =>
      (Finset.range q).sup fun a =>
        if Nat.Coprime a q then
          NNReal.mk
            |∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
              (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)|
            (abs_nonneg
              (∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
                (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)))
        else 0
      let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta X =>
        let root := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
        let lower := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ beta⌋₊
        ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
          Nat.Prime z.2 ∧ X < z.2 ^ 4 ∧ z.1 ^ 4 ≤ X ∧
            lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
      ∀ (alpha beta : ℝ), 0 < alpha → 0 < beta →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (∑ z ∈ (collarPairs beta X).filter
          (fun z => z.1 ≤ Nat.sqrt (Nat.sqrt X)),
          (collarMaxError X (z.1 * z.2) : ℝ)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ alpha))
    (h₂ : (let collarMaxError : ℕ → ℕ → NNReal := fun X q =>
      (Finset.range q).sup fun a =>
        if Nat.Coprime a q then
          NNReal.mk
            |∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
              (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)|
            (abs_nonneg
              (∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
                (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)))
        else 0
      let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta X =>
        let root := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
        let lower := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ beta⌋₊
        ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
          Nat.Prime z.2 ∧ X < z.2 ^ 4 ∧ z.1 ^ 4 ≤ X ∧
            lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
      ∀ (alpha beta : ℝ), 0 < alpha → 0 < beta →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (∑ z ∈ (collarPairs beta X).filter
          (fun z => ¬ z.1 ≤ Nat.sqrt (Nat.sqrt X)),
          (collarMaxError X (z.1 * z.2) : ℝ)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ alpha)) :
    (∀ (x1 x2 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x2 →
      ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ),
        ∀ x7 ≥ x6,
          have x9 : ℕ → NNReal := fun q =>
            (Finset.range q).sup fun a =>
              if a.Coprime q then
                NNReal.mk
                  |∑ k ∈ Finset.Ioc (0 : ℕ) x7 with k % q = a,
                    (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
                      (↑x7 : ℝ) / (↑q.totient : ℝ)|
                  (abs_nonneg
                    (∑ k ∈ Finset.Ioc (0 : ℕ) x7 with k % q = a,
                      (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k -
                        (↑x7 : ℝ) / (↑q.totient : ℝ)))
              else 0
          have x10 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ)⌋₊
          have x11 : ℕ := ⌊(↑x7 : ℝ) ^ (1 / 2 : ℝ) / Real.log (↑x7 : ℝ) ^ x2⌋₊
          ∑ z ∈ (Finset.Icc (1 : ℕ) x10).product (Finset.Icc (1 : ℕ) x10) with
            Nat.Prime z.2 ∧ x7 < z.2 ^ 4 ∧ z.1 ^ 4 ≤ x7 ∧
              x11 < z.1 * z.2 ∧ z.1 * z.2 ≤ x10,
            (↑(x9 (z.1 * z.2)) : ℝ) ≤
              x5 * (↑x7 : ℝ) / Real.log (↑x7 : ℝ) ^ x1) := by
  intro x1 x2 hx1 hx2
  classical
  let collarMaxError : ℕ → ℕ → NNReal := fun X q =>
    (Finset.range q).sup fun a =>
      if Nat.Coprime a q then
        NNReal.mk
          |∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
            (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)|
          (abs_nonneg
            (∑ k ∈ Finset.Ioc (0 : ℕ) X with k % q = a,
              (ArithmeticFunction.vonMangoldt : ℕ → ℝ) k - (X : ℝ) / (q.totient : ℝ)))
      else 0
  let collarPairs : ℝ → ℕ → Finset (ℕ × ℕ) := fun beta X =>
    let root := ⌊(X : ℝ) ^ (1 / 2 : ℝ)⌋₊
    let lower := ⌊(X : ℝ) ^ (1 / 2 : ℝ) / Real.log (X : ℝ) ^ beta⌋₊
    ((Finset.Icc 1 root).product (Finset.Icc 1 root)).filter fun z =>
      Nat.Prime z.2 ∧ X < z.2 ^ 4 ∧ z.1 ^ 4 ≤ X ∧
        lower < z.1 * z.2 ∧ z.1 * z.2 ≤ root
  obtain ⟨C₁, hC₁, X₁, h₁bound⟩ := h₁ x1 x2 hx1 hx2
  obtain ⟨C₂, hC₂, X₂, h₂bound⟩ := h₂ x1 x2 hx1 hx2
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max X₁ X₂, ?_⟩
  intro X hX
  have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hs := h₁bound X hX₁
  have hl := h₂bound X hX₂
  change
    (∑ z ∈ collarPairs x2 X,
      (collarMaxError X (z.1 * z.2) : ℝ)) ≤
        (C₁ + C₂) * (X : ℝ) / Real.log (X : ℝ) ^ x1
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (collarPairs x2 X)
    (fun z : ℕ × ℕ => z.1 ≤ Nat.sqrt (Nat.sqrt X))
    (fun z => (collarMaxError X (z.1 * z.2) : ℝ))
  have hlarge :
      (∑ z ∈ (collarPairs x2 X).filter
        (fun z => ¬ z.1 ≤ Nat.sqrt (Nat.sqrt X)),
        (collarMaxError X (z.1 * z.2) : ℝ)) ≤
        C₂ * (X : ℝ) / Real.log (X : ℝ) ^ x1 := hl
  rw [← hsplit]
  calc
    _ ≤ C₁ * (X : ℝ) / Real.log (X : ℝ) ^ x1 +
        C₂ * (X : ℝ) / Real.log (X : ℝ) ^ x1 := add_le_add hs hlarge
    _ = (C₁ + C₂) * (X : ℝ) / Real.log (X : ℝ) ^ x1 := by ring
