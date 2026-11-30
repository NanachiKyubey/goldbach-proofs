import Mathlib

-- child 1 zh: 第一指数带的支持集有正比例下界。
-- child 1 en: The support set for the first exponent band has positive density.
-- child 2 zh: 第一带支持点中第二指数带缺席者至多占一半。
-- child 2 en: At most half of the first-band support misses the second band.

theorem Conjectures.Cuts.Cut4fb6a7151843c9b867865f3a
    (h₁ : (let cnt : ℕ → ℕ → ℕ → ℕ := fun (a b m : ℕ) =>
      {r ∈ Finset.Icc a b | Nat.Prime (m - 2 ^ r)}.card;
      ∃ C N : ℕ, 0 < C ∧ ∀ X ≥ N, Odd X →
        X ≤ C * {y ∈ Finset.Ico X (2 * X) |
          Odd y ∧ 0 < cnt 1 ((Nat.log 2 X / 2) / 2) y}.card))
    (h₂ : (let cnt : ℕ → ℕ → ℕ → ℕ := fun (a b m : ℕ) =>
      {r ∈ Finset.Icc a b | Nat.Prime (m - 2 ^ r)}.card;
      ∃ N : ℕ, ∀ X ≥ N, Odd X →
        2 * {y ∈ Finset.Ico X (2 * X) |
          Odd y ∧
            0 < cnt 1 ((Nat.log 2 X / 2) / 2) y ∧
            cnt ((Nat.log 2 X / 2) / 2 + 1) (Nat.log 2 X / 2) y = 0}.card ≤
          {y ∈ Finset.Ico X (2 * X) |
            Odd y ∧ 0 < cnt 1 ((Nat.log 2 X / 2) / 2) y}.card)) :
    (have x1 : ℕ → ℕ → ℕ → ℕ := fun (x1 x2 x3 : ℕ) =>
      {x4 ∈ Finset.Icc x1 x2 | Nat.Prime (x3 - (2 : ℕ) ^ x4)}.card;
      ∃ (x2 : ℕ),
        (0 : ℕ) < x2 ∧
          ∃ (x3 : ℕ),
            ∀ x4 ≥ x3,
              Odd x4 →
                have x7 : ℕ := Nat.log (2 : ℕ) x4 / (2 : ℕ);
                x4 ≤ x2 *
                  {x8 ∈ Finset.Ico x4 ((2 : ℕ) * x4) |
                    Odd x8 ∧
                      (0 : ℕ) < x1 (1 : ℕ) (x7 / (2 : ℕ)) x8 ∧
                      (0 : ℕ) < x1 (x7 / (2 : ℕ) + (1 : ℕ)) x7 x8}.card) := by
  let cnt : ℕ → ℕ → ℕ → ℕ := fun (a b m : ℕ) =>
    {r ∈ Finset.Icc a b | Nat.Prime (m - 2 ^ r)}.card
  let lo : ℕ → ℕ := fun X => (Nat.log 2 X / 2) / 2
  let hi : ℕ → ℕ := fun X => Nat.log 2 X / 2
  rcases h₁ with ⟨C, N, hC, hfirst⟩
  rcases h₂ with ⟨M, hbad⟩
  refine ⟨2 * C, ?_, max N M, ?_⟩
  · omega
  intro X hX hOdd
  have hNX : N ≤ X := le_trans (Nat.le_max_left N M) hX
  have hMX : M ≤ X := le_trans (Nat.le_max_right N M) hX
  let A : Finset ℕ :=
    {y ∈ Finset.Ico X (2 * X) | Odd y ∧ 0 < cnt 1 (lo X) y}
  let B : Finset ℕ :=
    {y ∈ Finset.Ico X (2 * X) |
      Odd y ∧ 0 < cnt 1 (lo X) y ∧ cnt (lo X + 1) (hi X) y = 0}
  let I : Finset ℕ :=
    {y ∈ Finset.Ico X (2 * X) |
      Odd y ∧ 0 < cnt 1 (lo X) y ∧ 0 < cnt (lo X + 1) (hi X) y}
  have hA : X ≤ C * A.card := by
    simpa [A, cnt, lo] using hfirst X hNX hOdd
  have hBad : 2 * B.card ≤ A.card := by
    simpa [A, B, cnt, lo, hi] using hbad X hMX hOdd
  have hSub : A ⊆ B ∪ I := by
    intro y hy
    simp only [A, Finset.mem_filter] at hy
    rcases hy with ⟨hyX, hyOdd, hyFirst⟩
    by_cases hzero : cnt (lo X + 1) (hi X) y = 0
    · apply Finset.mem_union.mpr
      left
      simp only [B, Finset.mem_filter]
      exact ⟨hyX, hyOdd, hyFirst, hzero⟩
    · apply Finset.mem_union.mpr
      right
      simp only [I, Finset.mem_filter]
      exact ⟨hyX, hyOdd, hyFirst, Nat.pos_of_ne_zero hzero⟩
  have hCard : A.card ≤ B.card + I.card := by
    calc
      A.card ≤ (B ∪ I).card := Finset.card_le_card hSub
      _ ≤ B.card + I.card := Finset.card_union_le B I
  have hAI : A.card ≤ 2 * I.card := by omega
  change X ≤ (2 * C) * I.card
  calc
    X ≤ C * A.card := hA
    _ ≤ C * (2 * I.card) := Nat.mul_le_mul_left C hAI
    _ = (2 * C) * I.card := by ring
