import Mathlib

/-!
Cut of `L-goldbach-cut-e4616dff33c8318f3f093a3a` along the residue class of the target modulo four.

For even targets the singular series of the Goldbach problem differs between n = 0 mod 4
and n = 2 mod 4 (the shift n/2 is respectively composite or prime-like), so the central
candidate count is bounded separately on the two classes.

child 1 zh: 对充分大的 4 的倍数 N，补数为三个不同素因子之积的中心候选占比不超过 3/10 − δ。
child 1 en: For sufficiently large multiples of four, the central candidates with a three-prime squarefree complement occupy at most 3/10 - delta of the set.

child 2 zh: 对充分大的 N ≡ 2 (mod 4)，同类中心候选占比不超过 3/10 − δ。
child 2 en: For sufficiently large N congruent to two modulo four, the same central candidates occupy at most 3/10 - delta of the set.
-/

theorem Conjectures.Cuts.Cut9fbc8096c5a59affc2256937
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∃ (x5 : ℕ), x4 = (4 : ℕ) * x5) → ↑{x7 ∈ x1 x4 | ArithmeticFunction.cardFactors (x4 - x7) = (3 : ℕ) ∧ Squarefree (x4 - x7)}.card ≤ ((3 / 10 : ℝ) - x2) * ↑(x1 x4).card)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → (∃ (x5 : ℕ), x4 = (4 : ℕ) * x5 + (2 : ℕ)) → ↑{x7 ∈ x1 x4 | ArithmeticFunction.cardFactors (x4 - x7) = (3 : ℕ) ∧ Squarefree (x4 - x7)}.card ≤ ((3 / 10 : ℝ) - x2) * ↑(x1 x4).card) :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}; ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → Even x4 → ↑{x7 ∈ x1 x4 | ArithmeticFunction.cardFactors (x4 - x7) = (3 : ℕ) ∧ Squarefree (x4 - x7)}.card ≤ ((3 / 10 : ℝ) - x2) * ↑(x1 x4).card := by
  classical
  dsimp only at h₁ h₂
  dsimp only
  obtain ⟨d1, hd1, N1, hN1⟩ := h₁
  obtain ⟨d2, hd2, N2, hN2⟩ := h₂
  refine ⟨min d1 d2, lt_min hd1 hd2, max N1 N2, ?_⟩
  intro n hn hne
  obtain ⟨k, hk⟩ := hne
  have hmono : ∀ d : ℝ, min d1 d2 ≤ d →
      ((3 / 10 : ℝ) - d) * ↑((fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}) n).card
        ≤ ((3 / 10 : ℝ) - min d1 d2) * ↑((fun (x1 : ℕ) => {x2 ∈ Finset.range x1 | Nat.Prime x2 ∧ x1 < (3 : ℕ) * x2 ∧ (3 : ℕ) * x2 < (2 : ℕ) * x1 ∧ (1 : ℕ) < x1 - x2 ∧ x1 < (x1 - x2).minFac ^ (5 : ℕ)}) n).card := by
    intro d hd
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact le_trans (hN1 n (le_trans (le_max_left _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩)
      (hmono d1 (min_le_left _ _))
  · exact le_trans (hN2 n (le_trans (le_max_right _ _) hn) ⟨k, hk⟩ ⟨m, by omega⟩)
      (hmono d2 (min_le_right _ _))
