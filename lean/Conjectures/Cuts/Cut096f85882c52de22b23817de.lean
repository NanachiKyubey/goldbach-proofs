import Mathlib

/-!
Cut of L-goldbach-cut-4094335db2babeed7cd0ca1e.

The parent is a threshold statement about the fourth-root layer of the sieve.
The cut splits the threshold into an initial segment and a tail: the finite
range is a self-contained verification problem, the tail is the analytic
problem, and the larger of the two thresholds gives the parent.

Child 1 zh: 初始段 x2 ≤ 10^6 上的四次方根层计数界。
Child 1 en: The fourth-root layer bound on the initial segment x2 <= 10^6.
Child 2 zh: 尾段 x2 > 10^6 上的四次方根层计数界。
Child 2 en: The fourth-root layer bound on the tail x2 > 10^6.
-/

namespace Conjectures.Cuts

theorem Cut096f85882c52de22b23817de
    (h1 : (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 1000000 → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ)))
    (h2 : (∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), 1000000 < x2 → x1 ≤ x2 → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ)))
    : ((∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)) - ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x5 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))) / (16 : ℝ) ≤ (↑{x5 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x5.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x5 * (x2 - x5)).minFac}.card : ℝ))) := by
  obtain ⟨N1, hN1pos, hN1⟩ := h1
  obtain ⟨N2, hN2pos, hN2⟩ := h2
  refine ⟨max N1 N2, le_trans hN1pos (le_max_left _ _), ?_⟩
  intro x2 hN hEven
  by_cases hb : x2 ≤ 1000000
  · exact hN1 x2 (le_trans (le_max_left _ _) hN) hb hEven
  · exact hN2 x2 (by omega) (le_trans (le_max_right _ _) hN) hEven

end Conjectures.Cuts
