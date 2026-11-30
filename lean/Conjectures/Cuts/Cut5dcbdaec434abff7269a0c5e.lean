import Mathlib

/-!
Cut of L-goldbach-cut-d55c623036f94675316625bd.

The parent is a threshold statement about the odd-target second moment.  The cut
splits the threshold into an initial segment and a tail; the two branches may use
different saving parameters, and taking the smaller saving together with the
larger threshold gives the parent.

Child 1 zh: 初始段 x5 ≤ 10^6 上的奇目标二阶矩界。
Child 1 en: The odd-target second-moment bound on the initial segment x5 <= 10^6.
Child 2 zh: 尾段 x5 > 10^6 上的奇目标二阶矩界。
Child 2 en: The odd-target second-moment bound on the tail x5 > 10^6.
-/

namespace Conjectures.Cuts

theorem Cut5dcbdaec434abff7269a0c5e
    (h1 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log (↑x7 : ℝ) else (0 : ℝ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, x5 ≤ 1000000 → Even x5 → ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Odd x8, x2 x5 x8 ^ (2 : ℕ) ≤ ((2 : ℝ) - x3) * (2 : ℝ) * (↑x5 : ℝ) * (↑(x1 x5) : ℝ) ^ (6 : ℕ))
    (h2 : have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log (↑x7 : ℝ) else (0 : ℝ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, 1000000 < x5 → Even x5 → ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Odd x8, x2 x5 x8 ^ (2 : ℕ) ≤ ((2 : ℝ) - x3) * (2 : ℝ) * (↑x5 : ℝ) * (↑(x1 x5) : ℝ) ^ (6 : ℕ))
    : (have x1 : ℕ → ℕ := fun (x1 : ℕ) => Nat.log (2 : ℕ) x1; have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) =>   ∑ x4 ∈ Finset.Icc (1 : ℕ) (x1 x2),     ∑ x5 ∈ Finset.Icc (1 : ℕ) (x1 x2),       ∑ x6 ∈ Finset.Icc (1 : ℕ) (x1 x2),         have x7 : ℕ := x3 - ((2 : ℕ) ^ x4 + (2 : ℕ) ^ x5 + (2 : ℕ) ^ x6);         if Nat.Prime x7 then Real.log (↑x7 : ℝ) else (0 : ℝ); ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ∑ x8 ∈ Finset.range (x5 + (1 : ℕ)) with Odd x8, x2 x5 x8 ^ (2 : ℕ) ≤ ((2 : ℝ) - x3) * (2 : ℝ) * (↑x5 : ℝ) * (↑(x1 x5) : ℝ) ^ (6 : ℕ)) := by
  dsimp only at h1 h2
  obtain ⟨d1, hd1pos, hd1lt, N1, hN1⟩ := h1
  obtain ⟨d2, hd2pos, hd2lt, N2, hN2⟩ := h2
  refine ⟨min d1 d2, lt_min hd1pos hd2pos, lt_of_le_of_lt (min_le_left _ _) hd1lt,
    max N1 N2, ?_⟩
  intro x5 hN hEven
  have hN1' : N1 ≤ x5 := le_trans (le_max_left _ _) hN
  have hN2' : N2 ≤ x5 := le_trans (le_max_right _ _) hN
  by_cases hb : x5 ≤ 1000000
  · have h := hN1 x5 hN1' hb hEven
    refine le_trans h ?_
    have hmin : min d1 d2 ≤ d1 := min_le_left d1 d2
    have hC : (0 : ℝ) ≤ (2 : ℝ) * (↑x5 : ℝ) * (↑(Nat.log (2 : ℕ) x5) : ℝ) ^ (6 : ℕ) := by positivity
    nlinarith [hmin, hC]
  · have h := hN2 x5 hN2' (by omega) hEven
    refine le_trans h ?_
    have hmin : min d1 d2 ≤ d2 := min_le_right d1 d2
    have hC : (0 : ℝ) ≤ (2 : ℝ) * (↑x5 : ℝ) * (↑(Nat.log (2 : ℕ) x5) : ℝ) ^ (6 : ℕ) := by positivity
    nlinarith [hmin, hC]

end Conjectures.Cuts
