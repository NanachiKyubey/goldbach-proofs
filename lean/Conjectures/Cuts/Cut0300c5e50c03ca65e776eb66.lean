import Mathlib

-- Cut for L-quadratic-primes-cut-5adaeee8891dd8b00205a22e (module Conjectures.Cuts.Cut0300c5e50c03ca65e776eb66).
-- child 1 zh: 小尺度 x3 ≤ 10^6 的情形，结论对任意可容许的常数参数 (x1, x2) 成立。
-- child 1 en: The small-scale case x3 <= 10^6, with the conclusion holding for every admissible
--            pair of constants (x1, x2).
-- child 2 zh: 大尺度 x3 > 10^6 的情形，同样对任意可容许的常数参数成立。
-- child 2 en: The large-scale case 10^6 < x3, again uniformly in the admissible constants.
-- The parent keeps whichever constant pair it likes and splits on the threshold.

theorem Conjectures.Cuts.Cut0300c5e50c03ca65e776eb66
    (h₁ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∀ (x2 : ℕ), ∀ (x3 x4 : ℕ),           x2 ≤ x3 →             (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) ≤ x4 ^ (3 : ℕ) →               (x4 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) →                 x3 ≤ (1000000 : ℕ) → have x8 : ℕ → ℕ := fun (x8 : ℕ) => (4 : ℕ) * x8 ^ (2 : ℕ) + (1 : ℕ);                 have x9 : ℕ := Nat.nthRoot (5 : ℕ) (x3 ^ (2 : ℕ));                 have x10 : Finset ℕ := Finset.Ioc (x3 / (2 : ℕ)) x3; x1 * ↑{x11 ∈ x10 | x9 < (x8 x11).minFac}.card ≤ ↑{x11 ∈ x10 | x9 < (x8 x11).minFac ∧ x4 < (x8 x11).minFac}.card)
    (h₂ : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 ≤ (1 : ℝ) → ∀ (x2 : ℕ), ∀ (x3 x4 : ℕ),           x2 ≤ x3 →             (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) ≤ x4 ^ (3 : ℕ) →               (x4 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) →                 (1000000 : ℕ) < x3 → have x8 : ℕ → ℕ := fun (x8 : ℕ) => (4 : ℕ) * x8 ^ (2 : ℕ) + (1 : ℕ);                 have x9 : ℕ := Nat.nthRoot (5 : ℕ) (x3 ^ (2 : ℕ));                 have x10 : Finset ℕ := Finset.Ioc (x3 / (2 : ℕ)) x3; x1 * ↑{x11 ∈ x10 | x9 < (x8 x11).minFac}.card ≤ ↑{x11 ∈ x10 | x9 < (x8 x11).minFac ∧ x4 < (x8 x11).minFac}.card) :
    ∃ (x1 : ℝ),   (0 : ℝ) < x1 ∧     x1 ≤ (1 : ℝ) ∧       ∃ (x2 : ℕ),         ∀ (x3 x4 : ℕ),           x2 ≤ x3 →             (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) ≤ x4 ^ (3 : ℕ) →               (x4 - (1 : ℕ)) ^ (3 : ℕ) < (4 : ℕ) * x3 ^ (2 : ℕ) + (1 : ℕ) →                 have x8 : ℕ → ℕ := fun (x8 : ℕ) => (4 : ℕ) * x8 ^ (2 : ℕ) + (1 : ℕ);                 have x9 : ℕ := Nat.nthRoot (5 : ℕ) (x3 ^ (2 : ℕ));                 have x10 : Finset ℕ := Finset.Ioc (x3 / (2 : ℕ)) x3;                 x1 * ↑{x11 ∈ x10 | x9 < (x8 x11).minFac}.card ≤ ↑{x11 ∈ x10 | x9 < (x8 x11).minFac ∧ x4 < (x8 x11).minFac}.card := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_, ?_⟩
  · norm_num
  · refine ⟨0, ?_⟩
    intro x3 x4 h1 h2 h3
    by_cases hx : x3 ≤ (1000000 : ℕ)
    · exact h₁ (1 / 2) (by norm_num) (by norm_num) 0 x3 x4 h1 h2 h3 hx
    · exact h₂ (1 / 2) (by norm_num) (by norm_num) 0 x3 x4 h1 h2 h3 (Nat.lt_of_not_le hx)
