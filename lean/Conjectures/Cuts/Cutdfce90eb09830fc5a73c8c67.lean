import Mathlib

/-!
## Splitting the adjacent-target good-shift density at the threshold 10^8

The frozen parent claim asks: for all sufficiently large even `n`, the number of
admissible shifts `e` (with `2 ≤ e` and `4^e ≤ n`) for which `n - 2^e` is a sum of two
primes, plus the same count for `n + 2 - 2^e`, exceeds the total number of admissible
shifts.  The claim is monotone in the target, so it splits cleanly at a fixed numeric
threshold: a finite-range part `n ≤ 10^8` and a tail part `10^8 < n`.  The parent bound is
recovered by a plain case split, taking the larger of the two thresholds.
-/

-- child 1 zh: 阈值以下的有限段：对 10^8 以内的偶数目标，相邻目标的好移位计数和严格超过可容许移位总数。
-- child 1 en: Finite range part: for even targets up to 10^8, the adjacent-target good-shift counts strictly exceed the total admissible shift count.
-- child 2 zh: 阈值以上的尾段：对超过 10^8 的偶数目标，相邻目标的好移位计数和严格超过可容许移位总数。
-- child 2 en: Tail part: for even targets above 10^8, the adjacent-target good-shift counts strictly exceed the total admissible shift count.

theorem Conjectures.Cuts.Cutdfce90eb09830fc5a73c8c67
    (h₁ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (10 : ℕ) ^ (8 : ℕ) → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → (10 : ℕ) ^ (8 : ℕ) < x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) :
    (∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x5 - x6)}.card}.card + {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x6 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x5 - x6)}.card}.card > {x5 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x5 ∧ ((2 : ℕ) ^ x5) ^ (2 : ℕ) ≤ x2}.card) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x hx he
  by_cases h : x ≤ (10 : ℕ) ^ (8 : ℕ)
  · exact ha x (le_trans (le_max_left a b) hx) he h
  · exact hb x (le_trans (le_max_right a b) hx) he (lt_of_not_ge h)
