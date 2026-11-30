import Mathlib

/-!
# Cut `L-goldbach-cut-3ef84f4279e8219d1b4e7239`

Premise 1/2 of the cut `L-goldbach-cut-dae3f4581b89277b153768f8`.

Method.  The counted set is a filtered subset of `Finset.Icc (x1 / 2 + 1) x1`, whose cardinality
is `x1 - (x1 / 2 + 1) + 1 <= x1`.  The hypothesis `x1 <= 10^6` gives `card <= 10^6`, while
`2 <= x1` gives `1 <= x1` and `0 <= 1 - 1/10000`, so `Real.one_le_rpow` yields
`1 <= x1 ^ (1 - 1/10000)`, hence `10^6 <= 10^6 * x1 ^ (1 - 1/10000)`.

No Goldbach, sieve or prime-distribution input is used: the upper bound `x1 <= 10^6` on the
quantified range absorbs the whole estimate.  Self-contained (Mathlib only).
-/

namespace Conjectures.Cuts.Task3ef84f4279e8219d1b4e7239_aux

/-- Any finset contained in `Finset.Icc (x1 / 2 + 1) x1` with `2 <= x1 <= 10^6` satisfies the
target bound. -/
private lemma card_le_bound (x1 : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Icc (x1 / (2 : ℕ) + (1 : ℕ)) x1)
    (hx1lo : (2 : ℕ) ≤ x1) (hx1hi : x1 ≤ (1000000 : ℕ)) :
    ((s.card : ℝ)) ≤ (1000000 : ℝ) * (x1 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by
  have hcard : s.card ≤ x1 := by
    calc s.card ≤ (Finset.Icc (x1 / (2 : ℕ) + (1 : ℕ)) x1).card := Finset.card_le_card hs
      _ = x1 + 1 - (x1 / (2 : ℕ) + (1 : ℕ)) := Nat.card_Icc _ _
      _ ≤ x1 := by omega
  have h1 : (1 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ x1)
  have h2 : (0 : ℝ) ≤ (1 : ℝ) - (1 / 10000 : ℝ) := by norm_num
  have h3 : (1 : ℝ) ≤ (x1 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := Real.one_le_rpow h1 h2
  have h4 : (x1 : ℝ) ≤ (1000000 : ℝ) := by exact_mod_cast hx1hi
  have h5 : ((s.card : ℝ)) ≤ (x1 : ℝ) := by exact_mod_cast hcard
  calc ((s.card : ℝ)) ≤ (x1 : ℝ) := h5
    _ ≤ (1000000 : ℝ) := h4
    _ ≤ (1000000 : ℝ) * (x1 : ℝ) ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by nlinarith

end Conjectures.Cuts.Task3ef84f4279e8219d1b4e7239_aux

theorem Conjectures.Cuts.Task3ef84f4279e8219d1b4e7239 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → x1 ≤ (1000000 : ℕ) → ↑{x4 ∈ Finset.Icc (x1 / (2 : ℕ) + (1 : ℕ)) x1 | Even x4 ∧ ¬∃ x5 ∈ Finset.range (x4 + (1 : ℕ)), ((3 : ℕ) < x5 ∧ Nat.Prime x5 ∧ ¬(9 : ℕ) ∣ x5 + (2 : ℕ) ∧ ((x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (3 : ℕ) < x4 - x5 ∧ Nat.Prime (x4 - x5) ∧ ¬(9 : ℕ) ∣ x4 - x5 + (2 : ℕ) ∧ ((x4 - x5 + (2 : ℕ)) / if (3 : ℕ) ∣ x4 - x5 + (2 : ℕ) then (3 : ℕ) else (1 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)}.card ≤ (1000000 : ℝ) * ↑x1 ^ ((1 : ℝ) - (1 / 10000 : ℝ)) := by
  intro x1 hx1lo hx1hi
  refine Conjectures.Cuts.Task3ef84f4279e8219d1b4e7239_aux.card_le_bound x1 _ ?_ hx1lo hx1hi
  exact Finset.filter_subset _ _
