import Mathlib

/-!
Cut proposal for the average negative-error premise of the child-2 cut
(`L-goldbach-cut-d306e56badaecc314904e648`):
`Sum_e (R - main) >= -(1/10)|I|2^k`.

The band splits by the parity class of the shift `e`, i.e. by whether
`3 | 2^k - 2^e` (local factor at 3 present) or not.  Both halves carry the
same relative error budget `(1/10)|I_j|2^k`; the bridge is exact additivity
of the finite sums and cardinalities.

-- child 1 zh: 3 | 2^k-2^e 的移位子带上的平均负部误差界（相对常数 1/10）。
-- child 1 en: Average negative-error bound on the sub-band of shifts with
--   3 | 2^k-2^e (relative constant 1/10).
-- child 2 zh: 3 不整除 2^k-2^e 的移位子带上的平均负部误差界（相对常数 1/10）。
-- child 2 en: Average negative-error bound on the sub-band of shifts with
--   3 not dividing 2^k-2^e (relative constant 1/10).
-/

open Finset

namespace Conjectures.Cuts

theorem Cutae55790ab7ec5465f8f3493e
    (h₁ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ∑ x2 ∈ (Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => e % 2 = x1 % 2), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ))
        ≥ ∑ x2 ∈ (Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => e % 2 = x1 % 2), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (1 / 10 : ℝ) * ↑((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => e % 2 = x1 % 2)).card * (2 : ℝ) ^ x1)
    (h₂ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ∑ x2 ∈ (Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ))
        ≥ ∑ x2 ∈ (Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (1 / 10 : ℝ) * ↑((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)).card * (2 : ℝ) ^ x1)
    :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, (∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (1 / 10 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), ∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
  filter_upwards [h₁, h₂] with k h1k h2k
  set I : Finset ℕ := Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)) with hI
  set p : ℕ → Prop := fun e => e % 2 = k % 2 with hp
  have hR : (∑ x2 ∈ (I.filter p), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
      + (∑ x2 ∈ (I.filter fun e => ¬ p e), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
      = ∑ x2 ∈ I, (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not I p]
  have hM : (∑ x2 ∈ (I.filter p), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)))
      + (∑ x2 ∈ (I.filter fun e => ¬ p e), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)))
      = ∑ x2 ∈ I, (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not I p]
  have hc_nat : (I.filter p).card + (I.filter fun e => ¬ p e).card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) p
  have hc : ((I.filter p).card : ℝ) + (((I.filter fun e => ¬ p e)).card : ℝ)
      = (I.card : ℝ) := by
    exact_mod_cast hc_nat
  have hcC : (1 / 10 : ℝ) * ((I.filter p).card : ℝ) * (2 : ℝ) ^ k
      + (1 / 10 : ℝ) * (((I.filter fun e => ¬ p e)).card : ℝ) * (2 : ℝ) ^ k
      = (1 / 10 : ℝ) * (I.card : ℝ) * (2 : ℝ) ^ k := by
    have := congrArg (fun x : ℝ => (1 / 10 : ℝ) * x * (2 : ℝ) ^ k) hc
    ring_nf at this ⊢
    exact this
  -- unfold the two premises into the filter forms
  have h1' : (∑ x2 ∈ (I.filter p), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)))
      - (1 / 10 : ℝ) * (I.filter p).card * (2 : ℝ) ^ k
      ≤ ∑ x2 ∈ (I.filter p), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
    simpa only [hp, hI] using h1k
  have h2' : (∑ x2 ∈ (I.filter fun e => ¬ p e), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)))
      - (1 / 10 : ℝ) * (I.filter fun e => ¬ p e).card * (2 : ℝ) ^ k
      ≤ ∑ x2 ∈ (I.filter fun e => ¬ p e), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
    simpa only [hp, hI] using h2k
  linarith [hR, hM, hcC, h1', h2']

end Conjectures.Cuts
