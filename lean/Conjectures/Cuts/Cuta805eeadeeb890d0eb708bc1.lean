import Mathlib

/-!
Cut proposal for the leaf `3 ∤ 2^k - 2^e` of the d306 chain
(`L-goldbach-cut-3c23ad5a44747fd194943527`): average negative error on the
sub-band of shifts with `3 ∤ 2^k-2^e`, relative constant 1/10.

-- child 1 zh: 该子带上的主项上界（可证）：模型主项之和 ≤ (1/2)|B|2^k。
-- child 1 en: Main-term upper bound on the sub-band (provable): the model main
--   term summed over the sub-band is at most (1/2)|B|2^k.
-- child 2 zh: 该子带上的正向质量下界（更弱残项）：真实带质量 ≥ (2/5)|B|2^k。
-- child 2 en: Positive mass lower bound on the sub-band (weaker remainder): the
--   true sub-band mass is at least (2/5)|B|2^k.

Constants close because 1/2 - 1/10 = 2/5: the two premises directly give
`Sum R >= Sum main - (1/10)|B|2^k`.
-/

open Finset

namespace Conjectures.Cuts

theorem Cuta805eeadeeb890d0eb708bc1
    (h₁ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ∑ x2 ∈ ((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) ≤ (1 / 2 : ℝ) * ↑(((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)).card) * (2 : ℝ) ^ x1)
    (h₂ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      (2 / 5 : ℝ) * ↑(((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)).card) * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ ((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
    :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, (∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)) with ¬x2 % (2 : ℕ) = x1 % (2 : ℕ), ∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) ≥ (∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)) with ¬x2 % (2 : ℕ) = x1 % (2 : ℕ), if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (1 / 10 : ℝ) * ↑{x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)) | ¬x2 % (2 : ℕ) = x1 % (2 : ℕ)}.card * (2 : ℝ) ^ x1) := by
  filter_upwards [h₁, h₂] with k h1k h2k
  nlinarith [h1k, h2k]

end Conjectures.Cuts
