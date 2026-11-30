import Mathlib

/-!
Cut proposal for the leaf-B mass child
(`L-goldbach-cut-3a4a5366552860900fe272a1`): the sub-band mass lower bound
`Sum_B R >= (2/5)|B|2^k` on shifts with `3 ∤ 2^k-2^e`.

Non-trivial constant exchange: a model-main lower bound plus a slightly
strengthened average-error remainder,
`(1/2 - 1/1000) + (1/10 - 1/1000) = 2/5`... concretely
`main >= (499/1000)C` and `R >= main - (99/1000)C`, hence `R >= (2/5)C`.

-- child 1 zh: 子带模型主项下界：Σ main ≥ (1/2 − 1/1000)|B|2^k（可证）。
-- child 1 en: Sub-band model main-term lower bound: Σ main ≥ (1/2 − 1/1000)|B|2^k
--   (provable).
-- child 2 zh: 子带平均误差残项：Σ R ≥ Σ main − (99/1000)|B|2^k。
-- child 2 en: Sub-band average-error remainder: Σ R ≥ Σ main − (99/1000)|B|2^k.
-/

open Finset

namespace Conjectures.Cuts

theorem Cutd2fda2cc119f1b7eb4bfdadc
    (h₁ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      (1 / 2 - 1 / 1000 : ℝ) * ↑(((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)).card) * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ ((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)))
    (h₂ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ∑ x2 ∈ ((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (99 / 1000 : ℝ) * ↑(((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)).card) * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ ((Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).filter (fun e => ¬ e % 2 = x1 % 2)), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
    :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, (2 / 5 : ℝ) * ↑{x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)) | ¬x2 % (2 : ℕ) = x1 % (2 : ℕ)}.card * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)) with ¬x2 % (2 : ℕ) = x1 % (2 : ℕ), ∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
  filter_upwards [h₁, h₂] with k h1k h2k
  nlinarith [h1k, h2k]

end Conjectures.Cuts
