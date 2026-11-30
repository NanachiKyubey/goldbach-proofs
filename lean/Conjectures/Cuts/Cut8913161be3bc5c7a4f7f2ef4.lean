import Mathlib

/-!
Cut proposal for the child 2 task of the child-B cut (negative-part / band-mass
child of `L-goldbach-cut-2f128e9641d9afee71cc10da`).

The frozen statement is the band mass lower bound
`(13/16)|I|2^k <= Sum_e R(2^k - 2^e)`.

-- child 1 zh: 主项下界（可证）：模型主项 main(m)=if 3|m then 4m/3 else m/2 在带 I_k
--   上的和不小于 (11/12 - 1/300)|I_k|2^k。
-- child 1 en: Main-term lower bound (provable): the model main term summed over the
--   band is at least (11/12 - 1/300)|I|2^k.
-- child 2 zh: 平均负部误差控制（开放解析输入）：真实带质量不小于模型主项之和减去
--   (1/10)|I_k|2^k。
-- child 2 en: Average negative-error control (open analytic input): the true band
--   mass is at least the model main-term sum minus (1/10)|I|2^k.

The two constants close because
`11/12 - 1/300 - 1/10 = 61/75 > 13/16` (margin 1/1200 > 0).
-/

open Finset

namespace Conjectures.Cuts

theorem Cut8913161be3bc5c7a4f7f2ef4
    (h₁ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      (11 / 12 - 1 / 300 : ℝ) * (↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card : ℝ) * (2 : ℝ) ^ x1
        ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)))
    (h₂ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)) - (1 / 10 : ℝ) * (↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card : ℝ) * (2 : ℝ) ^ x1
        ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
    :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, (13 / 16 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1 ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), ∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) := by
  filter_upwards [h₁, h₂] with k h1k h2k
  have hCnonneg : (0 : ℝ) ≤ (↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))).card : ℝ) * (2 : ℝ) ^ k := by
    positivity
  nlinarith [h1k, h2k, hCnonneg]

end Conjectures.Cuts
