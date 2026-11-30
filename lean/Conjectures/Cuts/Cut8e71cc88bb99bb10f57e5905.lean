import Mathlib

/-!
Cut proposal for the child B task of `L-goldbach-binary-shift-dyadic-band-mass`:
the negative-part error bound for the dyadic-shift band mass.

-- child 1 zh: 主项上界：模型主项 main(m)=if 3|m then 4m/3 else m/2 在带 I_k 上的和
--   不超过 (15/16)|I_k|2^k（可证：由 3 | 2^k-2^e 的奇偶结构与 m_e <= 2^k）。
-- child 1 en: Main-term upper bound: the model main term summed over the band is at
--   most (15/16)|I|2^k (provable from the parity structure and m_e <= 2^k).
-- child 2 zh: 质量下界：真实带质量不小于 (13/16)|I_k|2^k（更弱的正向平均质量残项，
--   数值约为 0.855）。
-- child 2 en: Mass lower bound: the true band mass is at least (13/16)|I|2^k
--   (weaker positive average-mass remainder, numerically about 0.855).

Child 1 (main-term upper bound, strengthened constant 15/16): the model main term
summed over the band is at most `(15/16)|I|2^k`; this is provable unconditionally.

Child 2 (weaker error remainder, constant 13/16): the true band mass is at least
`(13/16)|I|2^k`, a pure positive average-mass statement.

Combining: the negative part of `Sum(R - main)` is at most
`(15/16 - 13/16)|I|2^k = (1/8)|I|2^k`, which is exactly child B.
-/

open Finset

namespace Conjectures.Cuts

theorem Cut8e71cc88bb99bb10f57e5905
    (h₁ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      (∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)),
          (if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ)))
        ≤ (15 / 16 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1)
    (h₂ : ∀ᶠ (x1 : ℕ) in Filter.atTop,
      (13 / 16 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1
        ≤ ∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)),
            (∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
    :
    (∀ᶠ (x1 : ℕ) in Filter.atTop, Max.max (0 : ℝ) (-∑ x2 ∈ Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ)), ((∑ x3 ∈ Finset.range ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)) - if (3 : ℕ) ∣ (2 : ℕ) ^ x1 - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ x1 - (2 : ℕ) ^ x2) / (2 : ℝ))) ≤ (1 / 8 : ℝ) * ↑(Finset.Icc (x1 / (4 : ℕ) + (1 : ℕ)) (x1 / (2 : ℕ))).card * (2 : ℝ) ^ x1) := by
  filter_upwards [h₁, h₂] with k h1k h2k
  have hsub : (∑ x2 ∈ Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)),
        ((∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ))
          - (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ))))
      = (∑ x2 ∈ Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
        - ∑ x2 ∈ Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)) := by
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  have hCnonneg : (0 : ℝ) ≤ (1 / 8 : ℝ) * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k := by
    positivity
  have hle : -((∑ x2 ∈ Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)), (∑ x3 ∈ Finset.range ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 + (1 : ℕ)) with (2 : ℕ) ^ k - (2 : ℕ) ^ x2 ≤ (3 : ℕ) * x3 ∧ (3 : ℕ) * x3 ≤ (2 : ℕ) * ((2 : ℕ) ^ k - (2 : ℕ) ^ x2), (if Nat.Prime x3 then Real.log ↑x3 else (0 : ℝ)) * if Nat.Prime ((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) then Real.log ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2 - x3) else (0 : ℝ)))
      - ∑ x2 ∈ Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ)), (if (3 : ℕ) ∣ (2 : ℕ) ^ k - (2 : ℕ) ^ x2 then (4 : ℝ) * ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (3 : ℝ) else ↑((2 : ℕ) ^ k - (2 : ℕ) ^ x2) / (2 : ℝ)))
      ≤ (1 / 8 : ℝ) * ↑(Finset.Icc (k / (4 : ℕ) + (1 : ℕ)) (k / (2 : ℕ))).card * (2 : ℝ) ^ k := by
    linarith
  exact max_le hCnonneg hle

end Conjectures.Cuts
