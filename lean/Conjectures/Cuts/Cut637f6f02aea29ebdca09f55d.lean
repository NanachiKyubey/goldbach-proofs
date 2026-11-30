import Mathlib

-- child 1 zh: 对素数 p ≥ 5 和 X ≤ 4p⁴，剔除 p 的倍数后，模 p² 的正移位相关和恰少去由 p²、p³、p⁴ 产生的至多三项，按严格截断 X 精确计数。
-- child 1 en: For prime p at least five and X at most four times p to the fourth, compute the exact nonunit correction to the positive shift correlation modulo p squared, including both strict endpoint cutoffs.
-- child 2 zh: 在原长截断范围内，只对与 p 互素的起点和终点估计同一相关和，保留原来的主项，将误差预算取为四分之一。
-- child 2 en: On the original long cutoffs bound the correlation on p-unit classes only, with the same main term and a quarter of the power error budget.

theorem Conjectures.Cuts.Cut637f6f02aea29ebdca09f55d
  (hExact : let C := fun (w : ℕ → ℝ) (X q : ℕ) => ∑ d ∈ Finset.Icc 1 ((X-1)/q), ∑ k ∈ Finset.range (X-q*d), w k * w (k+q*d)
     ∀ p X : ℕ, p.Prime → 5 ≤ p → X ≤ 4*p^4 →
      C (fun k => ArithmeticFunction.vonMangoldt k) X (p^2) =
        C (fun k => if p ∣ k then 0 else ArithmeticFunction.vonMangoldt k) X (p^2) +
          ((if p^3 < X then (1:ℝ) else 0) + (if p^4 < X then (2:ℝ) else 0)) *
            (Real.log (p:ℝ))^2)
  (hUnits : let C := fun (w : ℕ → ℝ) (X q : ℕ) => ∑ d ∈ Finset.Icc 1 ((X-1)/q), ∑ k ∈ Finset.range (X-q*d), w k * w (k+q*d)
    let main := fun (X p : ℕ) =>
      (∑ k ∈ Finset.range X with ¬ p ∣ k, ArithmeticFunction.vonMangoldt k)^2 /
         (2 * (p:ℝ) * ((p:ℝ)-1))
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → 2 ≤ N → p.Prime →
      (p^2)^2 ≤ N → N ≤ 4*(p^2)^2 → ∀ X ≤ N, N^3 < X^4 →
      C (fun k => if p ∣ k then 0 else ArithmeticFunction.vonMangoldt k) X (p^2) - main X p ≤ (N:ℝ)^(1+ε)/4) : (
have x1 : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun (x1 : ℕ → ℝ) (x2 x3 : ℕ) => ∑ x4 ∈ Finset.Icc (1 : ℕ) ((x2 - (1 : ℕ)) / x3), ∑ x5 ∈ Finset.range (x2 - x3 * x4), x1 x5 * x1 (x5 + x3 * x4); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (∑ x4 ∈ Finset.range x2 with ¬x3 ∣ x4, ArithmeticFunction.vonMangoldt x4) ^ (2 : ℕ) / ((2 : ℝ) * ↑x3 * (↑x3 - (1 : ℝ))); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → (2 : ℕ) ≤ x6 → Nat.Prime x7 → (x7 ^ (2 : ℕ)) ^ (2 : ℕ) ≤ x6 → x6 ≤ (4 : ℕ) * (x7 ^ (2 : ℕ)) ^ (2 : ℕ) → ∀ x13 ≤ x6, x6 ^ (3 : ℕ) < x13 ^ (4 : ℕ) → x1 (fun (x16 : ℕ) => ArithmeticFunction.vonMangoldt x16) x13 (x7 ^ (2 : ℕ)) - x2 x13 x7 ≤ ↑x6 ^ ((1 : ℝ) + x3) / (2 : ℝ)
) := by
  intro C main ε hε
  obtain ⟨M, hM⟩ := hUnits ε hε
  refine ⟨max M 1025, ?_⟩
  intro N p hN h2 hp hpN hNp X hX hlong
  have h5 : 5 ≤ p := by
    by_contra! h
    have h4 := Nat.pow_le_pow_left (show p ≤ 4 by omega) 2
    have h16 := Nat.pow_le_pow_left h4 2
    omega
  have hX4 : X ≤ 4*p^4 := by simpa [← pow_mul] using hX.trans hNp
  have hunit := hM N p (by omega) h2 hp hpN hNp X hX hlong
  have hcorr := hExact p X hp h5 hX4
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg h1
  have hlogle : Real.log (p:ℝ) ≤ (p:ℝ) := le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
  have hs : (Real.log (p:ℝ))^2 ≤ (p:ℝ)^2 := pow_le_pow_left₀ hlog hlogle 2
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast h5
  have hpt : 12*(p:ℝ)^2 ≤ ((p:ℝ)^2)^2 := by
    have h12 : (12:ℝ) ≤ (p:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h12 (sq_nonneg (p:ℝ))]
  have hpowN : ((p:ℝ)^2)^2 ≤ (N:ℝ) := by exact_mod_cast hpN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hbudget : (N:ℝ) ≤ (N:ℝ)^(1+ε) := by
    calc (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  change C _ X (p^2) - main X p ≤ _
  change C _ X (p^2) - main X p ≤ _ at hunit
  change C _ X (p^2) = C _ X (p^2) + _ at hcorr
  rw [hcorr]
  split_ifs <;> linarith [sq_nonneg (Real.log (p:ℝ))]
