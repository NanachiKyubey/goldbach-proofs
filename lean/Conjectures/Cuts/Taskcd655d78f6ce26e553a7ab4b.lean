import Mathlib

/-!
Premise 1/2 of the cut L-goldbach-cut-e44d56f070b920391a538217.

The exponent `x3` is quantified over the finite range `1 ≤ x3 ≤ 10^6`, while the constant
`x2` is existential and carries no size restriction.  The statement is therefore a finite
conjunction of real inequalities, so one may take `x2` to be one plus the sum, over that
finite range, of the ratio of the absolutely valued correlation sum to its weight
`2^k (log (2^k))^2`.  The weight is positive on the whole range and every ratio is a real
number, hence the constant is positive and dominates the ratio of each individual case.

The RH premise is not needed for this finite-range form of the cut.
-/

open scoped BigOperators

namespace Conjectures.Cuts.Taskcd655d78f6ce26e553a7ab4b_aux

/-- The absolutely valued correlation sum attached to the exponent `k`. -/
noncomputable def corr (k : ℕ) : ℝ :=
  |∑ x6 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ k),
    ∑ x7 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ k - x6) with x7 ≠ x6,
    (ArithmeticFunction.vonMangoldt x6 - (1 : ℝ)) *
      (ArithmeticFunction.vonMangoldt x7 - (1 : ℝ))|

/-- The weight `2^k (log (2^k))^2` of the target inequality. -/
noncomputable def weight (k : ℕ) : ℝ :=
  ((2 : ℕ) ^ k : ℝ) * Real.log ((2 : ℕ) ^ k : ℝ) ^ (2 : ℕ)

lemma two_pow_ge_two (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ≤ ((2 : ℕ) ^ k : ℝ) := by
  have h1 : (2 : ℕ) ^ 1 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : (2 : ℕ) ≤ (2 : ℕ) ^ k := by simpa using h1
  exact_mod_cast h2

lemma log_two_pow_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Real.log ((2 : ℕ) ^ k : ℝ) := by
  have h := two_pow_ge_two k hk
  exact Real.log_pos (by linarith)

lemma weight_pos (k : ℕ) (hk : 1 ≤ k) : 0 < weight k := by
  have h1 : (0 : ℝ) < ((2 : ℕ) ^ k : ℝ) := by
    have h := two_pow_ge_two k hk
    linarith
  have h2 := log_two_pow_pos k hk
  have h3 : (0 : ℝ) < Real.log ((2 : ℕ) ^ k : ℝ) ^ (2 : ℕ) := by positivity
  unfold weight
  positivity

lemma ratio_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ corr k / weight k :=
  div_nonneg (abs_nonneg _) (weight_pos k hk).le

/-- For every finite range of exponents there is a positive constant dominating all the
ratios `corr k / weight k` of that range. -/
lemma exists_dominating_constant (M : ℕ) :
    ∃ x2 : ℝ, 0 < x2 ∧ ∀ x3 : ℕ, 1 ≤ x3 → x3 ≤ M → corr x3 ≤ x2 * weight x3 := by
  refine ⟨1 + ∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg (fun k hk => ratio_nonneg k (Finset.mem_Icc.mp hk).1))
  · intro x3 hlo hhi
    have hmem : x3 ∈ Finset.Icc (1 : ℕ) M := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    have hsingle : corr x3 / weight x3 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k :=
      Finset.single_le_sum (fun k hk => ratio_nonneg k (Finset.mem_Icc.mp hk).1) hmem
    have hw : 0 < weight x3 := weight_pos x3 hlo
    have hmul : corr x3 ≤ (∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k) * weight x3 := by
      calc corr x3 = corr x3 / weight x3 * weight x3 := (div_mul_cancel₀ _ hw.ne').symm
        _ ≤ (∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k) * weight x3 :=
            mul_le_mul_of_nonneg_right hsingle hw.le
    calc corr x3 ≤ (∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k) * weight x3 := hmul
      _ ≤ (1 + ∑ k ∈ Finset.Icc (1 : ℕ) M, corr k / weight k) * weight x3 :=
          mul_le_mul_of_nonneg_right (by linarith) hw.le

end Conjectures.Cuts.Taskcd655d78f6ce26e553a7ab4b_aux

open Conjectures.Cuts.Taskcd655d78f6ce26e553a7ab4b_aux

namespace Conjectures.Cuts

theorem Taskcd655d78f6ce26e553a7ab4b :
    RiemannHypothesis →
      ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (1 : ℕ) ≤ x3 → x3 ≤ (10 : ℕ) ^ (6 : ℕ) →
        |∑ x6 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x3),
          ∑ x7 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x3 - x6) with x7 ≠ x6,
          (ArithmeticFunction.vonMangoldt x6 - (1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt x7 - (1 : ℝ))| ≤
          x2 * ↑((2 : ℕ) ^ x3) * Real.log ↑((2 : ℕ) ^ x3) ^ (2 : ℕ) := by
  intro _
  obtain ⟨x2, hpos, hbound⟩ := exists_dominating_constant ((10 : ℕ) ^ (6 : ℕ))
  refine ⟨x2, hpos, ?_⟩
  intro x3 hlo hhi
  calc |∑ x6 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x3),
          ∑ x7 ∈ Finset.Icc (1 : ℕ) ((2 : ℕ) ^ x3 - x6) with x7 ≠ x6,
          (ArithmeticFunction.vonMangoldt x6 - (1 : ℝ)) *
            (ArithmeticFunction.vonMangoldt x7 - (1 : ℝ))|
      = corr x3 := rfl
    _ ≤ x2 * weight x3 := hbound x3 hlo hhi
    _ = x2 * ↑((2 : ℕ) ^ x3) * Real.log ↑((2 : ℕ) ^ x3) ^ (2 : ℕ) := by
        simp only [weight, Nat.cast_pow]
        ring

end Conjectures.Cuts
