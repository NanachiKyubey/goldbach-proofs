import Mathlib

namespace Conjectures.Cuts.Taskb9aafdb2e881e7aa867d54fe_aux

/-- For `2 ≤ x1`, every prime `p ∈ (x1, 2 * x1]` with `p + h` prime contributes at least
`(log x1)^2` to the von Mangoldt correlation of the shift `h`, and the remaining terms of the
sum are nonnegative. -/
lemma log_sq_mul_card_le_vonMangoldt_shift (x1 h : ℕ) (hx1 : 2 ≤ x1) :
    Real.log (x1 : ℝ) ^ (2 : ℕ) *
        (({p ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime p ∧ Nat.Prime (p + h)}.card : ℝ)) ≤
      ∑ p ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + h) := by
  have hterm : ∀ p ∈ Finset.Ioc x1 ((2 : ℕ) * x1), Nat.Prime p ∧ Nat.Prime (p + h) →
      Real.log (x1 : ℝ) ^ (2 : ℕ) ≤
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + h) := by
    intro p hp ⟨hpp, hph⟩
    obtain ⟨hx1p, -⟩ := Finset.mem_Ioc.mp hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpp,
      ArithmeticFunction.vonMangoldt_apply_prime hph]
    have hx1pos : (0 : ℝ) < (x1 : ℝ) := by exact_mod_cast (by omega : 0 < x1)
    have hx1le : (x1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : x1 ≤ p)
    have hx1le' : (x1 : ℝ) ≤ ((p + h : ℕ) : ℝ) := by exact_mod_cast (by omega : x1 ≤ p + h)
    have hl1 : Real.log (x1 : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hx1pos hx1le
    have hl2 : Real.log (x1 : ℝ) ≤ Real.log ((p + h : ℕ) : ℝ) := Real.log_le_log hx1pos hx1le'
    have hnn : 0 ≤ Real.log (x1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x1))
    have hpn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have hmul := mul_le_mul hl1 hl2 hnn hpn
    rw [sq]
    exact hmul
  have hconst : Real.log (x1 : ℝ) ^ (2 : ℕ) *
        (({p ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime p ∧ Nat.Prime (p + h)}.card : ℝ)) =
      ∑ p ∈ (Finset.Ioc x1 ((2 : ℕ) * x1)).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (p + h)), Real.log (x1 : ℝ) ^ (2 : ℕ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hle : (∑ p ∈ (Finset.Ioc x1 ((2 : ℕ) * x1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (p + h)), Real.log (x1 : ℝ) ^ (2 : ℕ)) ≤
      ∑ p ∈ (Finset.Ioc x1 ((2 : ℕ) * x1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (p + h)),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + h) := by
    refine Finset.sum_le_sum ?_
    intro p hp
    obtain ⟨hps, hP⟩ := Finset.mem_filter.mp hp
    exact hterm p hps hP
  have hsub : (∑ p ∈ (Finset.Ioc x1 ((2 : ℕ) * x1)).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (p + h)),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + h)) ≤
      ∑ p ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + h) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro p _ _
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg
  exact (le_of_eq hconst).trans (hle.trans hsub)

lemma main_ineq (x1 : ℕ) (hx1 : 2 ≤ x1) :
    Real.log (x1 : ℝ) ^ (2 : ℕ) *
        (({p ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime p ∧ Nat.Prime (p + 2)}.card : ℝ) +
          ({p ∈ Finset.Ioc x1 ((2 : ℕ) * x1) | Nat.Prime p ∧ Nat.Prime (p + 4)}.card : ℝ)) ≤
      (∑ p ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 2)) +
      (∑ p ∈ Finset.Ioc x1 ((2 : ℕ) * x1),
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (p + 4)) := by
  have h2 := log_sq_mul_card_le_vonMangoldt_shift x1 2 hx1
  have h4 := log_sq_mul_card_le_vonMangoldt_shift x1 4 hx1
  linarith

end Conjectures.Cuts.Taskb9aafdb2e881e7aa867d54fe_aux

theorem Conjectures.Cuts.Taskb9aafdb2e881e7aa867d54fe :
    ∀ (x1 : ℕ),   (2 : ℕ) ≤ x1 →     have x3 : Finset ℕ := Finset.Ioc x1 ((2 : ℕ) * x1);     have x4 : ℕ → ℝ := fun (x4 : ℕ) => ↑{x5 ∈ x3 | Nat.Prime x5 ∧ Nat.Prime (x5 + x4)}.card;     have x5 : ℕ → ℝ := fun (x5 : ℕ) => ∑ x6 ∈ x3, ArithmeticFunction.vonMangoldt x6 * ArithmeticFunction.vonMangoldt (x6 + x5);     Real.log ↑x1 ^ (2 : ℕ) * (x4 (2 : ℕ) + x4 (4 : ℕ)) ≤ x5 (2 : ℕ) + x5 (4 : ℕ) := by
  intro x1 hx1
  exact Conjectures.Cuts.Taskb9aafdb2e881e7aa867d54fe_aux.main_ineq x1 hx1
