import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-! Ordered factorizations and the tuple expansion of a Dirichlet convolution. -/

namespace Goldbach

open Finset

/-- The ordered `j`-tuples of positive naturals with product `m`. The finset is empty at `m = 0`,
as for `Nat.divisorsAntidiagonal`. -/
def orderedFactorizations (j m : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j ↦ m.divisors).filter fun t ↦ (∏ i, t i) = m ∧ m ≠ 0

theorem mem_orderedFactorizations {j m : ℕ} {t : Fin j → ℕ} :
    t ∈ orderedFactorizations j m ↔ (∏ i, t i) = m ∧ m ≠ 0 := by
  rw [orderedFactorizations, mem_filter]
  refine ⟨And.right, fun ht ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ht⟩⟩
  refine Nat.mem_divisors.mpr ⟨?_, ht.2⟩
  rw [← ht.1]
  exact dvd_prod_of_mem t (mem_univ i)

theorem mem_divisors_of_mem_orderedFactorizations {j m : ℕ} {t : Fin j → ℕ}
    (ht : t ∈ orderedFactorizations j m) (i : Fin j) : t i ∈ m.divisors :=
  Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i

/-- Evaluating a Dirichlet convolution of `j` factors amounts to summing over ordered `j`-tuples. -/
theorem prod_arithmeticFunction_apply {R : Type*} [CommSemiring R] {j : ℕ}
    (f : Fin j → ArithmeticFunction R) (m : ℕ) :
    (∏ i, f i) m = ∑ t ∈ orderedFactorizations j m, ∏ i, f i (t i) := by
  induction j generalizing m with
  | zero =>
    by_cases hm : m = 1
    · have hset : orderedFactorizations 0 m = {fun i : Fin 0 ↦ Fin.elim0 i} := by
        ext t
        simp [mem_orderedFactorizations, hm, Subsingleton.elim t (fun i : Fin 0 ↦ Fin.elim0 i)]
      rw [hset]
      simp [hm]
    · have hset : orderedFactorizations 0 m = ∅ := by
        ext t
        simp [mem_orderedFactorizations, Ne.symm hm]
      simp [hm, hset]
  | succ j ih =>
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
    simp_rw [ih (fun i : Fin j ↦ f i.succ), mul_sum]
    rw [sum_sigma' m.divisorsAntidiagonal (fun p ↦ orderedFactorizations j p.2)
      (fun p t ↦ f 0 p.1 * ∏ i : Fin j, f i.succ (t i))]
    refine sum_nbij' (fun p : Σ _ : ℕ × ℕ, Fin j → ℕ ↦ Fin.cons p.1.1 p.2)
      (fun t ↦ ⟨(t 0, ∏ i : Fin j, t i.succ), Fin.tail t⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, ht⟩ := mem_sigma.mp hp
      obtain ⟨hp, hm⟩ := Nat.mem_divisorsAntidiagonal.mp hp
      obtain ⟨ht, _⟩ := mem_orderedFactorizations.mp ht
      exact mem_orderedFactorizations.mpr ⟨by rw [Fin.prod_cons, ht, hp], hm⟩
    · intro t ht
      obtain ⟨ht, hm⟩ := mem_orderedFactorizations.mp ht
      rw [Fin.prod_univ_succ] at ht
      refine mem_sigma.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨ht, hm⟩,
        mem_orderedFactorizations.mpr ⟨rfl, ?_⟩⟩
      exact right_ne_zero_of_mul (ht ▸ hm)
    · intro p hp
      have ht := (mem_orderedFactorizations.mp (mem_sigma.mp hp).2).1
      rcases p with ⟨⟨a, b⟩, t⟩
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] at *
      rw [ht]
    · intro t _
      exact Fin.cons_self_tail t
    · intro p _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

/-- The `j`-th convolution power of zeta counts the ordered `j`-fold factorizations. -/
theorem zeta_pow_apply_eq_card_orderedFactorizations (j m : ℕ) :
    (ArithmeticFunction.zeta ^ j) m = (orderedFactorizations j m).card := by
  calc
    _ = (∏ _i : Fin j, ArithmeticFunction.zeta) m := by simp
    _ = ∑ t ∈ orderedFactorizations j m, ∏ i, ArithmeticFunction.zeta (t i) :=
      prod_arithmeticFunction_apply _ _
    _ = _ := by
      rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro t ht
      exact prod_eq_one fun i _ ↦ ArithmeticFunction.zeta_apply_ne
        (Nat.pos_of_mem_divisors (mem_divisors_of_mem_orderedFactorizations ht i)).ne'

end Goldbach
