import Mathlib

/-- Premise 2/2 of a cut of L-quadratic-primes-cut-15b89bc7f7148b012f092509.

For every `x1`, on the outer sum each `x2` lies in `Finset.Ioc x1 (2 * x1)`, so `x1 ≤ x2`.
The inner sums are indicator sums over the same finset, hence the left inner sum is the
(ℝ-valued) cardinality `c` of the fibre `{x3 | x3 ^ 2 + 1 = x2}` and the right inner sum is
`x2 * c`; termwise `x1 * c ≤ x2 * c` since `c ≥ 0`. -/
theorem Conjectures.Cuts.Taska0964c94836d664ab8636961 :
    ∀ (x1 : ℕ), (↑x1 * ∑ x2 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with Nat.Prime x2, ∑ x3 ∈ Finset.range ((2 : ℕ) * x1) with x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1, if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (1 : ℝ) else (0 : ℝ)) ≤ ∑ x2 ∈ Finset.Ioc x1 ((2 : ℕ) * x1) with Nat.Prime x2, ∑ x3 ∈ Finset.range ((2 : ℕ) * x1) with x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1, if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then ↑x2 else (0 : ℝ) := by
  intro x1
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x2 hx2
  have hx2' : x1 < x2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx2).1).1
  have hle : (x1 : ℝ) ≤ (x2 : ℝ) := by exact_mod_cast hx2'.le
  set A : Finset ℕ :=
    (Finset.range ((2 : ℕ) * x1)).filter (fun x3 => x3 ^ (2 : ℕ) + (1 : ℕ) < (2 : ℕ) * x1)
  have h1 : (∑ x3 ∈ A, if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (1 : ℝ) else (0 : ℝ)) =
      (↑(A.filter (fun x3 => x3 ^ (2 : ℕ) + (1 : ℕ) = x2)).card : ℝ) :=
    Finset.sum_boole _ _
  have h2 : (∑ x3 ∈ A, if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (x2 : ℝ) else (0 : ℝ)) =
      (x2 : ℝ) * (↑(A.filter (fun x3 => x3 ^ (2 : ℕ) + (1 : ℕ) = x2)).card : ℝ) := by
    have hstep : ∀ x3 : ℕ, (if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (x2 : ℝ) else (0 : ℝ)) =
        (x2 : ℝ) * (if x3 ^ (2 : ℕ) + (1 : ℕ) = x2 then (1 : ℝ) else (0 : ℝ)) := by
      intro x3; split_ifs <;> ring
    simp_rw [hstep, ← Finset.mul_sum, Finset.sum_boole]
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right hle (by positivity)
