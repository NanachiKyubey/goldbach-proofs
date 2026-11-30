import Mathlib

/-- Refutation of L-quadratic-primes-cut-97bd2ea567bd330d232971c5 (premise 2/2 of the cut of
L-quadratic-primes-middle-prime-saving).  The quantified statement is FALSE: `x1` ranges over
all positive reals, and for `x1 > 1` the right-hand side `(1 - x1) * x7 * log x7` is strictly
negative for every admissible `x7` (the premise `x3 ≠ 0` forces `x7 ≥ 2`), while the middle
mass on the left is a sum of non-negative terms. -/

private lemma term_nonneg {n p : ℕ} (hp : p ∈ (n ^ 2 + 1).primeFactors) :
    (0 : ℝ) ≤ (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  have h2 : 2 ≤ p := Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)
  have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h2)
  exact Real.log_nonneg h1

private lemma middle_nonneg (m : ℕ) :
    (0 : ℝ) ≤ ∑ n ∈ Finset.Ioc m ((2 : ℕ) * m),
      (((n ^ (2 : ℕ) + (1 : ℕ)).primeFactors).filter
        (fun p => m < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ))).sum
        (fun p => (((n ^ (2 : ℕ) + (1 : ℕ)).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
  refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun p hp => ?_))
  exact term_nonneg (Finset.mem_filter.mp hp).1

/-- The middle mass is non-negative, so no admissible `x7` can satisfy the bound once
`x1 > 1`. -/
theorem refutation_of_one_lt {x1 : ℝ} (hx1 : 1 < x1) {x3 x7 : ℕ} (hx3 : x3 ≠ 0) (hx7 : x3 < x7) :
    ¬ ((∑ n ∈ Finset.Ioc x7 ((2 : ℕ) * x7),
        (((n ^ (2 : ℕ) + (1 : ℕ)).primeFactors).filter
          (fun p => x7 < p ∧ p ^ (100000 : ℕ) ≤ n ^ (132301 : ℕ))).sum
          (fun p => (((n ^ (2 : ℕ) + (1 : ℕ)).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)))
      ≤ ((1 : ℝ) - x1) * ↑x7 * Real.log ↑x7) := by
  intro hle
  have hx7r : (2 : ℝ) ≤ (x7 : ℝ) := by
    have : 2 ≤ x7 := by omega
    exact_mod_cast this
  have hlog : 0 < Real.log (x7 : ℝ) := Real.log_pos (by linarith)
  have hpos : (0 : ℝ) < (x7 : ℝ) := by linarith
  have hrhs : ((1 : ℝ) - x1) * (x7 : ℝ) * Real.log (x7 : ℝ) < 0 := by
    have hneg : ((1 : ℝ) - x1) < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hpos) hlog
  have hlhs := middle_nonneg x7
  linarith

/-- The negation of the posted statement, verbatim. -/
theorem refutation :
    ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ),       x3 ≠ (0 : ℕ) →
        have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ↑((x5 ^ (2 : ℕ) + (1 : ℕ)).factorization x6) * Real.log ↑x6;
        have x6 : ℕ → ℝ := fun (x6 : ℕ) => ∑ x7 ∈ Finset.Ioc x6 ((2 : ℕ) * x6), {x8 ∈ (x7 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x6 < x8 ∧ x8 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ)}.sum (x5 x7);
        ∃ x7 > x3, x6 x7 ≤ ((1 : ℝ) - x1) * ↑x7 * Real.log ↑x7) := by
  intro h
  have h1 := h 2 (by norm_num) 1 (by omega)
  dsimp only at h1
  obtain ⟨x7, hx7, hle⟩ := h1
  exact refutation_of_one_lt (by norm_num : (1 : ℝ) < 2) (by omega : (1 : ℕ) ≠ 0) hx7 hle

theorem Conjectures.Cuts.Refute4a32f451a8a954d32472f83a : ¬ (∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ),       x3 ≠ (0 : ℕ) →         have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ↑((x5 ^ (2 : ℕ) + (1 : ℕ)).factorization x6) * Real.log ↑x6;         have x6 : ℕ → ℝ := fun (x6 : ℕ) => ∑ x7 ∈ Finset.Ioc x6 ((2 : ℕ) * x6), {x8 ∈ (x7 ^ (2 : ℕ) + (1 : ℕ)).primeFactors | x6 < x8 ∧ x8 ^ (100000 : ℕ) ≤ x7 ^ (132301 : ℕ)}.sum (x5 x7);         ∃ x7 > x3, x6 x7 ≤ ((1 : ℝ) - x1) * ↑x7 * Real.log ↑x7) := by
  first
  | exact refutation
  | exact refutation_of_one_lt
  | exact middle_nonneg
  | exact term_nonneg
