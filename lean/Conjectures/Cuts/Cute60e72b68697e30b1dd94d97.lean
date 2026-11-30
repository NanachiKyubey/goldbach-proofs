import Mathlib

-- child 1 zh: 对同一正参数成立零界情形
-- child 1 en: zero-bound case for the same positive parameter
-- child 2 zh: 对同一正参数成立正界情形
-- child 2 en: positive-bound case for the same positive parameter

theorem Conjectures.Cuts.Cute60e72b68697e30b1dd94d97
    (h₁ : ∀ d : ℝ, 0 < d → ∀ B : ℕ, B = 0 →
      let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301)) (w n))
      ∃ x > B, middle x ≤ (1 - d) * (x : ℝ) * Real.log (x : ℝ))
    (h₂ : ∀ d : ℝ, 0 < d → ∀ B : ℕ, B ≠ 0 →
      let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301)) (w n))
      ∃ x > B, middle x ≤ (1 - d) * (x : ℝ) * Real.log (x : ℝ)) :
    (let w := fun (n p : ℕ) => (((n^2+1).factorization p : ℕ) : ℝ) * Real.log (p:ℝ); let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x < p ∧ p^100000 ≤ n^132301)) (w n)); ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ x : ℕ, B < x ∧ middle x ≤ (1-d)*(x:ℝ)*Real.log (x:ℝ)) := by
  dsimp only
  refine ⟨1, by norm_num, ?_⟩
  intro B
  by_cases h : B = 0
  · exact h₁ 1 (by norm_num) B h
  · exact h₂ 1 (by norm_num) B h
