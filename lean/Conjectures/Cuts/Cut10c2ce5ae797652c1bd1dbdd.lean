import Mathlib

-- child 1 zh: 零界情形
-- child 1 en: zero-bound case
-- child 2 zh: 正界情形
-- child 2 en: positive-bound case

theorem Conjectures.Cuts.Cut10c2ce5ae797652c1bd1dbdd
    (h₁ : ∀ B : ℕ, B = 0 →
      let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let band := fun (x : ℕ) (first : Bool) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧
            (if first then p ^ 20 ≤ n ^ 23 else n ^ 23 < p ^ 20))) (w n))
      ∃ x > B, band x false ≤ (53 / 100 : ℝ) * x * Real.log (x : ℝ))
    (h₂ : ∀ B : ℕ, B ≠ 0 →
      let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let band := fun (x : ℕ) (first : Bool) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧
            (if first then p ^ 20 ≤ n ^ 23 else n ^ 23 < p ^ 20))) (w n))
      ∃ x > B, band x false ≤ (53 / 100 : ℝ) * x * Real.log (x : ℝ)) :
    (let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
     let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2 * x))
       (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
         (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301)) (w n))
     let band := fun (x : ℕ) (first : Bool) => Finset.sum (Finset.Ioc x (2 * x))
       (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
         (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧
           (if first then p ^ 20 ≤ n ^ 23 else n ^ 23 < p ^ 20))) (w n))
     ∀ B : ℕ, ∃ x > B, band x false ≤ (53 / 100 : ℝ) * x * Real.log (x : ℝ)) := by
  dsimp only
  intro B
  by_cases h : B = 0
  · exact h₁ B h
  · exact h₂ B h
