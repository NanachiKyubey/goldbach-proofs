import Mathlib

-- child 1 zh: 偶数尺度情形
-- child 1 en: even-scale case
-- child 2 zh: 奇数尺度情形
-- child 2 en: odd-scale case

theorem Conjectures.Cuts.Cut41f290cb028bf2fd6fd26d6e
    (h₁ : let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let band := fun (x : ℕ) (first : Bool) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧
            (if first then p ^ 20 ≤ n ^ 23 else n ^ 23 < p ^ 20))) (w n))
      ∃ X : ℕ, ∀ x ≥ X, Even x → band x true ≤ (46 / 100 : ℝ) * x * Real.log (x : ℝ))
    (h₂ : let w := fun (n p : ℕ) => (((n ^ 2 + 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)
      let band := fun (x : ℕ) (first : Bool) => Finset.sum (Finset.Ioc x (2 * x))
        (fun n => Finset.sum ((n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ p ^ 100000 ≤ n ^ 132301 ∧
            (if first then p ^ 20 ≤ n ^ 23 else n ^ 23 < p ^ 20))) (w n))
      ∃ X : ℕ, ∀ x ≥ X, Odd x → band x true ≤ (46 / 100 : ℝ) * x * Real.log (x : ℝ)) :
    (let w := fun (n p : ℕ) => (((n^2+1).factorization p : ℕ) : ℝ) * Real.log (p:ℝ); let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x < p ∧ p^100000 ≤ n^132301)) (w n)); let band := fun (x:ℕ) (first:Bool) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x<p ∧ p^100000≤n^132301 ∧ (if first then p^20≤n^23 else n^23<p^20))) (w n)); ∃ X:ℕ,∀ x≥X,band x true≤(46/100:ℝ)*x*Real.log (x:ℝ)) := by
  dsimp only
  obtain ⟨X₁, hX₁⟩ := h₁
  obtain ⟨X₂, hX₂⟩ := h₂
  dsimp only at hX₁ hX₂
  refine ⟨max X₁ X₂, ?_⟩
  intro x hx
  by_cases he : Even x
  · exact hX₁ x ((le_max_left X₁ X₂).trans hx) he
  · exact hX₂ x ((le_max_right X₁ X₂).trans hx) (Nat.not_even_iff_odd.mp he)
