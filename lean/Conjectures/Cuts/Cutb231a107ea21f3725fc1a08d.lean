import Mathlib

-- child 1 en: Uniform abc height bound on primitive square triples when both the hypotenuse root and leg difference square are squarefree.
-- child 1 zh: 当斜边平方根与平方差均为无平方因子数时本原平方三元组的一致 abc 高度界。
-- child 2 en: Uniform abc height bound on primitive square triples when the hypotenuse root or leg difference square has a repeated prime factor.
-- child 2 zh: 当斜边平方根或平方差含有重复素因子时本原平方三元组的一致 abc 高度界。
theorem Conjectures.Cuts.Cutb231a107ea21f3725fc1a08d
    (h₁ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id;
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ),
        (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 →
        Squarefree x6 ∧ Squarefree (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) →
        Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4)
    (h₂ : have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id;
      ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ),
        (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 →
        ¬(Squarefree x6 ∧ Squarefree (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ))) →
        Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => x1.primeFactors.prod id; ∀ (x2 : ℝ), (0 : ℝ) < x2 → ∃ (x4 : ℝ), ∀ (x5 x6 : ℕ), (0 : ℕ) < x5 → x5 < x6 → x5.Coprime x6 → Real.log ↑(x6 ^ (2 : ℕ)) ≤ ((1 : ℝ) + x2) * Real.log ↑(x1 (x5 ^ (2 : ℕ) * (x6 ^ (2 : ℕ) - x5 ^ (2 : ℕ)) * x6 ^ (2 : ℕ))) + x4) := by
  dsimp only at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨C₁, hC₁⟩ := h₁ ε hε
  obtain ⟨C₂, hC₂⟩ := h₂ ε hε
  refine ⟨max C₁ C₂, fun u v hu huv hcop => ?_⟩
  by_cases hsf : Squarefree v ∧ Squarefree (v ^ 2 - u ^ 2)
  · linarith [hC₁ u v hu huv hcop hsf, le_max_left C₁ C₂]
  · linarith [hC₂ u v hu huv hcop hsf, le_max_right C₁ C₂]
