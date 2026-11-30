import Mathlib
open scoped BigOperators

/-! Cut of `L-goldbach-cut-beca9d61c71201cec1ceeb1b` by the size of the ambient interval: child 1 is the bounded
window `M ≤ 2`, child 2 is the tail `2+1 ≤ M`. -/

theorem Conjectures.Cuts.Cut6b0f2dfcbbff664e3787c706
    (h₁ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → x6 ≤ 2 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : (Fin (3 : ℕ) → ℕ) → Fin (4 : ℕ) → ℕ := fun (x13 : Fin (3 : ℕ) → ℕ) => ![x13 (0 : Fin (3 : ℕ)), x13 (0 : Fin (3 : ℕ)), x13 (1 : Fin (3 : ℕ)), x13 (2 : Fin (3 : ℕ))];                   have x14 : Finset ((Fin (3 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x10.product x11 | (2 : ℤ) * Polynomial.eval (↑(x14.1 (0 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (1 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (2 : Fin (3 : ℕ)))) x1 = x12 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (4 : ℕ))), x14.2 ≠ x13 x14.1 ∘ ⇑x15};                   ↑x14.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ))
    (h₂ : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 → 2+1 ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : (Fin (3 : ℕ) → ℕ) → Fin (4 : ℕ) → ℕ := fun (x13 : Fin (3 : ℕ) → ℕ) => ![x13 (0 : Fin (3 : ℕ)), x13 (0 : Fin (3 : ℕ)), x13 (1 : Fin (3 : ℕ)), x13 (2 : Fin (3 : ℕ))];                   have x14 : Finset ((Fin (3 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x10.product x11 | (2 : ℤ) * Polynomial.eval (↑(x14.1 (0 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (1 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (2 : Fin (3 : ℕ)))) x1 = x12 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (4 : ℕ))), x14.2 ≠ x13 x14.1 ∘ ⇑x15};                   ↑x14.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ)) :
    ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (3 : ℕ)) => x8;                   have x11 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x11 : Fin (4 : ℕ)) => x8;                   have x12 : (Fin (4 : ℕ) → ℕ) → ℤ := fun (x12 : Fin (4 : ℕ) → ℕ) => ∑ x13 : Fin (4 : ℕ), Polynomial.eval (↑(x12 x13)) x1;                   have x13 : (Fin (3 : ℕ) → ℕ) → Fin (4 : ℕ) → ℕ := fun (x13 : Fin (3 : ℕ) → ℕ) => ![x13 (0 : Fin (3 : ℕ)), x13 (0 : Fin (3 : ℕ)), x13 (1 : Fin (3 : ℕ)), x13 (2 : Fin (3 : ℕ))];                   have x14 : Finset ((Fin (3 : ℕ) → ℕ) × (Fin (4 : ℕ) → ℕ)) := {x14 ∈ x10.product x11 | (2 : ℤ) * Polynomial.eval (↑(x14.1 (0 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (1 : Fin (3 : ℕ)))) x1 + Polynomial.eval (↑(x14.1 (2 : Fin (3 : ℕ)))) x1 = x12 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (4 : ℕ))), x14.2 ≠ x13 x14.1 ∘ ⇑x15};                   ↑x14.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ if x1.natDegree = (3 : ℕ) then (5 : ℕ) else (4 : ℕ) := by
  intro P hdeg ε hε
  obtain ⟨c₁, hc₁, hb₁⟩ := h₁ P hdeg ε hε
  obtain ⟨c₂, hc₂, hb₂⟩ := h₂ P hdeg ε hε
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  intro M hM A hA
  by_cases hs : M ≤ 2
  · have h := hb₁ M hM hs A hA
    refine le_trans h ?_
    gcongr
    exact le_max_left _ _
  · have h3 : 2+1 ≤ M := by omega
    have h := hb₂ M hM h3 A hA
    refine le_trans h ?_
    gcongr
    exact le_max_right _ _
