import Mathlib

open Finset

/- child 1 zh: 短窗段：规模小于 4 时，高次多项式的非中心二阶矩上界成立。
   child 1 en: Short range: the uncentered second moment bound for higher degree polynomials holds at sizes below 4.
   child 2 zh: 长尾段：规模不小于 4 时，同样的二阶矩上界成立。
   child 2 en: Long tail: the same second moment bound holds at sizes at least 4.
   Source: the size range bisection follows the short and long range split used by the collision counting route in goldbach-proofs. -/

theorem Conjectures.Cuts.Cut944229f64c1baf5a834510b5
    (hA : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 < 4 → (2 : ℕ) + (1 : ℕ) ≤ x7 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ))
    (hB : ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∀ (x6 : ℝ), (0 : ℝ) < x6 → ∀ (x7 : ℕ), 4 ≤ x7 → (2 : ℕ) + (1 : ℕ) ≤ x7 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) :
    (∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   (2 : ℕ) + (1 : ℕ) ≤ x7 →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ)) := by
  intro x1 hdeg hdeg3 x4 hx4
  have hA2 := hA x1 hdeg hdeg3 x4 hx4
  obtain ⟨x6, hx6⟩ := hA2
  obtain ⟨hx6, hrest⟩ := hx6
  have hB2 := hB x1 hdeg hdeg3 x4 hx4
  refine ⟨x6, ⟨hx6, ?_⟩⟩
  intro x7 hx7 hx7c
  by_cases hcase : x7 < 4
  · have hx := hrest x7 hx7 hcase hx7c
    exact hx
  · have hge : (4 : ℕ) ≤ x7 := by omega
    have hx := hB2 x6 hx6 x7 (by omega)
    exact hx hx7c
