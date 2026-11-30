import Mathlib
import Conjectures.Cuts.Task032932b877f1bb8346a91b92

theorem Conjectures.Cuts.Task2ea01ae50519aa3649d5a962 :
    (∀ (x1 : Polynomial ℤ),   (4 : ℕ) ≤ x1.natDegree →     ∀ (x3 : ℝ),       (0 : ℝ) < x3 →         ∃ (x5 : ℝ),           (0 : ℝ) < x5 ∧             ∀ (x6 : ℕ),               (2 : ℕ) ≤ x6 →                 ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6,                   have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (x10 : Fin (4 : ℕ)) => x8;                   ↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12)) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12)) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card ≤ x5 * ↑x6 ^ x3 * ↑x8.card ^ (4 : ℕ)) := by
  change (∀ (x1 : Polynomial ℤ), (4 : ℕ) ≤ x1.natDegree → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℝ), (0 : ℝ) < x5 ∧ ∀ (x6 : ℕ), (2 : ℕ) ≤ x6 → ∀ x8 ⊆ Finset.Icc (1 : ℕ) x6, have x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8; (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤ x5 * (↑x6 : ℝ) ^ x3 * (↑x8.card : ℝ) ^ (4 : ℕ))
  classical
  intro x1 hx1 x3 hx3
  obtain ⟨C, hC, hbound⟩ := Conjectures.Cuts.Task032932b877f1bb8346a91b92 x1 hx1 x3 hx3
  refine ⟨C, hC, fun x6 hx6 x8 hx8 => ?_⟩
  let x10 : Finset (Fin (4 : ℕ) → ℕ) := Fintype.piFinset fun (_ : Fin (4 : ℕ)) => x8
  have hsub :
      {x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2} ⊆
      {x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2} := by
    intro z hz
    obtain ⟨hmem, hsum, _hdisj, hex⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hmem, hsum, hex⟩
  have hle :
      (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ (∀ (x12 x13 : Fin (4 : ℕ)), x11.1 x12 ≠ x11.2 x13) ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card : ℝ) ≤
      (↑{x11 ∈ x10.product x10 | ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.1 x12) : ℤ) x1 = ∑ x12 : Fin (4 : ℕ), Polynomial.eval (↑(x11.2 x12) : ℤ) x1 ∧ ∃ (x12 : Fin (4 : ℕ) × Fin (4 : ℕ)) (x13 : Fin (4 : ℕ) × Fin (4 : ℕ)), x12.1 ≠ x12.2 ∧ x13.1 ≠ x13.2 ∧ x11.1 x12.1 * x11.1 x12.2 = x11.2 x13.1 * x11.2 x13.2}.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans hle (hbound x6 hx6 x8 hx8)
