import Mathlib

-- child 1 zh: 有限窗口 x4 ≤ 10^7 内该估计自动成立
-- child 1 en: the estimate holds automatically on the finite window x4 ≤ 10^7
-- child 2 zh: 10^7 之后的无界尾段该估计成立
-- child 2 en: the estimate holds on the unbounded tail x4 > 10^7


theorem Conjectures.Cuts.Cut716db121643adce9396c373e
    (h₁ : (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3, x4 ≤ (10000000 : ℕ) →         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ))) (h₂ : (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3, (10000000 : ℕ) < x4 →         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ))) : (let x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : Fin (x2 + (1 : ℕ))) (x4 : Fin x1 → Fin (x2 + (1 : ℕ))), Nat.Prime (↑x3 : ℕ) ∧ x2 = (↑x3 : ℕ) + ∑ x5 : Fin x1, (2 : ℕ) ^ ((↑(x4 x5) : ℕ) + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           have x7 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);           ((1 : ℝ) + x2) * (↑{x8 ∈ x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) ≤ (↑{x8 ∈ Finset.filter (x1 (2 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ) + (↑{x8 ∈ Finset.filter (x1 (3 : ℕ)) x7 | x8 % (4 : ℕ) = (1 : ℕ)}.card : ℝ)) := by
  dsimp only at h₁ h₂ ⊢
  obtain ⟨x2a, hposa, x3a, ha⟩ := h₁
  obtain ⟨x2b, hposb, x3b, hb⟩ := h₂
  have hA : (1 : ℝ) + min x2a x2b ≤ 1 + x2a := by linarith [min_le_left x2a x2b]
  have hB : (1 : ℝ) + min x2a x2b ≤ 1 + x2b := by linarith [min_le_right x2a x2b]
  refine ⟨min x2a x2b, lt_min hposa hposb, max x3a x3b, ?_⟩
  intro x4 hx4 hEven
  by_cases hcut : x4 ≤ (10000000 : ℕ)
  · exact le_trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) (ha x4 (le_trans (le_max_left x3a x3b) hx4) hcut hEven)
  · exact le_trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)) (hb x4 (le_trans (le_max_right x3a x3b) hx4) (Nat.lt_of_not_ge hcut) hEven)
