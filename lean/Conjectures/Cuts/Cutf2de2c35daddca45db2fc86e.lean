import Mathlib

-- child 1 zh: 只对既是 4 的倍数又是 3 的倍数的 x4 给出同样的奇数表示密度下界。
-- child 1 en: The same odd-representation density lower bound for x4 divisible by both 4 and 3.
-- child 2 zh: 只对是 4 的倍数但不是 3 的倍数的 x4 给出同样的下界。
-- child 2 en: The same lower bound for x4 divisible by 4 but not by 3.

theorem Conjectures.Cuts.Cutf2de2c35daddca45db2fc86e
  (h₁ : have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (0 : ℕ) → x4 % (3 : ℕ) = (0 : ℕ) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card)
  (h₂ : have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (0 : ℕ) → x4 % (3 : ℕ) ≠ (0 : ℕ) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card) :
  (have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (0 : ℕ) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card) := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨C₁, hC₁, N₁, h₁'⟩ := h₁
  obtain ⟨C₂, hC₂, N₂, h₂'⟩ := h₂
  refine ⟨min C₁ C₂, lt_min hC₁ hC₂, max N₁ N₂, ?_⟩
  intro x4 hx4 hmod4 inst2 inst3
  have hnn : (0 : ℝ) ≤ ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)).card := by positivity
  have hstepA : (1 : ℝ) + min C₁ C₂ ≤ (1 : ℝ) + C₁ := by linarith [min_le_left C₁ C₂]
  have hstepB : (1 : ℝ) + min C₁ C₂ ≤ (1 : ℝ) + C₂ := by linarith [min_le_right C₁ C₂]
  by_cases h : x4 % (3 : ℕ) = (0 : ℕ)
  · exact le_trans (mul_le_mul_of_nonneg_right hstepA hnn)
      (h₁' x4 (le_trans (le_max_left N₁ N₂) hx4) hmod4 h)
  · exact le_trans (mul_le_mul_of_nonneg_right hstepB hnn)
      (h₂' x4 (le_trans (le_max_right N₁ N₂) hx4) hmod4 h)
