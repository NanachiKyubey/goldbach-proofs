import Mathlib

-- child 1 zh: 上界只对模 8 余 2 的偶数成立：奇数中二素数幂表示与三素数幂表示的计数之和有线性余量。
-- child 1 en: The bound is asserted only for integers congruent to two modulo eight: the sum of the two-prime-power and three-prime-power representation counts of the odd numbers has a linear surplus.
-- child 2 zh: 上界只对模 8 不余 2 的偶数成立，即模 8 余 6 的情形。
-- child 2 en: The bound is asserted only for integers not congruent to two modulo eight, that is the class six modulo eight.

theorem Conjectures.Cuts.Cut41c11ec1eafb100775f54a66
  (h₁ : by
    classical
    exact have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (2 : ℕ) → x4 % (8 : ℕ) = (2 : ℕ) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card)
  (h₂ : by
    classical
    exact have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (2 : ℕ) → ¬(x4 % (8 : ℕ) = (2 : ℕ)) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card) :
  (by
    classical
    exact have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ x4 ≥ x3, x4 % (4 : ℕ) = (2 : ℕ) → ∀ [x7 : DecidablePred (x1 (2 : ℕ))] [x8 : DecidablePred (x1 (3 : ℕ))], have x9 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4); ((1 : ℝ) + x2) * ↑x9.card ≤ ↑(Finset.filter (x1 (2 : ℕ)) x9).card + ↑(Finset.filter (x1 (3 : ℕ)) x9).card) := by
  classical
  dsimp only at h₁ h₂ ⊢
  obtain ⟨c₁, hc₁, T₁, h₁'⟩ := h₁
  obtain ⟨c₂, hc₂, T₂, h₂'⟩ := h₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max T₁ T₂, ?_⟩
  intro x4 hx4 hmod x7 x8
  have hcard : (0 : ℝ) ≤ ↑(Finset.filter Odd (Finset.Ioo (0 : ℕ) x4)).card := Nat.cast_nonneg _
  by_cases hc : x4 % (8 : ℕ) = (2 : ℕ)
  · have hb := @h₁' x4 ((le_max_left T₁ T₂).trans hx4) hmod hc x7 x8
    have hstep : (1 : ℝ) + min c₁ c₂ ≤ 1 + c₁ := by linarith [min_le_left c₁ c₂]
    exact le_trans (mul_le_mul_of_nonneg_right hstep hcard) hb
  · have hb := @h₂' x4 ((le_max_right T₁ T₂).trans hx4) hmod hc x7 x8
    have hstep : (1 : ℝ) + min c₁ c₂ ≤ 1 + c₂ := by linarith [min_le_right c₁ c₂]
    exact le_trans (mul_le_mul_of_nonneg_right hstep hcard) hb
