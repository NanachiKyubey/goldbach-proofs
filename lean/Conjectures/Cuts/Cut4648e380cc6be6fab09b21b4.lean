import Mathlib

-- child 1 zh: 冻结的均匀低表示例外界，附加限制：允许移位 e 不大于 1。
-- child 1 en: The frozen uniform low-representation exceptional bound with shift restricted to e at most 1.
-- child 2 zh: 同一例外界，附加限制：允许移位 e 严格大于 1。
-- child 2 en: The same exceptional bound with shift restricted to e greater than 1.

theorem Conjectures.Cuts.Cut4648e380cc6be6fab09b21b4
    (h₁ : (let G : ℕ → ℕ := fun m : ℕ => {p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card;
      ∃ (c C : ℝ), (0 : ℝ) < c ∧ (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ X ≥ T,
        ∀ e ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X / (2 : ℕ)), e ≤ 1 →
          ↑{n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧ ↑(G (n - (2 : ℕ) ^ e)) < c * ↑X / Real.log ↑X ^ (2 : ℕ)}.card ≤
            C * ↑X ^ (37 / 50 : ℝ)))
    (h₂ : (let G : ℕ → ℕ := fun m : ℕ => {p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card;
      ∃ (c C : ℝ), (0 : ℝ) < c ∧ (0 : ℝ) < C ∧ ∃ (T : ℕ), ∀ X ≥ T,
        ∀ e ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) X / (2 : ℕ)), 1 < e →
          ↑{n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧ ↑(G (n - (2 : ℕ) ^ e)) < c * ↑X / Real.log ↑X ^ (2 : ℕ)}.card ≤
            C * ↑X ^ (37 / 50 : ℝ))) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, ∀ x7 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x5 / (2 : ℕ)), ↑{x9 ∈ Finset.Ico x5 ((2 : ℕ) * x5) | Even x9 ∧ ↑(x1 (x9 - (2 : ℕ) ^ x7)) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) := by
  intro G
  dsimp only at h₁ h₂
  obtain ⟨c₁, C₁, hc₁, hC₁, T₁, hF₁⟩ := h₁
  obtain ⟨c₂, C₂, hc₂, hC₂, T₂, hF₂⟩ := h₂
  have hCpos : (0 : ℝ) < max C₁ C₂ := lt_of_lt_of_le hC₁ (le_max_left C₁ C₂)
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, hCpos, max T₁ T₂, ?_⟩
  intro X hX e he
  have hX₁ : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hX₂ : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have hlog : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 : ℕ) := sq_nonneg _
  have hfac₁ : min c₁ c₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 : ℕ) ≤
      c₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 : ℕ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (Nat.cast_nonneg X)) hlog
  have hfac₂ : min c₁ c₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 : ℕ) ≤
      c₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 : ℕ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg X)) hlog
  by_cases hcase : e ≤ 1
  · have hb := hF₁ X hX₁ e he hcase
    have hsub : ({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
        ↑(G (n - (2 : ℕ) ^ e)) < min c₁ c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)} : Finset ℕ) ⊆
        ({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
          ↑(G (n - (2 : ℕ) ^ e)) < c₁ * ↑X / Real.log ↑X ^ (2 : ℕ)} : Finset ℕ) := by
      intro n hn
      obtain ⟨hmem, hEven, hlt⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hmem, hEven, lt_of_lt_of_le hlt hfac₁⟩
    have hcard : (({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
        ↑(G (n - (2 : ℕ) ^ e)) < min c₁ c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℕ) : ℝ) ≤
        (({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
          ↑(G (n - (2 : ℕ) ^ e)) < c₁ * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
      (Real.rpow_nonneg (Nat.cast_nonneg X) _)))
  · have hcase₂ : 1 < e := lt_of_not_ge hcase
    have hb := hF₂ X hX₂ e he hcase₂
    have hsub : ({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
        ↑(G (n - (2 : ℕ) ^ e)) < min c₁ c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)} : Finset ℕ) ⊆
        ({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
          ↑(G (n - (2 : ℕ) ^ e)) < c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)} : Finset ℕ) := by
      intro n hn
      obtain ⟨hmem, hEven, hlt⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hmem, hEven, lt_of_lt_of_le hlt hfac₂⟩
    have hcard : (({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
        ↑(G (n - (2 : ℕ) ^ e)) < min c₁ c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℕ) : ℝ) ≤
        (({n ∈ Finset.Ico X ((2 : ℕ) * X) | Even n ∧
          ↑(G (n - (2 : ℕ) ^ e)) < c₂ * ↑X / Real.log ↑X ^ (2 : ℕ)}.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hb.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂)
      (Real.rpow_nonneg (Nat.cast_nonneg X) _)))
