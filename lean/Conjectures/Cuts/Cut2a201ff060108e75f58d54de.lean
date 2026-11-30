import Mathlib

-- child 1 zh: 哥德巴赫例外集：倍区间内表示数为零的偶数至多 C₁X^(37/50)。
-- child 1 en: Goldbach exceptional set: even targets in the dyadic window whose representation count vanishes are at most C₁X^(37/50).
-- child 2 zh: 少表示集：表示数非零但低于 cX/(log X)² 的偶数至多 C₂X^(37/50)。
-- child 2 en: Sparse small-representation set: even targets with a nonzero representation count below cX/(log X)² are at most C₂X^(37/50).

theorem Conjectures.Cuts.Cut2a201ff060108e75f58d54de
    (h₁ : ∃ (C₁ : ℝ), (0 : ℝ) < C₁ ∧ ∃ (T₁ : ℕ), ∀ (X : ℕ), T₁ ≤ X → Even X →
      ↑({m ∈ Finset.Ico (X / (2 : ℕ)) ((2 : ℕ) * X) | Even m ∧
        ({p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card) = 0}).card
        ≤ C₁ * ↑X ^ (37 / 50 : ℝ))
    (h₂ : ∃ (c : ℝ) (C₂ : ℝ), (0 : ℝ) < c ∧ (0 : ℝ) < C₂ ∧ ∃ (T₂ : ℕ), ∀ (X : ℕ), T₂ ≤ X → Even X →
      ↑({m ∈ Finset.Ico (X / (2 : ℕ)) ((2 : ℕ) * X) | Even m ∧
        0 < ({p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card) ∧
        ↑({p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card)
          < c * ↑X / Real.log ↑X ^ (2 : ℕ)}).card
        ≤ C₂ * ↑X ^ (37 / 50 : ℝ)) :
    (have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ)) := by
  classical
  obtain ⟨C₁, hC₁, T₁, hF₁⟩ := h₁
  obtain ⟨c, C₂, hc, hC₂, T₂, hF₂⟩ := h₂
  refine ⟨c, C₁ + C₂, hc, by linarith, max T₁ T₂, ?_⟩
  intro X hX hEven
  let G : ℕ → ℕ := fun m => ({p ∈ Finset.Icc (2 : ℕ) m | Nat.Prime p ∧ Nat.Prime (m - p)}.card)
  let S : Finset ℕ := Finset.Ico (X / (2 : ℕ)) ((2 : ℕ) * X)
  let bad : Finset ℕ := S.filter (fun m => Even m ∧ ↑(G m) < c * ↑X / Real.log ↑X ^ (2 : ℕ))
  let zero : Finset ℕ := S.filter (fun m => Even m ∧ (G m) = 0)
  let small : Finset ℕ := S.filter (fun m => Even m ∧ 0 < (G m) ∧ ↑(G m) < c * ↑X / Real.log ↑X ^ (2 : ℕ))
  change ((bad.card : ℕ) : ℝ) ≤ (C₁ + C₂) * ↑X ^ (37 / 50 : ℝ)
  have hX₁ : T₁ ≤ X := (le_max_left T₁ T₂).trans hX
  have hX₂ : T₂ ≤ X := (le_max_right T₁ T₂).trans hX
  have hb₁ : ((zero.card : ℕ) : ℝ) ≤ C₁ * ↑X ^ (37 / 50 : ℝ) := hF₁ X hX₁ hEven
  have hb₂ : ((small.card : ℕ) : ℝ) ≤ C₂ * ↑X ^ (37 / 50 : ℝ) := hF₂ X hX₂ hEven
  have hsub : bad ⊆ zero ∪ small := by
    intro m hm
    simp only [bad, zero, small, Finset.mem_filter, Finset.mem_union] at hm ⊢
    obtain ⟨hmem, hEvenm, hlt⟩ := hm
    by_cases hz : G m = 0
    · exact Or.inl ⟨hmem, hEvenm, hz⟩
    · exact Or.inr ⟨hmem, hEvenm, Nat.pos_of_ne_zero hz, hlt⟩
  have hcard : ((bad.card : ℕ) : ℝ) ≤ ((zero.card : ℕ) : ℝ) + ((small.card : ℕ) : ℝ) := by
    have h1 : bad.card ≤ (zero ∪ small).card := Finset.card_le_card hsub
    have h2 : (zero ∪ small).card ≤ zero.card + small.card := Finset.card_union_le zero small
    exact_mod_cast le_trans h1 h2
  calc ((bad.card : ℕ) : ℝ) ≤ ((zero.card : ℕ) : ℝ) + ((small.card : ℕ) : ℝ) := hcard
    _ ≤ C₁ * ↑X ^ (37 / 50 : ℝ) + C₂ * ↑X ^ (37 / 50 : ℝ) := add_le_add hb₁ hb₂
    _ = (C₁ + C₂) * ↑X ^ (37 / 50 : ℝ) := by rw [add_mul]
