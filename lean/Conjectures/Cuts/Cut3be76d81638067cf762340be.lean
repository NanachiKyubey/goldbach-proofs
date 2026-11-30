import Mathlib

-- child 1 zh: 在短窗区间的上半段 [X+X/8, X+X/4) 上，数字不匹配族的例外偶数计数不超过 C·(1+H/8)^(1−δ)。
-- child 1 en: Upper-half bound on the short window: exceptional even counts in the digital-mismatch family are at most C times (1+H/8)^(1-delta).
-- child 2 zh: 在短窗区间的下半段 [X, X+X/8) 上，同一例外偶数计数不超过同一幂节省界。
-- child 2 en: Lower-half bound on the short window: the same exceptional even count obeys the same power-saving bound.

theorem Conjectures.Cuts.Cut3be76d81638067cf762340be
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ D : ℕ → Finset ℕ, (∀ i < k, D i ⊆ Finset.range b ∧ 2 ≤ (D i).card) → ((((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C*(1+((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)).card : ℝ)^(1-δ))
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ∀ D : ℕ → Finset ℕ, (∀ i < k, D i ⊆ Finset.range b ∧ 2 ≤ (D i).card) → ((((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C*(1+((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)).card : ℝ)^(1-δ)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ x3 < (1 : ℝ) ∧ (0 : ℝ) < x4 ∧ ∀ (x5 : ℕ) (x6 : ℕ → Finset ℕ), (∀ x7 < x5, x6 x7 ⊆ Finset.range x1 ∧ (2 : ℕ) ≤ (x6 x7).card) → ↑{x8 ∈ {x8 ∈ Finset.Ico (x1 ^ x5 / (2 : ℕ)) ((3 : ℕ) * x1 ^ x5 / (4 : ℕ)) | ∀ x9 < x5, x8 / x1 ^ x9 % x1 ∈ x6 x9} | Even x8 ∧ ¬∃ x9 ∈ Finset.range (x8 + (1 : ℕ)), Nat.Prime x9 ∧ Nat.Prime (x8 - x9)}.card ≤ x4 * ((1 : ℝ) + ↑{x8 ∈ Finset.Ico (x1 ^ x5 / (2 : ℕ)) ((3 : ℕ) * x1 ^ x5 / (4 : ℕ)) | ∀ x9 < x5, x8 / x1 ^ x9 % x1 ∈ x6 x9}.card) ^ ((1 : ℝ) - x3)) := by
  classical
  intro b hb
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, hk₁⟩ := h₁ b hb
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, hk₂⟩ := h₂ b hb
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, ?_⟩
  intro k D hD
  set S := ((Finset.Ico (b^k/2) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)) with hS
  set S1 := ((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)) with hS1
  set S2 := ((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D i)) with hS2
  have hunion : S = S1 ∪ S2 := by
    ext n
    simp only [hS, hS1, hS2, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hd⟩
      by_cases h : n < 5*b^k/8
      · exact Or.inl ⟨⟨hlo, h⟩, hd⟩
      · exact Or.inr ⟨⟨by omega, hhi⟩, hd⟩
    · rintro (⟨⟨hlo, hlt⟩, hd⟩ | ⟨⟨hlo, hhi⟩, hd⟩)
      · exact ⟨⟨hlo, by omega⟩, hd⟩
      · exact ⟨⟨by omega, hhi⟩, hd⟩
  have hsplit : S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))) = S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))) ∪ S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p))) := by
    rw [hunion, Finset.filter_union]
  have hcard : (S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card ≤ (S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card + (S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : ((S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ ((S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) + ((S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) := by
    exact_mod_cast hcard
  have hS1sub : S1 ⊆ S := by
    rw [hunion]; exact Finset.subset_union_left
  have hS2sub : S2 ⊆ S := by
    rw [hunion]; exact Finset.subset_union_right
  have b1 := hk₁ k D hD
  have b2 := hk₂ k D hD
  have hb1non : (0:ℝ) ≤ 1 + (S1.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S1.card; linarith
  have hb2non : (0:ℝ) ≤ 1 + (S2.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S2.card; linarith
  have hS1le : 1 + (S1.card:ℝ) ≤ 1 + (S.card:ℝ) := by
    have := Finset.card_le_card hS1sub
    exact_mod_cast (by omega : 1 + S1.card ≤ 1 + S.card)
  have hS2le : 1 + (S2.card:ℝ) ≤ 1 + (S.card:ℝ) := by
    have := Finset.card_le_card hS2sub
    exact_mod_cast (by omega : 1 + S2.card ≤ 1 + S.card)
  have hS1ge : (1:ℝ) ≤ 1 + (S1.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S1.card; linarith
  have hS2ge : (1:ℝ) ≤ 1 + (S2.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S2.card; linarith
  have e1 : (1 + (S1.card:ℝ))^(1-δ₁) ≤ (1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have step1 : (1 + (S1.card:ℝ))^(1-δ₁) ≤ (1 + (S1.card:ℝ))^(1-min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hS1ge (by linarith [min_le_left δ₁ δ₂])
    have step2 : (1 + (S1.card:ℝ))^(1-min δ₁ δ₂) ≤ (1 + (S.card:ℝ))^(1-min δ₁ δ₂) :=
      Real.rpow_le_rpow hb1non hS1le (by linarith [min_le_left δ₁ δ₂, hδ₁u])
    exact le_trans step1 step2
  have e2 : (1 + (S2.card:ℝ))^(1-δ₂) ≤ (1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have step1 : (1 + (S2.card:ℝ))^(1-δ₂) ≤ (1 + (S2.card:ℝ))^(1-min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_le hS2ge (by linarith [min_le_right δ₁ δ₂])
    have step2 : (1 + (S2.card:ℝ))^(1-min δ₁ δ₂) ≤ (1 + (S.card:ℝ))^(1-min δ₁ δ₂) :=
      Real.rpow_le_rpow hb2non hS2le (by linarith [min_le_right δ₁ δ₂, hδ₂u])
    exact le_trans step1 step2
  have c1 : ((S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁)
    linarith [le_trans b1 hle]
  have c2 : ((S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂)
    linarith [le_trans b2 hle]
  have hid : (C₁ + C₂)*(1 + (S.card:ℝ))^(1-min δ₁ δ₂)
      = C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) + C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
