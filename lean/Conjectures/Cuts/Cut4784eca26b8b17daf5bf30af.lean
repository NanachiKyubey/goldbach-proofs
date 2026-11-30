import Mathlib

-- child 1 zh: 在短窗区间的下半段 [X, X+X/8) 上，带中央距离约束的数字族例外偶数计数不超过 C·(1+H/8)^(1−δ)。
-- child 1 en: Lower-half bound on the short window with the central-distance constraint: exceptional even counts are at most C times (1+H/8)^(1-delta).
-- child 2 zh: 在短窗区间的上半段 [X+X/8, X+X/4) 上，同一带中央距离约束的例外计数满足相同幂节省界。
-- child 2 en: Upper-half bound on the short window with the central-distance constraint: the same exceptional count obeys the same power-saving bound.

theorem Conjectures.Cuts.Cut4784eca26b8b17daf5bf30af
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C*(1+((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).card : ℝ)^(1-δ))
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C*(1+((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).card : ℝ)^(1-δ)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) ((3 : ℕ) * x1 ^ x8 / (4 : ℕ)) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10) ∧ x10.dist (x9 - x10) ^ (3 : ℕ) ≤ x9 ^ (2 : ℕ)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) ((3 : ℕ) * x1 ^ x8 / (4 : ℕ)) | ∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3}.card) ^ ((1 : ℝ) - x6)) := by
  classical
  intro b hb D hD hDc
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, hk₁⟩ := h₁ b hb D hD hDc
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, hk₂⟩ := h₂ b hb D hD hDc
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, ?_⟩
  intro k
  set S := ((Finset.Ico (b^k/2) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS
  set S1 := ((Finset.Ico (b^k/2) (5*b^k/8)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS1
  set S2 := ((Finset.Ico (5*b^k/8) (3*b^k/4)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS2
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
  have hsplit : S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2)) = S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2)) ∪ S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2)) := by
    rw [hunion, Finset.filter_union]
  have hcard : (S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card ≤ (S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card + (S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : ((S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ ((S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) + ((S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) := by
    exact_mod_cast hcard
  have hS1sub : S1 ⊆ S := by
    rw [hunion]
    exact Finset.subset_union_left
  have hS2sub : S2 ⊆ S := by
    rw [hunion]
    exact Finset.subset_union_right
  have hc1 : S1.card ≤ S.card := Finset.card_le_card hS1sub
  have hc2 : S2.card ≤ S.card := Finset.card_le_card hS2sub
  have b1 := hk₁ k
  have b2 := hk₂ k
  have hb1non : (0:ℝ) ≤ 1 + (S1.card:ℝ) := by
    have : (0:ℕ) ≤ S1.card := Nat.zero_le _
    linarith [Nat.cast_nonneg (α := ℝ) S1.card]
  have hb2non : (0:ℝ) ≤ 1 + (S2.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S2.card
    linarith
  have hbnon : (0:ℝ) ≤ 1 + (S.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S.card
    linarith
  have hS1le : 1 + (S1.card:ℝ) ≤ 1 + (S.card:ℝ) := by exact_mod_cast (by omega : 1 + S1.card ≤ 1 + S.card)
  have hS2le : 1 + (S2.card:ℝ) ≤ 1 + (S.card:ℝ) := by exact_mod_cast (by omega : 1 + S2.card ≤ 1 + S.card)
  have hS1ge : (1:ℝ) ≤ 1 + (S1.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S1.card
    linarith
  have hS2ge : (1:ℝ) ≤ 1 + (S2.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S2.card
    linarith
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
  have c1 : ((S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁)
    linarith [le_trans b1 hle]
  have c2 : ((S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂)
    linarith [le_trans b2 hle]
  have hid : (C₁ + C₂)*(1 + (S.card:ℝ))^(1-min δ₁ δ₂)
      = C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) + C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
