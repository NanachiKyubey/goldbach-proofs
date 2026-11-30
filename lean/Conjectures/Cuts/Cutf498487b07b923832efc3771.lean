import Mathlib

-- child 1 zh: 子命题①：禁邻数字族上半部分的左四分之一 [b^k/2, 3b^k/4) 上，例外计数 ≤ C·(1+|S₁|)^(1−δ)。
-- child 1 en: Child 1: on the left quarter [b^k/2, 3b^k/4) of the forbidden-neighbour family's upper half, the exception count is at most C*(1+|S1|)^(1-delta).
-- child 2 zh: 子命题②：禁邻数字族上半部分的右四分之一 [3b^k/4, b^k) 上，同一计数 ≤ C·(1+|S₂|)^(1−δ)。
-- child 2 en: Child 2: on the right quarter [3b^k/4, b^k), the same count is at most C*(1+|S2|)^(1-delta).

theorem Conjectures.Cuts.Cutf498487b07b923832efc3771
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.Ico (b^k/2) (3*b^k/4)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C*(1+((Finset.Ico (b^k/2) (3*b^k/4)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))).card : ℝ)^(1-δ))
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.Ico (3*b^k/4) (b^k)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C*(1+((Finset.Ico (3*b^k/4) (b^k)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))).card : ℝ)^(1-δ)) :
    (∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ) (x7 : ℝ), (0 : ℝ) < x6 ∧ x6 < (1 : ℝ) ∧ (0 : ℝ) < x7 ∧ ∀ (x8 : ℕ), ↑{x9 ∈ {x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1} | Even x9 ∧ ¬∃ x10 ∈ Finset.range (x9 + (1 : ℕ)), Nat.Prime x10 ∧ Nat.Prime (x9 - x10)}.card ≤ x7 * ((1 : ℝ) + ↑{x9 ∈ Finset.Ico (x1 ^ x8 / (2 : ℕ)) (x1 ^ x8) | (∀ x10 < x8, x9 / x1 ^ x10 % x1 ∈ x3) ∧ ∀ x10 < x8, x10 + (1 : ℕ) < x8 → x9 / x1 ^ x10 % x1 ≠ x9 / x1 ^ (x10 + (1 : ℕ)) % x1}.card) ^ ((1 : ℝ) - x6)) := by
  classical
  intro b hb D hD hDc
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, hk₁⟩ := h₁ b hb D hD hDc
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, hk₂⟩ := h₂ b hb D hD hDc
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, ?_⟩
  intro k
  set S := ((Finset.Ico (b^k/2) (b^k)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))) with hS
  set S1 := ((Finset.Ico (b^k/2) (3*b^k/4)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))) with hS1
  set S2 := ((Finset.Ico (3*b^k/4) (b^k)).filter (fun n : ℕ => (∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))) with hS2
  have hSPiff : ∀ n : ℕ, (((∀ i < k, (n/b^(i))%b ∈ D) ∧ ∀ i, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b)) ↔ (((∀ i < k, (n/b^(i))%b ∈ D) ∧ (∀ i < k, i+1<k → (n/b^(i))%b≠(n/b^(i+1))%b))) := by
    intro n
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hi => h2 i⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun i hc => h2 i (by omega) hc⟩
  have hunion : S = S1 ∪ S2 := by
    ext n
    simp only [hS, hS1, hS2, Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hd⟩
      by_cases h : n < 3*b^k/4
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
    rw [hunion]
    exact Finset.subset_union_left
  have hS2sub : S2 ⊆ S := by
    rw [hunion]
    exact Finset.subset_union_right
  have b1 := hk₁ k
  have b2 := hk₂ k
  have hb1non : (0:ℝ) ≤ 1 + (S1.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S1.card
    linarith
  have hb2non : (0:ℝ) ≤ 1 + (S2.card:ℝ) := by
    have := Nat.cast_nonneg (α := ℝ) S2.card
    linarith
  have hS1le : 1 + (S1.card:ℝ) ≤ 1 + (S.card:ℝ) := by
    have := Finset.card_le_card hS1sub
    exact_mod_cast (by omega : 1 + S1.card ≤ 1 + S.card)
  have hS2le : 1 + (S2.card:ℝ) ≤ 1 + (S.card:ℝ) := by
    have := Finset.card_le_card hS2sub
    exact_mod_cast (by omega : 1 + S2.card ≤ 1 + S.card)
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
  have c1 : ((S1.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁)
    linarith [le_trans b1 hle]
  have c2 : ((S2.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p)))).card : ℝ) ≤ C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂)
    linarith [le_trans b2 hle]
  have hid : (C₁ + C₂)*(1 + (S.card:ℝ))^(1-min δ₁ δ₂)
      = C₁*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) + C₂*(1 + (S.card:ℝ))^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
