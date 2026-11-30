import Mathlib

-- child 1 zh: 按长度二分的数字支撑集左半部分中中心陈表示的例外数为幂节省。
-- child 1 en: On the lower half of the digit-supported set, central two-Chen exceptions stay power-sparse.
-- child 2 zh: 按长度二分的数字支撑集右半部分中中心陈表示的例外数为幂节省。
-- child 2 en: On the upper half of the digit-supported set, central two-Chen exceptions stay power-sparse.

theorem Conjectures.Cuts.Cutd6f3f309f97b4c843c6a70d6
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.range (b^k/2)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C*(1+((Finset.range (b^k/2)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).card : ℝ)^(1-δ))
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ k : ℕ, ((((Finset.Ico (b^k/2) (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2))).card : ℝ) ≤ C*(1+((Finset.Ico (b^k/2) (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)).card : ℝ)^(1-δ)) :
    (by
  classical
  exact ∀ b : ℕ, 2≤b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2≤D.card → ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∀ k : ℕ, let S := (Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i))%b ∈ D); (((S).filter (fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^3≤n^2)).card:ℝ) ≤ C*(1+(S.card:ℝ))^(1-δ)) := by
  classical
  intro b hb D hD hDc
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, hk₁⟩ := h₁ b hb D hD hDc
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, hk₂⟩ := h₂ b hb D hD hDc
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, ?_⟩
  intro k
  dsimp only
  set S := ((Finset.range (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS
  set S1 := ((Finset.range (b^k/2)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS1
  set S2 := ((Finset.Ico (b^k/2) (b^k)).filter (fun n : ℕ => ∀ i < k, (n/b^(i)) % b ∈ D)) with hS2
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^3 ≤ n^2) ↔
      (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hd⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact hd
    · rintro ⟨p, hp, hpp, hqq, hd⟩
      have hple := Finset.mem_range.mp hp
      exact ⟨p, n - p, hpp, hqq, by omega, hd⟩
  have hbadiff : ∀ n : ℕ, (Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^3 ≤ n^2)) ↔
      (Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2)) := by
    intro n
    constructor
    · rintro ⟨h1, hc⟩
      exact ⟨h1, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h1, hc⟩
      exact ⟨h1, fun hx => hc ((hex2 n).mp hx)⟩
  have hff : S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (Nat.dist p q)^3 ≤ n^2))
      = S.filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (Nat.dist p (n-p))^3 ≤ n^2)) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hbadiff n).mp h.2⟩, fun h => ⟨h.1, (hbadiff n).mpr h.2⟩⟩
  rw [hff]
  have hunion : S = S1 ∪ S2 := by
    ext n
    simp only [hS, hS1, hS2, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
    constructor
    · rintro ⟨hlt, hd⟩
      by_cases h : n < b^k/2
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr ⟨⟨by omega, hlt⟩, hd⟩
    · rintro (⟨hlt, hd⟩ | ⟨⟨hlo, hhi⟩, hd⟩)
      · exact ⟨by omega, hd⟩
      · exact ⟨hhi, hd⟩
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
