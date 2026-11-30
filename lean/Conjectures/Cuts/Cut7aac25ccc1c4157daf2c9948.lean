import Mathlib

-- child 1 zh: 在倍增区间左半段 (X, X + X/2] 上，6 的倍数的反向双陈表示缺口个数有幂次节省。
-- child 1 en: On (X, X + X/2], the count of multiples of six lacking a reverse two-Chen representation has a power saving.
-- child 2 zh: 在倍增区间右半段 (X + X/2 + 1, 2X] 上，同类缺口个数也有幂次节省。
-- child 2 en: On (X + X/2 + 1, 2X], the same defect count also has a power saving.

theorem Conjectures.Cuts.Cut7aac25ccc1c4157daf2c9948
    (h₁ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card:ℝ)≤C*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=n))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  classical
  intro ch
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, C₁ + C₂, ?_, ?_, ?_, max (max T₁ T₂) 1, ?_⟩
  · exact lt_min hδ₁ hδ₂
  · exact lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u
  · linarith
  · intro X hX
    have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
    have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
    have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
    have b1 := hT₁ X hXt1
    have b2 := hT₂ X hXt2
    have hex : ∀ M : ℕ, (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=M) ↔
        (∃ p ∈ Finset.range (M+1), ch p ∧ Nat.Prime (M-p) ∧ 5≤(M-p) ∧ ((M-p)-2).primeFactorsList.length≤2) := by
      intro M
      constructor
      · rintro ⟨p, q, hp, hq, h5, hlen, hpq⟩
        have hle : p ≤ M := by omega
        have hMp : M - p = q := by omega
        refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, ?_, ?_⟩
        · rw [hMp]; exact hq
        · rw [hMp]; exact h5
        · rw [hMp]; exact hlen
      · rintro ⟨p, hp, hpp, hq, h5, hlen⟩
        have hle : p ≤ M := by
          have := Finset.mem_range.mp hp
          omega
        exact ⟨p, M - p, hpp, hq, h5, hlen, by omega⟩
    have hsub : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=n))) ⊆
        ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))) ∪ ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      obtain ⟨hmem, h6, hM0⟩ := hn
      have hM : ¬ (∃ p ∈ Finset.range (n+1), ch p ∧ Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2) := by
        intro hx
        exact hM0 ((hex n).mpr hx)
      rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
      by_cases h : n ≤ X + X/2
      · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h6, hM⟩
      · have hgt : X + X/2 < n := by omega
        exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h6, hM⟩
    have hcard := Finset.card_le_card hsub
    have hcu := Finset.card_union_le ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))) ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2))))
    have hnat : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=n))).card
        ≤ ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card + ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card := le_trans hcard hcu
    have hR : (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=n))).card : ℝ)
        ≤ (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card : ℝ) + (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length≤2) ∧ (Nat.Prime (n-p) ∧ 5≤(n-p) ∧ ((n-p)-2).primeFactorsList.length≤2)))).card : ℝ) := by
      exact_mod_cast hnat
    have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
    have m1 : C₁ * (X:ℝ)^(1-δ₁) ≤ C₁ * (X:ℝ)^(1-min δ₁ δ₂) := mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁)
    have m2 : C₂ * (X:ℝ)^(1-δ₂) ≤ C₂ * (X:ℝ)^(1-min δ₁ δ₂) := mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂)
    have hid : (C₁ + C₂) * (X:ℝ)^(1-min δ₁ δ₂) = C₁ * (X:ℝ)^(1-min δ₁ δ₂) + C₂ * (X:ℝ)^(1-min δ₁ δ₂) := by ring
    linarith [hR, b1, b2, m1, m2, hid]
