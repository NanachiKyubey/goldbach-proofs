import Mathlib

-- child 1 zh: 在倍增区间左半段上，缺少 p、q、q+6 三者陈型表示的 6 模 4 偶数个数有幂次节省。
-- child 1 en: On the left half of the dyadic interval the count of 4 mod 6 even targets missing the triple Chen-type representation has a power saving.
-- child 2 zh: 在右半段上，同类缺口个数也有幂次节省。
-- child 2 en: On the right half the same defect count also has a power saving.

theorem Conjectures.Cuts.Cutd59d597b9ec86b317d49e4d8
    (h₁ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card:ℝ)≤C*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ ch (q+6)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
  classical
  intro ch
  obtain ⟨δ₁, C₁, hδ₁, hδ₁u, hC₁, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, C₂, hδ₂, hδ₂u, hC₂, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, C₁ + C₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, by linarith, max (max T₁ T₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hex : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2 ∧ Nat.Prime q ∧ (q+2).primeFactorsList.length ≤ 2 ∧ p+q=n ∧ Nat.Prime (q+6) ∧ ((q+6)+2).primeFactorsList.length ≤ 2) ↔
      (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hp2, hq, hq2, hpq, hr, hr2⟩
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), ⟨hp, hp2⟩, ?_, ?_⟩
      · rw [hnp]; exact ⟨hq, hq2⟩
      · rw [hnp]; exact ⟨hr, hr2⟩
    · rintro ⟨p, hp, ⟨hpp, hpp2⟩, ⟨hq, hq2⟩, ⟨hr, hr2⟩⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, hpp, hpp2, hq, hq2, by omega, hr, hr2⟩
  have hchp : ∀ p : ℕ, ch p ↔ (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hch : ∀ n : ℕ, (n % 6 = 4 ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ ch (q+6))) ↔
      (n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2))) := by
    intro n
    have hex2 : (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ ch (q+6)) ↔
        (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)) := by
      constructor
      · rintro ⟨p, q, hp, hq, hpq, hr⟩
        have hnp : n - p = q := by omega
        refine ⟨p, Finset.mem_range.mpr (by omega), (hchp p).mp hp, ?_, ?_⟩
        · rw [hnp]; exact (hchp q).mp hq
        · rw [hnp]; exact (hchp (q+6)).mp hr
      · rintro ⟨p, hp, hpp, hqq, hrr⟩
        have hple : p ≤ n := by
          have := Finset.mem_range.mp hp
          omega
        exact ⟨p, n - p, (hchp p).mpr hpp, (hchp (n-p)).mpr hqq, by omega, (hchp (n-p+6)).mpr hrr⟩
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc (hex2.mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc (hex2.mp hx)⟩
  have hfilt : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p q : ℕ, ch p ∧ ch q ∧ p+q=n ∧ ch (q+6)))
      = (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2))) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch n).mp h.2⟩, fun h => ⟨h.1, (hch n).mpr h.2⟩⟩
  rw [hfilt]
  have hsub : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))) ⊆
      ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))) ∪ ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hmod, hno⟩ := hn
    have hb : ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)) := hno
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X + X/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod, hb⟩
    · have hgt : X + X/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))) ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2))))
  have hnat : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card
      ≤ ((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card := le_trans hcard hcu
  have hR : (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card : ℝ)
      ≤ (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card : ℝ) := by
    exact_mod_cast hnat
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc X (X + X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C₁ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁))
  have c2 : (((Finset.Icc (X + X/2 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p+6) ∧ ((n-p+6)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C₂ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂))
  have hid : (C₁ + C₂) * (X:ℝ)^(1-min δ₁ δ₂) = C₁ * (X:ℝ)^(1-min δ₁ δ₂) + C₂ * (X:ℝ)^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
