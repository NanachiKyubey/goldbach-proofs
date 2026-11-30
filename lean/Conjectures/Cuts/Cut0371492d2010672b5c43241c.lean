import Mathlib

-- child 1 zh: 倍增区间左三分之一段中反向移位双陈表示的例外数为幂节省。
-- child 1 en: On the left third of each dyadic interval, opposite-shift two-Chen exceptions stay power-sparse.
-- child 2 zh: 倍增区间其余部分中反向移位双陈表示的例外数为幂节省。
-- child 2 en: On the remaining part of each dyadic interval, opposite-shift two-Chen exceptions stay power-sparse.

theorem Conjectures.Cuts.Cut0371492d2010672b5c43241c
    (h₁ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card:ℝ)≤C*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card:ℝ)≤C*(X:ℝ)^(1-δ)) :
    (by
  classical
  exact let ch := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length≤2; ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X : ℕ, T≤X → (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6=0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5≤q ∧ (q-2).primeFactorsList.length≤2 ∧ p+q=n))).card:ℝ)≤C*(X:ℝ)^(1-δ)) := by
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
  have hchp : ∀ p : ℕ, ch p ↔ (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5 ≤ q ∧ (q-2).primeFactorsList.length ≤ 2 ∧ p+q=n) ↔ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hq5, hql, hpq⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hchp p).mp hp, ?_, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact ⟨hq5, hql⟩
    · rintro ⟨p, hp, hpp, hqq, hq5, hql⟩
      have hple := Finset.mem_range.mp hp
      exact ⟨p, n - p, (hchp p).mpr hpp, hqq, hq5, hql, by omega⟩
  have hch : ∀ n : ℕ, (n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5 ≤ q ∧ (q-2).primeFactorsList.length ≤ 2 ∧ p+q=n)) ↔
      (n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2))) := by
    intro n
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mp hx)⟩
  have hfilt : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p q : ℕ, ch p ∧ Nat.Prime q ∧ 5 ≤ q ∧ (q-2).primeFactorsList.length ≤ 2 ∧ p+q=n)) = (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2))) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch n).mp h.2⟩, fun h => ⟨h.1, (hch n).mpr h.2⟩⟩
  rw [hfilt]
  have hunion : Finset.Icc X (2*X) = Finset.Icc X (X + X/3) ∪ Finset.Icc (X + X/3 + 1) (2*X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))
      = (Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2))) ∪ (Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card
      ≤ ((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card : ℝ)
      ≤ (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C₁ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (le_of_lt hC₁))
  have c2 : (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 0 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ 5 ≤ (n-p) ∧ ((n-p)-2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C₂ * (X:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (le_of_lt hC₂))
  have hid : (C₁ + C₂) * (X:ℝ)^(1-min δ₁ δ₂) = C₁ * (X:ℝ)^(1-min δ₁ δ₂) + C₂ * (X:ℝ)^(1-min δ₁ δ₂) := by ring
  linarith [hR, c1, c2, hid]
