import Mathlib

-- child 1 zh: 短窗口 [X, X+H] 中，模 6 余 4 且根本不是两个素数之和的 n 至多占 (1/2)·H^(1-δ)（哥德巴赫侧）。
-- child 1 en: In the short window [X, X+H], the n congruent to 4 mod 6 that are not a sum of two primes at all are at most (1/2)·H^(1-delta) (the Goldbach side).
-- child 2 zh: 同一窗口中，模 6 余 4、已是两素数之和、却没有陈素数对表示的 n 至多占 (1/2)·H^(1-δ)（陈素数侧）。
-- child 2 en: In the same window, the n congruent to 4 mod 6 that are a sum of two primes but have no Chen pair are at most (1/2)·H^(1-delta) (the Chen side).

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Cut449cc5997d11ea966fd39cec
  (h₁ : by
    classical
    exact let S₁ := fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n; ∀ [inst : DecidablePred S₁], ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → ((@Finset.filter ℕ S₁ inst (Finset.Icc X (X+H))).card : ℝ) ≤ (1/2) * (H : ℝ)^(1-δ))
  (h₂ : by
    classical
    exact let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2; let S₂ := fun n : ℕ => n % 6 = 4 ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n; ∀ [inst : DecidablePred S₂], ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → ((@Finset.filter ℕ S₂ inst (Finset.Icc X (X+H))).card : ℝ) ≤ (1/2) * (H : ℝ)^(1-δ)) :
  (by
    classical
    let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
    let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n
    exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
      (((Finset.Icc X (X+H)).filter (fun n => n % 6 = 4 ∧ ¬ good n)).card : ℝ) ≤ (H : ℝ)^(1-δ)) := by
  classical
  let chen : ℕ → Prop := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good : ℕ → Prop := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n
  let bad : ℕ → Prop := fun n : ℕ => n % 6 = 4 ∧ ¬ good n
  let S₁ : ℕ → Prop := fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
  let S₂ : ℕ → Prop := fun n : ℕ => n % 6 = 4 ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ good n
  have h₁' := h₁ (inst := Classical.decPred S₁)
  have h₂' := h₂ (inst := Classical.decPred S₂)
  obtain ⟨δ₁, hδ₁pos, hδ₁lt, T₁, hX₁⟩ := h₁'
  obtain ⟨δ₂, hδ₂pos, hδ₂lt, T₂, hX₂⟩ := h₂'
  have hcover : ∀ n : ℕ, bad n → S₁ n ∨ S₂ n := by
    intro n hn
    have hn' : n % 6 = 4 ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n := hn
    obtain ⟨h6, hno⟩ := hn'
    by_cases hG : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
    · right
      show n % 6 = 4 ∧ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧ ¬ ∃ p q : ℕ, chen p ∧ chen q ∧ p + q = n
      exact ⟨h6, hG, hno⟩
    · left
      show n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      exact ⟨h6, hG⟩
  let δ : ℝ := min δ₁ δ₂
  have hδpos : 0 < δ := lt_min hδ₁pos hδ₂pos
  have hδlt : δ < 1 := lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁lt
  have hδle₁ : δ ≤ δ₁ := min_le_left δ₁ δ₂
  have hδle₂ : δ ≤ δ₂ := min_le_right δ₁ δ₂
  change ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc X (X+H)).filter bad).card : ℝ) ≤ (H : ℝ)^(1-δ)
  refine ⟨δ, hδpos, hδlt, max (max T₁ T₂) 1, ?_⟩
  intro X hX H hXH2 hHX
  have hT1 : T₁ ≤ X := (le_max_left T₁ T₂).trans ((le_max_left (max T₁ T₂) 1).trans hX)
  have hT2 : T₂ ≤ X := (le_max_right T₁ T₂).trans ((le_max_left (max T₁ T₂) 1).trans hX)
  have hTone : 1 ≤ X := (le_max_right (max T₁ T₂) 1).trans hX
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | hpos
    · exfalso
      have hx : X ≤ H^2 := hXH2
      simp [h0] at hx
      have h1 : 1 ≤ X := hTone
      omega
    · omega
  have hH1r : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
  have hsub : (Finset.Icc X (X+H)).filter bad ⊆
      ((Finset.Icc X (X+H)).filter S₁ ∪ (Finset.Icc X (X+H)).filter S₂) := by
    intro n hn
    have hn1 : n ∈ Finset.Icc X (X+H) := (Finset.mem_filter.mp hn).1
    have hnb : bad n := (Finset.mem_filter.mp hn).2
    rcases hcover n hnb with hS1 | hS2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hn1, hS1⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn1, hS2⟩))
  have hcard : (((Finset.Icc X (X+H)).filter bad).card : ℝ) ≤
      (((Finset.Icc X (X+H)).filter S₁).card : ℝ) + (((Finset.Icc X (X+H)).filter S₂).card : ℝ) := by
    have hc1 : ((Finset.Icc X (X+H)).filter bad).card ≤
        (((Finset.Icc X (X+H)).filter S₁ ∪ (Finset.Icc X (X+H)).filter S₂).card) :=
      Finset.card_le_card hsub
    have hc2 : (((Finset.Icc X (X+H)).filter S₁ ∪ (Finset.Icc X (X+H)).filter S₂).card) ≤
        ((Finset.Icc X (X+H)).filter S₁).card + ((Finset.Icc X (X+H)).filter S₂).card :=
      Finset.card_union_le _ _
    exact_mod_cast le_trans hc1 hc2
  have hS₁eq : (@Finset.filter ℕ S₁ (Classical.decPred S₁) (Finset.Icc X (X+H))) =
      (Finset.Icc X (X+H)).filter S₁ :=
    Finset.filter_congr_decidable (Finset.Icc X (X+H)) S₁ (Classical.decPred S₁)
  have hS₂eq : (@Finset.filter ℕ S₂ (Classical.decPred S₂) (Finset.Icc X (X+H))) =
      (Finset.Icc X (X+H)).filter S₂ :=
    Finset.filter_congr_decidable (Finset.Icc X (X+H)) S₂ (Classical.decPred S₂)
  have hb1 : (((Finset.Icc X (X+H)).filter S₁).card : ℝ) ≤ (1/2) * (H : ℝ)^(1-δ₁) := by
    rw [← hS₁eq]
    exact hX₁ X hT1 H hXH2 hHX
  have hb2 : (((Finset.Icc X (X+H)).filter S₂).card : ℝ) ≤ (1/2) * (H : ℝ)^(1-δ₂) := by
    rw [← hS₂eq]
    exact hX₂ X hT2 H hXH2 hHX
  have hsum : (1/2) * (H : ℝ)^(1-δ₁) + (1/2) * (H : ℝ)^(1-δ₂) ≤ (H : ℝ)^(1-δ) := by
    have e1 : (H : ℝ)^(1-δ₁) ≤ (H : ℝ)^(1-δ) := by
      refine Real.rpow_le_rpow_of_exponent_le hH1r ?_
      linarith
    have e2 : (H : ℝ)^(1-δ₂) ≤ (H : ℝ)^(1-δ) := by
      refine Real.rpow_le_rpow_of_exponent_le hH1r ?_
      linarith
    linarith
  calc (((Finset.Icc X (X+H)).filter bad).card : ℝ)
      ≤ (((Finset.Icc X (X+H)).filter S₁).card : ℝ) + (((Finset.Icc X (X+H)).filter S₂).card : ℝ) := hcard
    _ ≤ (1/2) * (H : ℝ)^(1-δ₁) + (1/2) * (H : ℝ)^(1-δ₂) := add_le_add hb1 hb2
    _ ≤ (H : ℝ)^(1-δ) := hsum
