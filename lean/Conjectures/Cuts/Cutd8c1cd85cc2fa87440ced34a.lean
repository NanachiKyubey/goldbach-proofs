import Mathlib

-- child 1 zh: 倍增区间左三分之一段中双因子窗陈素数对的例外数为幂节省。
-- child 1 en: On the left third of each dyadic interval, two-factor-window Chen exceptions stay power-sparse.
-- child 2 zh: 倍增区间其余部分中双因子窗陈素数对的例外数为幂节省。
-- child 2 en: On the remaining part of each dyadic interval, two-factor-window Chen exceptions stay power-sparse.

theorem Conjectures.Cuts.Cutd8c1cd85cc2fa87440ced34a
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/2)*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card:ℝ) ≤ (1/2)*(X:ℝ)^(1-δ)) :
    (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let split := fun p : ℕ => ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc X (2*X)).filter (fun n => n % 6=4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ split p ∧ split q)).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  classical
  intro chen split
  obtain ⟨δ₁, hδ₁, hδ₁u, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max T₁ T₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hsplit : ∀ p : ℕ, split p ↔ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) := by
    intro p
    constructor
    · rintro ⟨a, b, ha, hb, hab, h1, h2⟩
      have hb2 : 2 ≤ b := hb.two_le
      have ha2 : 2 ≤ a := ha.two_le
      have hle : a ≤ a*b := by
        have := Nat.mul_le_mul_left a (by omega : 1 ≤ b)
        simpa using this
      rw [hab] at hle
      have hle2 : b ≤ a*b := by
        have := Nat.mul_le_mul_right b (by omega : 1 ≤ a)
        simpa [Nat.mul_comm] using this
      rw [hab] at hle2
      have ha3 : a < p + 3 := by omega
      have hb3 : b < p + 3 := by omega
      exact ⟨a, Finset.mem_range.mpr ha3, b, Finset.mem_range.mpr hb3, ha, hb, hab, h1, h2⟩
    · rintro ⟨a, ha, b, hb, hpa, hpb, hab, h1, h2⟩
      exact ⟨a, b, hpa, hpb, hab, h1, h2⟩
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ split p ∧ split q) ↔
      (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, sp, sq⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, (hsplit p).mp sp, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact (hsplit q).mp sq
    · rintro ⟨p, hp, hpp, hqq, sp, sq⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, hpp, hqq, by omega, (hsplit p).mpr sp, (hsplit (n-p)).mpr sq⟩
  have hch : ∀ n : ℕ, (n % 6 = 4 ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ split p ∧ split q)) ↔
      (n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) := by
    intro n
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mp hx)⟩
  have hfilt : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ split p ∧ split q)) = (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch n).mp h.2⟩, fun h => ⟨h.1, (hch n).mpr h.2⟩⟩
  rw [hfilt]
  have hunion : Finset.Icc X (2*X) = Finset.Icc X (X + X/3) ∪ Finset.Icc (X + X/3 + 1) (2*X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit2 : (Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))
      = (Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) ∪ (Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card
      ≤ ((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card + ((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card := by
    rw [hsplit2]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc X (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ)
      ≤ (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) + (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc X (X + X/3)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b1 hle]
  have c2 : (((Finset.Icc (X + X/3 + 1) (2*X)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (∃ a ∈ Finset.range (p+3), ∃ b ∈ Finset.range (p+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=p+2 ∧ a^5 ≤ p+2 ∧ p+2 ≤ a^6) ∧ (∃ a ∈ Finset.range ((n-p)+3), ∃ b ∈ Finset.range ((n-p)+3), Nat.Prime a ∧ Nat.Prime b ∧ a*b=(n-p)+2 ∧ a^5 ≤ (n-p)+2 ∧ (n-p)+2 ≤ a^6)))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b2 hle]
  linarith [hR, c1, c2]
