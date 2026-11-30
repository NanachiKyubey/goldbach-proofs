import Mathlib

-- child 1 zh: 目标短窗左半段中双陈素数对的例外数为幂节省。
-- child 1 en: On the left half of a short target window, two-Chen exceptions stay power-sparse.
-- child 2 zh: 目标短窗右半段中双陈素数对的例外数为幂节省。
-- child 2 en: On the right half of a short target window, two-Chen exceptions stay power-sparse.

theorem Conjectures.Cuts.Cutdcbd4a96cead9a95ec089623
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc X (X + H/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/2)*(H:ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X → (((Finset.Icc (X + H/2 + 1) (X + H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card:ℝ) ≤ (1/2)*(H:ℝ)^(1-δ)) :
    (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → ∀ H : ℕ, X ≤ H^2 → H ≤ X →
    (((Finset.Icc X (X+H)).filter (fun n => n % 6=4 ∧ ¬good n)).card:ℝ) ≤ (H:ℝ)^(1-δ)) := by
  classical
  intro chen good
  obtain ⟨δ₁, hδ₁, hδ₁u, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max T₁ T₂, ?_⟩
  intro X hX H hXH hHX
  have hXt1 : T₁ ≤ X := le_trans (le_max_left T₁ T₂) hX
  have hXt2 : T₂ ≤ X := le_trans (le_max_right T₁ T₂) hX
  have b1 := hT₁ X hXt1 H hXH hHX
  have b2 := hT₂ X hXt2 H hXH hHX
  have hchp : ∀ p : ℕ, chen p ↔ (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n) ↔ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hq2 : 2 ≤ q := ((hchp q).mp hq).1.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hchp p).mp hp, ?_⟩
      rw [hnp]
      exact (hchp q).mp hq
    · rintro ⟨p, hp, hpp, hqq⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, (hchp p).mpr hpp, (hchp (n-p)).mpr hqq, by omega⟩
  have hch : ∀ n : ℕ, (n % 6 = 4 ∧ ¬ good n) ↔ (n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) := by
    intro n
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mp hx)⟩
  have hfilt : (Finset.Icc X (X+H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ good n) = (Finset.Icc X (X+H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch n).mp h.2⟩, fun h => ⟨h.1, (hch n).mpr h.2⟩⟩
  rw [hfilt]
  have hunion : Finset.Icc X (X+H) = Finset.Icc X (X + H/2) ∪ Finset.Icc (X + H/2 + 1) (X + H) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc X (X+H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))
      = (Finset.Icc X (X + H/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) ∪ (Finset.Icc (X + H/2 + 1) (X + H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc X (X+H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card
      ≤ ((Finset.Icc X (X + H/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (X + H/2 + 1) (X + H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc X (X+H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ)
      ≤ (((Finset.Icc X (X + H/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (X + H/2 + 1) (X + H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) := by
    exact_mod_cast hcard
  by_cases hH0 : H = 0
  · have hz1 : (H:ℝ)^(1-δ₁) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith : (1:ℝ) - δ₁ ≠ 0)
    have hz2 : (H:ℝ)^(1-δ₂) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith : (1:ℝ) - δ₂ ≠ 0)
    have hz : (H:ℝ)^(1-min δ₁ δ₂) = 0 := by
      have : (H:ℝ) = 0 := by exact_mod_cast hH0
      rw [this]
      exact Real.zero_rpow (by linarith [min_le_left δ₁ δ₂, hδ₁u] : (1:ℝ) - min δ₁ δ₂ ≠ 0)
    rw [hz]
    linarith [hR, b1, b2, hz1, hz2]
  · have hH1 : (1:ℝ) ≤ (H:ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
    have e1 : (H:ℝ)^(1-δ₁) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_left δ₁ δ₂])
    have e2 : (H:ℝ)^(1-δ₂) ≤ (H:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith [min_le_right δ₁ δ₂])
    have c1 : (((Finset.Icc X (X + H/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ (1/2)*(H:ℝ)^(1-min δ₁ δ₂) := by
      have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/2)
      linarith [le_trans b1 hle]
    have c2 : (((Finset.Icc (X + H/2 + 1) (X + H)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (n-p) ∧ ((n-p)+2).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ (1/2)*(H:ℝ)^(1-min δ₁ δ₂) := by
      have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/2)
      linarith [le_trans b2 hle]
    linarith [hR, c1, c2]
