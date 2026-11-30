import Mathlib

-- child 1 zh: 区间左半段中高斯范数素数的例外数为幂节省。
-- child 1 en: On the left half, exceptions for Gaussian-norm primes stay power-sparse.
-- child 2 zh: 区间右半段中高斯范数素数的例外数为幂节省。
-- child 2 en: On the right half, exceptions for Gaussian-norm primes stay power-sparse.

theorem Conjectures.Cuts.Cut569561b1093fc597f9a52bd3
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc 2 (X/2)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X : ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X : ℝ)^(1-δ)) :
    (let lp := fun p : ℕ => Nat.Prime p ∧ ∃ a b : ℕ, p=a^2+b^2+1; let bad := fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ ∃ p q : ℕ, lp p ∧ lp q ∧ p+q=n; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  classical
  intro lp bad
  obtain ⟨δ₁, hδ₁, hδ₁u, X₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, X₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max X₁ X₂) 4, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := le_trans (le_max_right (max X₁ X₂) 4) hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXt1 : X₁ ≤ X := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have hXt2 : X₂ ≤ X := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left (max X₁ X₂) 4)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hlpb : ∀ p : ℕ, lp p ↔ (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) := by
    intro p
    constructor
    · rintro ⟨hp, a, b, hab⟩
      have h2 : a^2 ≤ p := by omega
      have h2' : a*a ≤ p := by simpa [pow_two] using h2
      have ha : a < Nat.sqrt p + 1 := by
        have := Nat.le_sqrt.mpr h2'
        omega
      have h3 : b^2 ≤ p := by omega
      have h3' : b*b ≤ p := by simpa [pow_two] using h3
      have hb : b < Nat.sqrt p + 1 := by
        have := Nat.le_sqrt.mpr h3'
        omega
      exact ⟨hp, a, Finset.mem_range.mpr ha, b, Finset.mem_range.mpr hb, by omega, by omega⟩
    · rintro ⟨hp, a, ha, b, hb, h1, h2⟩
      exact ⟨hp, a, b, by omega⟩
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, lp p ∧ lp q ∧ p+q=n) ↔
      (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hq2 : 2 ≤ q := ((hlpb q).mp hq).1.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hlpb p).mp hp, ?_⟩
      rw [hnp]
      exact (hlpb q).mp hq
    · rintro ⟨p, hp, hpp, hqq⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, (hlpb p).mpr hpp, (hlpb (n-p)).mpr hqq, by omega⟩
  have hbad : ∀ n : ℕ, bad n ↔ (Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) := by
    intro n
    constructor
    · rintro ⟨h1, h2, h3, hc⟩
      exact ⟨h1, h2, h3, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h1, h2, h3, hc⟩
      exact ⟨h1, h2, h3, fun hx => hc ((hex2 n).mp hx)⟩
  have hfilt : @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X) = (Finset.Icc 2 X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) := by
    ext n
    rw [@Finset.mem_filter ℕ bad (Classical.decPred bad) (Finset.Icc 2 X) n, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hbad n).mp h.2⟩, fun h => ⟨h.1, (hbad n).mpr h.2⟩⟩
  rw [hfilt]
  have hunion : Finset.Icc 2 X = Finset.Icc 2 (X/2) ∪ Finset.Icc (X/2 + 1) X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc 2 X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))
      = (Finset.Icc 2 (X/2)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) ∪ (Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p)))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc 2 X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card
      ≤ ((Finset.Icc 2 (X/2)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card + ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc 2 X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ)
      ≤ (((Finset.Icc 2 (X/2)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) + (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc 2 (X/2)).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b1 hle]
  have c2 : (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => Even n ∧ n % 9 ≠ 5 ∧ n % 9 ≠ 8 ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ ∃ a ∈ Finset.range (Nat.sqrt p + 1), ∃ b ∈ Finset.range (Nat.sqrt p + 1), p ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ p) ∧ (Nat.Prime (n-p) ∧ ∃ a ∈ Finset.range (Nat.sqrt (n-p) + 1), ∃ b ∈ Finset.range (Nat.sqrt (n-p) + 1), (n-p) ≤ a^2+b^2+1 ∧ a^2+b^2+1 ≤ (n-p))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b2 hle]
  linarith [hR, c1, c2]
