import Mathlib

-- child 1 zh: 区间左半段中强制三因子陈素数对的例外数为幂节省。
-- child 1 en: On the left half, exceptions for forced-three Chen pairs stay power-sparse.
-- child 2 zh: 区间右半段中强制三因子陈素数对的例外数为幂节省。
-- child 2 en: On the right half, exceptions for forced-three Chen pairs stay power-sparse.

theorem Conjectures.Cuts.Cutac901b49e40fe985b6386283
    (h₁ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 4 (X/2)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ)))
    (h₂ : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc (X/2 + 1) X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) :
    (by
  classical
  let ok := fun p : ℕ => 3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2
  exact ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 4 X).filter (fun m => Even m ∧ ¬ ∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)).card : ℝ) ≤ C*(X : ℝ)^(1-(1/10000 : ℝ))) := by
  classical
  intro ok
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂
  refine ⟨C₁ + C₂ + 100, by linarith, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hb : (1:ℝ) ≤ (X:ℝ)^(1-(1/10000 : ℝ)) := by
    have h0 : (0:ℝ) ≤ (1-(1/10000 : ℝ)) := by norm_num
    have := Real.rpow_le_rpow_of_exponent_le hX1 h0
    simpa using this
  have hok : ∀ p : ℕ, ok p ↔ (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hex2 : ∀ m : ℕ, (∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m) ↔
      (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)) := by
    intro m
    constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hq4 : 4 ≤ q := by
        have := (hok q).mp hq
        omega
      have hnp : m - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hok p).mp hp, ?_⟩
      rw [hnp]
      exact (hok q).mp hq
    · rintro ⟨p, hp, hpp, hqq⟩
      have hple : p ≤ m := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, m - p, (hok p).mpr hpp, (hok (m-p)).mpr hqq, by omega⟩
  have hch : ∀ m : ℕ, (Even m ∧ ¬ (∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)) ↔
      (Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) := by
    intro m
    constructor
    · rintro ⟨h1, hc⟩
      exact ⟨h1, fun hx => hc ((hex2 m).mpr hx)⟩
    · rintro ⟨h1, hc⟩
      exact ⟨h1, fun hx => hc ((hex2 m).mp hx)⟩
  have hfilt : (Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p q : ℕ, ok p ∧ ok q ∧ p+q=m)) = (Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) := by
    ext m
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch m).mp h.2⟩, fun h => ⟨h.1, (hch m).mpr h.2⟩⟩
  rw [hfilt]
  by_cases h8 : 8 ≤ X
  · have b1 := hT₁ X hX
    have b2 := hT₂ X hX
    have hunion : Finset.Icc 4 X = Finset.Icc 4 (X/2) ∪ Finset.Icc (X/2 + 1) X := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hsplit : (Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))
        = (Finset.Icc 4 (X/2)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) ∪ (Finset.Icc (X/2 + 1) X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) := by
      rw [hunion, Finset.filter_union]
    have hcard : ((Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card
        ≤ ((Finset.Icc 4 (X/2)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card + ((Finset.Icc (X/2 + 1) X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card := by
      rw [hsplit]
      exact Finset.card_union_le _ _
    have hR : (((Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ)
        ≤ (((Finset.Icc 4 (X/2)).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) + (((Finset.Icc (X/2 + 1) X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) := by
      exact_mod_cast hcard
    linarith [hR, b1, b2]
  · have hXlt : X < 8 := by omega
    have hcard8 : ((Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card ≤ 8 := by
      have hsub := Finset.filter_subset (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2))) (Finset.Icc 4 X)
      have hle := Finset.card_le_card hsub
      have h2 : (Finset.Icc 4 X).card ≤ 4 := by
        rw [Nat.card_Icc]
        omega
      omega
    have hR8 : (((Finset.Icc 4 X).filter (fun m : ℕ => Even m ∧ ¬ (∃ p ∈ Finset.range (m+1), (3 < p ∧ Nat.Prime p ∧ ¬ 9 ∣ p+2 ∧ ((p+2)/(if 3 ∣ p+2 then 3 else 1)).primeFactorsList.length ≤ 2) ∧ (3 < m-p ∧ Nat.Prime (m-p) ∧ ¬ 9 ∣ m-p+2 ∧ ((m-p+2)/(if 3 ∣ m-p+2 then 3 else 1)).primeFactorsList.length ≤ 2)))).card : ℝ) ≤ 8 := by exact_mod_cast hcard8
    have hCpos : (0:ℝ) < C₁ + C₂ + 100 := by linarith
    have hC : (8:ℝ) ≤ (C₁ + C₂ + 100) * (X:ℝ)^(1-(1/10000 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hb (le_of_lt hCpos)
      have h1 : (C₁ + C₂ + 100) * 1 = C₁ + C₂ + 100 := by ring
      linarith [this, h1]
    linarith [hR8, hC]
