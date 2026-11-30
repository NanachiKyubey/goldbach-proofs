import Mathlib

-- child 1 zh: 倍增区间左半段上平方目标 6t^2+4 的双陈例外指标为幂节省。
-- child 1 en: On the left half of each dyadic interval, exceptional indices for summands 6t^2+4 stay power-sparse.
-- child 2 zh: 倍增区间右半段上平方目标 6t^2+4 的双陈例外指标为幂节省。
-- child 2 en: On the right half of each dyadic interval, exceptional indices for summands 6t^2+4 stay power-sparse.

theorem Conjectures.Cuts.Cuta907c59a1dc6b91280eabf31
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc 1 (X/2)).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card:ℝ) ≤ (1/2)*(X:ℝ)^(1-δ))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc (X/2 + 1) X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card:ℝ) ≤ (1/2)*(X:ℝ)^(1-δ)) :
    (by
  classical
  let chen := fun p : ℕ => Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2
  let good := fun n : ℕ => ∃ p q : ℕ, chen p ∧ chen q ∧ p+q=n
  exact ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (((Finset.Icc 1 X).filter (fun t => ¬good (6*t^2+4))).card:ℝ) ≤ (X:ℝ)^(1-δ)) := by
  classical
  intro chen good
  obtain ⟨δ₁, hδ₁, hδ₁u, T₁, hT₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, T₂, hT₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max T₁ T₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max T₁ T₂) 1) hX
  have hXt1 : T₁ ≤ X := le_trans (le_trans (le_max_left T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have hXt2 : T₂ ≤ X := le_trans (le_trans (le_max_right T₁ T₂) (le_max_left (max T₁ T₂) 1)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hcb : ∀ p : ℕ, chen p ↔ (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) := fun p => Iff.rfl
  have hex2 : ∀ N : ℕ, (∃ p q : ℕ, chen p ∧ chen q ∧ p+q=N) ↔
      (∃ p ∈ Finset.range (N+1), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (N-p) ∧ ((N-p)+2).primeFactorsList.length ≤ 2)) := by
    intro N
    constructor
    · rintro ⟨p, q, hp, hq, hpq⟩
      have hq2 : 2 ≤ q := ((hcb q).mp hq).1.two_le
      have hple : p ≤ N := by omega
      have hnp : N - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), (hcb p).mp hp, ?_⟩
      rw [hnp]
      exact (hcb q).mp hq
    · rintro ⟨p, hp, hpp, hqq⟩
      have hple : p ≤ N := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, N - p, (hcb p).mpr hpp, (hcb (N-p)).mpr hqq, by omega⟩
  have hch : ∀ t : ℕ, (¬ good (6*t^2+4)) ↔ (¬ (∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))) := by
    intro t
    have h1 := hex2 (6*t^2+4)
    exact not_congr h1
  have hfilt : (Finset.Icc 1 X).filter (fun t : ℕ => ¬ good (6*t^2+4))
      = (Finset.Icc 1 X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2)))) := by
    ext t
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hch t).mp h.2⟩, fun h => ⟨h.1, (hch t).mpr h.2⟩⟩
  rw [hfilt]
  have hunion : Finset.Icc 1 X = Finset.Icc 1 (X/2) ∪ Finset.Icc (X/2 + 1) X := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hsplit : (Finset.Icc 1 X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))
      = (Finset.Icc 1 (X/2)).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2)))) ∪ (Finset.Icc (X/2 + 1) X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2)))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Icc 1 X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card
      ≤ ((Finset.Icc 1 (X/2)).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card + ((Finset.Icc (X/2 + 1) X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Icc 1 X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card : ℝ)
      ≤ (((Finset.Icc 1 (X/2)).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card : ℝ) + (((Finset.Icc (X/2 + 1) X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card : ℝ) := by
    exact_mod_cast hcard
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have hnn : (0:ℝ) ≤ (X:ℝ)^(1-min δ₁ δ₂) := le_trans (Real.rpow_nonneg (by linarith) _) (le_refl _)
  have c1 : (((Finset.Icc 1 (X/2)).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b1 hle]
  have c2 : (((Finset.Icc (X/2 + 1) X).filter (fun t : ℕ => ¬ ((∃ p ∈ Finset.range (6*t^2+5), (Nat.Prime p ∧ (p+2).primeFactorsList.length ≤ 2) ∧ (Nat.Prime (6*t^2+4-p) ∧ ((6*t^2+4-p)+2).primeFactorsList.length ≤ 2))))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := by
    have hle := mul_le_mul_of_nonneg_left e2 (by norm_num : (0:ℝ) ≤ 1/2)
    linarith [le_trans b2 hle]
  linarith [hR, c1, c2]
