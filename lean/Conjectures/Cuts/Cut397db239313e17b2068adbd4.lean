import Mathlib

-- child 1 zh: 在前缀区间 [4, X/2] 上，平衡双陈缺口的个数乘二后不超过 X 的 1−δ 次幂。
-- child 1 en: On the starting segment [4, X/2] twice the balanced two-Chen defect count is at most X to the power 1-delta.
-- child 2 zh: 在右段 (X/2, X] 上，同类缺口个数乘二也不超过 X 的 1−δ 次幂。
-- child 2 en: On the remaining segment (X/2, X] twice the same defect count is at most X to the power 1-delta.

theorem Conjectures.Cuts.Cut397db239313e17b2068adbd4
    (h₁ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) ≤ (1/2)*(X : ℝ)^(1-δ)))
    (h₂ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) ≤ (1/2)*(X : ℝ)^(1-δ))) :
    (let bad := fun n : ℕ => n % 6 = 4 ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (p+2).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 2 ∧ (p-q)^2 ≤ n ∧ (q-p)^2 ≤ n; ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ) ≤ (X : ℝ)^(1-δ)) := by
  intro bad
  obtain ⟨δ₁, hδ₁, hδ₁u, X₀₁, hX₀₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hδ₂u, X₀₂, hX₀₂⟩ := h₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, lt_of_le_of_lt (min_le_left δ₁ δ₂) hδ₁u, max (max X₀₁ X₀₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max X₀₁ X₀₂) 1) hX
  have hXt1 : X₀₁ ≤ X := le_trans (le_trans (le_max_left X₀₁ X₀₂) (le_max_left (max X₀₁ X₀₂) 1)) hX
  have hXt2 : X₀₂ ≤ X := le_trans (le_trans (le_max_right X₀₁ X₀₂) (le_max_left (max X₀₁ X₀₂) 1)) hX
  have b1 := hX₀₁ X hXt1
  have b2 := hX₀₂ X hXt2
  have hex : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (p+2).primeFactorsList.length ≤ 2 ∧ (q+2).primeFactorsList.length ≤ 2 ∧ (p-q)^2 ≤ n ∧ (q-p)^2 ≤ n) ↔
      (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hp2, hq2, hd1, hd2⟩
      have hle : p ≤ n := by omega
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_⟩
      rw [hnp]
      exact ⟨hq, hp2, hq2, hd1, hd2⟩
    · rintro ⟨p, hp, hpp, hnp, hp2, hnp2, hd1, hd2⟩
      have hple : p ≤ n := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, n - p, hpp, hnp, by omega, hp2, hnp2, hd1, hd2⟩
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)) ⊆
      ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))) ∪ ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hbad⟩ := hn
    have hb : n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n) := by
      have := hbad
      simp only [bad] at this
      exact ⟨this.1, fun hx => this.2 ((hex n).mpr hx)⟩
    rcases Finset.mem_Icc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ X/2
    · exact Or.inl ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
    · have hgt : X/2 < n := by omega
      exact Or.inr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))) ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n)))
  have hnat : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card
      ≤ ((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card + ((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card := le_trans hcard hcu
  have hR : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Icc 4 X)).card : ℝ)
      ≤ (((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) + (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) := by
    exact_mod_cast hnat
  have e1 : (X:ℝ)^(1-δ₁) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_left δ₁ δ₂])
  have e2 : (X:ℝ)^(1-δ₂) ≤ (X:ℝ)^(1-min δ₁ δ₂) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [min_le_right δ₁ δ₂])
  have c1 : (((Finset.Icc 4 (X/2)).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := le_trans b1 (mul_le_mul_of_nonneg_left e1 (by norm_num))
  have c2 : (((Finset.Icc (X/2 + 1) X).filter (fun n : ℕ => n % 6 = 4 ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (p+2).primeFactorsList.length ≤ 2 ∧ ((n-p)+2).primeFactorsList.length ≤ 2 ∧ (p-(n-p))^2 ≤ n ∧ ((n-p)-p)^2 ≤ n))).card : ℝ) ≤ (1/2)*(X:ℝ)^(1-min δ₁ δ₂) := le_trans b2 (mul_le_mul_of_nonneg_left e2 (by norm_num))
  linarith [hR, c1, c2]
