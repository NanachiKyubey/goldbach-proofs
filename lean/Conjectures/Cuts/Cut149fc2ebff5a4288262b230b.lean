import Mathlib

-- child 1 zh: 在 (X/2, 3X/4] 上，缺少七因子乘积偏移表示的 6 的倍数个数乘以任意对数幂后不超过 X/2。
-- child 1 en: On (X/2, 3X/4] the count of multiples of six missing the seven-factor product shift times any log power is at most X/2.
-- child 2 zh: 在 (3X/4, X] 上，同类缺口个数乘以任意对数幂后也不超过 X/2。
-- child 2 en: On (3X/4, X] the same defect count times any log power is at most X/2.

theorem Conjectures.Cuts.Cut149fc2ebff5a4288262b230b
    (h₁ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ)*(Real.log (X:ℝ))^A) ≤ (1/2)*(X:ℝ))
    (h₂ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ)*(Real.log (X:ℝ))^A) ≤ (1/2)*(X:ℝ)) :
    (let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  intro bad A
  obtain ⟨X₀₁, hB₁⟩ := h₁ A
  obtain ⟨X₀₂, hB₂⟩ := h₂ A
  refine ⟨max (max X₀₁ X₀₂) 1, ?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ (X:ℝ) := by exact_mod_cast le_trans (le_max_right (max X₀₁ X₀₂) 1) hX
  have hXt1 : X₀₁ ≤ X := le_trans (le_trans (le_max_left X₀₁ X₀₂) (le_max_left (max X₀₁ X₀₂) 1)) hX
  have hXt2 : X₀₂ ≤ X := le_trans (le_trans (le_max_right X₀₁ X₀₂) (le_max_left (max X₀₁ X₀₂) 1)) hX
  have b1 := hB₁ X hXt1
  have b2 := hB₂ X hXt2
  have hL : (0:ℝ) ≤ (Real.log (X:ℝ))^A := pow_nonneg (Real.log_nonneg hX1) A
  have hex : ∀ M : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=M ∧ (2*p*q+1).primeFactorsList.length ≤ 7) ↔
      (∃ p ∈ Finset.range (M+1), Nat.Prime p ∧ Nat.Prime (M-p) ∧ (2*p*(M-p)+1).primeFactorsList.length ≤ 7) := by
    intro M
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hlen⟩
      have hMp : M - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hMp]; exact hq
      · rw [hMp]; exact hlen
    · rintro ⟨p, hp, hpp, hq, hlen⟩
      have hple : p ≤ M := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, M - p, hpp, hq, by omega, hlen⟩
  have hb : ∀ n : ℕ, bad n ↔ (6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)) := by
    intro n
    simp only [bad]
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex n).mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex n).mp hx)⟩
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)) ⊆
      ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) ∪ ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hbad⟩ := hn
    have hp : 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7) := (hb n).mp hbad
    rcases Finset.mem_Ioc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ (3*X)/4
    · exact Or.inl ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩
    · have hgt : (3*X)/4 < n := by omega
      exact Or.inr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))
  have hnat : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card
      ≤ ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card + ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card := le_trans hcard hcu
  have hR : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)
      ≤ (((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) := by
    exact_mod_cast hnat
  have hmul : (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)) * (Real.log (X:ℝ))^A
      ≤ ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ)) * (Real.log (X:ℝ))^A :=
    mul_le_mul_of_nonneg_right hR hL
  have hexp : ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ)) * (Real.log (X:ℝ))^A
      = (((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) * (Real.log (X:ℝ))^A + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))).card : ℝ) * (Real.log (X:ℝ))^A := by ring
  linarith [hmul, b1, b2, hexp]
