import Mathlib

-- child 1 zh: 在 (X/2, 3X/4] 左半段上，三因子中点缺口个数乘以任意对数幂后不超过 X/2。
-- child 1 en: On the left half (X/2, 3X/4], the three-factor balanced gap count times any logarithmic power is at most X/2.
-- child 2 zh: 在右半段 (3X/4, X] 上，同类缺口个数乘以任意对数幂后也不超过 X/2。
-- child 2 en: On the right half (3X/4, X], the same gap count times any logarithmic power is at most X/2.

theorem Conjectures.Cuts.Cut7366b41973e640640d6c40c0
    (h₁ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ)*(Real.log (X:ℝ))^A) ≤ (1/2)*(X:ℝ))
    (h₂ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ)*(Real.log (X:ℝ))^A) ≤ (1/2)*(X:ℝ)) :
    (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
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
  have hex : ∀ M : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=M ∧ q < p ∧ (p-q)^2 ≤ M ∧ (p-q+1).primeFactorsList.length ≤ 3) ↔
      (∃ p ∈ Finset.range (M+1), Nat.Prime p ∧ Nat.Prime (M-p) ∧ M-p < p ∧ (p-(M-p))^2 ≤ M ∧ ((p-(M-p))+1).primeFactorsList.length ≤ 3) := by
    intro M
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hlt, hsq, hlen⟩
      have hMp : M - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_⟩
      rw [hMp]
      exact ⟨hq, hlt, hsq, hlen⟩
    · rintro ⟨p, hp, hpp, hq, hlt, hsq, hlen⟩
      have hple : p ≤ M := by
        have := Finset.mem_range.mp hp
        omega
      exact ⟨p, M - p, hpp, hq, by omega, hlt, hsq, hlen⟩
  have hb : ∀ n : ℕ, bad n ↔ (Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3)) := by
    intro n
    simp only [bad]
    constructor
    · rintro ⟨he, hc⟩
      exact ⟨he, fun hx => hc ((hex n).mpr hx)⟩
    · rintro ⟨he, hc⟩
      exact ⟨he, fun hx => hc ((hex n).mp hx)⟩
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)) ⊆
      ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))) ∪ ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hbad⟩ := hn
    have hp : Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3) := (hb n).mp hbad
    rcases Finset.mem_Ioc.mp hmem with ⟨hlo, hhi⟩
    by_cases h : n ≤ (3*X)/4
    · exact Or.inl ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩
    · have hgt : (3*X)/4 < n := by omega
      exact Or.inr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩
  have hcard := Finset.card_le_card hsub
  have hcu := Finset.card_union_le ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))) ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3)))
  have hnat : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card
      ≤ ((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card + ((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card := le_trans hcard hcu
  have hR : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)
      ≤ (((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) := by
    exact_mod_cast hnat
  have hmul : (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)) * (Real.log (X:ℝ))^A
      ≤ ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ)) * (Real.log (X:ℝ))^A :=
    mul_le_mul_of_nonneg_right hR hL
  have hexp : ((((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ)) * (Real.log (X:ℝ))^A
      = (((Finset.Ioc (X/2) ((3*X)/4)).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) * (Real.log (X:ℝ))^A + (((Finset.Ioc ((3*X)/4) X).filter (fun n : ℕ => Even n ∧ ¬ (∃ p ∈ Finset.range (n+1), Nat.Prime p ∧ Nat.Prime (n-p) ∧ n-p < p ∧ (p-(n-p))^2 ≤ n ∧ ((p-(n-p))+1).primeFactorsList.length ≤ 3))).card : ℝ) * (Real.log (X:ℝ))^A := by ring
  linarith [hmul, b1, b2, hexp]
