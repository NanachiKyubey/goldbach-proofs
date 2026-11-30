import Mathlib

-- child 1 zh: 半区间左段中七因子乘积移位的例外数为对数幂节省。
-- child 1 en: On the left part of the half-interval, seven-factor product-shift exceptions have a logarithmic-power saving.
-- child 2 zh: 半区间右段中七因子乘积移位的例外数为对数幂节省。
-- child 2 en: On the right part of the half-interval, seven-factor product-shift exceptions have a logarithmic-power saving.

theorem Conjectures.Cuts.Cut2b33097fea951e07d9eac775
    (h₁ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (1/2)*(X : ℝ))
    (h₂ : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (1/2)*(X : ℝ)) :
    (let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  classical
  intro bad A
  obtain ⟨X₁, hT₁⟩ := h₁ A
  obtain ⟨X₂, hT₂⟩ := h₂ A
  refine ⟨max (max X₁ X₂) 1, ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_right (max X₁ X₂) 1) hX
  have hXt1 : X₁ ≤ X := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left (max X₁ X₂) 1)) hX
  have hXt2 : X₂ ≤ X := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left (max X₁ X₂) 1)) hX
  have b1 := hT₁ X hXt1
  have b2 := hT₂ X hXt2
  have hex2 : ∀ n : ℕ, (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7) ↔ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)) := by
    intro n
    constructor
    · rintro ⟨p, q, hp, hq, hpq, hl⟩
      have hq2 : 2 ≤ q := hq.two_le
      have hnp : n - p = q := by omega
      refine ⟨p, Finset.mem_range.mpr (by omega), hp, ?_, ?_⟩
      · rw [hnp]; exact hq
      · rw [hnp]; exact hl
    · rintro ⟨p, hp, hpp, hqq, hl⟩
      have hple := Finset.mem_range.mp hp
      exact ⟨p, n - p, hpp, hqq, by omega, hl⟩
  have hbad : ∀ n : ℕ, bad n ↔ (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) n := by
    intro n
    constructor
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mpr hx)⟩
    · rintro ⟨h6, hc⟩
      exact ⟨h6, fun hx => hc ((hex2 n).mp hx)⟩
  have hff : @Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X) = (Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) := by
    ext n
    rw [@Finset.mem_filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X) n]
    conv_rhs => rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, (hbad n).mp h.2⟩, fun h => ⟨h.1, (hbad n).mpr h.2⟩⟩
  rw [hff]
  have hunion : Finset.Ioc (X/2) X = Finset.Ioc (X/2) (3*X/4) ∪ Finset.Ioc (3*X/4) X := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hsplit : (Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) = (Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) ∪ (Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7))) := by
    rw [hunion, Finset.filter_union]
  have hcard : ((Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card ≤ ((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card + ((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card := by
    rw [hsplit]
    exact Finset.card_union_le _ _
  have hR : (((Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) ≤ (((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) + (((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) := by
    exact_mod_cast hcard
  have hlognn : (0:ℝ) ≤ (Real.log (X : ℝ))^A := by positivity
  have c1 : (((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X:ℝ))^A ≤ (1/2)*(X:ℝ) := b1
  have c2 : (((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X:ℝ))^A ≤ (1/2)*(X:ℝ) := b2
  have hmult : (((Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X:ℝ))^A
      ≤ (((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X:ℝ))^A + (((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ)*(Real.log (X:ℝ))^A := by
    have : (((Finset.Ioc (X/2) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) ≤ (((Finset.Ioc (X/2) (3*X/4)).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) + (((Finset.Ioc (3*X/4) X).filter (fun n : ℕ => 6 ∣ n ∧ ¬ (∃ p ∈ Finset.range (n+1), (Nat.Prime p ∧ Nat.Prime (n-p) ∧ (2*p*(n-p)+1).primeFactorsList.length ≤ 7)))).card : ℝ) := hR
    nlinarith [this, hlognn]
  linarith [hmult, c1, c2]
