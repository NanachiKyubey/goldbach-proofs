import Mathlib

-- child 1 zh: 3 的倍数上的坏偶数在中点半区间内仍满足对数幂节省（该支奇异级数带额外因子 2）。
-- child 1 en: The bad even targets divisible by 3 still satisfy the log-power saving on (X/2, X].
-- child 2 zh: 不是 3 的倍数的坏偶数在中点半区间内仍满足对数幂节省。
-- child 2 en: The bad even targets not divisible by 3 still satisfy the log-power saving on (X/2, X].
theorem Conjectures.Cuts.Cut1dccc0002792ab64d1c48ec6
    (h₁ : (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3;
      ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (({n : ℕ | n ∈ (Finset.Ioc (X/2) X : Set ℕ) ∧ bad n ∧ 3 ∣ n}).ncard : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ)/2))
    (h₂ : (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3;
      ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (({n : ℕ | n ∈ (Finset.Ioc (X/2) X : Set ℕ) ∧ bad n ∧ ¬ 3 ∣ n}).ncard : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ)/2))
    : (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3;
      ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  classical
  dsimp only []
  set bad : ℕ → Prop := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3 with hbad
  intro A
  obtain ⟨X₁, hX₁⟩ := h₁ A
  obtain ⟨X₂, hX₂⟩ := h₂ A
  refine ⟨max 2 (max X₁ X₂), fun X hX => ?_⟩
  have hX20 : 2 ≤ X := le_trans (le_max_left 2 (max X₁ X₂)) hX
  have hX1 : X₁ ≤ X := le_trans (le_max_left X₁ X₂) (le_trans (le_max_right 2 (max X₁ X₂)) hX)
  have hX2 : X₂ ≤ X := le_trans (le_max_right X₁ X₂) (le_trans (le_max_right 2 (max X₁ X₂)) hX)
  have hA := hX₁ X hX1
  have hB := hX₂ X hX2
  have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : (0 : ℝ) ≤ Real.log (X : ℝ) := Real.log_nonneg h1X
  have hpow : (0 : ℝ) ≤ (Real.log (X : ℝ))^A := pow_nonneg hlog A
  have hEq1 : (@Finset.filter ℕ (fun n : ℕ => bad n ∧ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card
      = ({n : ℕ | n ∈ (Finset.Ioc (X/2) X : Set ℕ) ∧ bad n ∧ 3 ∣ n}).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  have hEq2 : (@Finset.filter ℕ (fun n : ℕ => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card
      = ({n : ℕ | n ∈ (Finset.Ioc (X/2) X : Set ℕ) ∧ bad n ∧ ¬ 3 ∣ n}).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [Finset.coe_filter]
  have hA' : ((@Finset.filter ℕ (fun n : ℕ => bad n ∧ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ)/2 := by
    rw [hEq1]
    exact hA
  have hB' : ((@Finset.filter ℕ (fun n : ℕ => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n : ℕ => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ) * (Real.log (X : ℝ))^A ≤ (X : ℝ)/2 := by
    rw [hEq2]
    exact hB
  have hsub : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X))
      ⊆ (@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X))
        ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases hc : 3 ∣ n
    · exact Or.inl ⟨hn.1, hn.2, hc⟩
    · exact Or.inr ⟨hn.1, hn.2, hc⟩
  have hcard : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card
      ≤ (@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card
        + (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card := by
    have hs : (@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card
        ≤ ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X))
          ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X))).card :=
      Finset.card_le_card hsub
    have hu : ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X))
          ∪ (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X))).card
        ≤ (@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card
          + (@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card :=
      Finset.card_union_le _ _
    exact le_trans hs hu
  have hcast : ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)
      ≤ ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ)
        + ((@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ) := by
    exact_mod_cast hcard
  have hmul := mul_le_mul_of_nonneg_right hcast hpow
  calc ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ) * (Real.log (X : ℝ))^A
      ≤ (((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ)
        + ((@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ)) * (Real.log (X : ℝ))^A := hmul
    _ = ((@Finset.filter ℕ (fun n => bad n ∧ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ) * (Real.log (X : ℝ))^A
        + ((@Finset.filter ℕ (fun n => bad n ∧ ¬ 3 ∣ n) (Classical.decPred (fun n => bad n ∧ ¬ 3 ∣ n)) (Finset.Ioc (X/2) X)).card : ℝ) * (Real.log (X : ℝ))^A := by ring
    _ ≤ (X : ℝ)/2 + (X : ℝ)/2 := by linarith
    _ = (X : ℝ) := by ring
