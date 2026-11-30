import Mathlib

-- child 1 zh: 坏目标按模四余零分类后的对数幂例外界。
-- child 1 en: Log-power exception bound for bad targets in the residue class zero modulo four.
-- child 2 zh: 坏目标按模四余二分类后的对数幂例外界。
-- child 2 en: Log-power exception bound for bad targets in the residue class two modulo four.

theorem Conjectures.Cuts.Cutad1c52e21bed86ac7c953e08
    (h0 : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Ioc (X / 2) X ∧
        (Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ q < p ∧
          (p - q) ^ 2 ≤ n ∧ (p - q + 1).primeFactorsList.length ≤ 3) ∧ n % 4 = 0} : ℝ) *
        (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 2)
    (h2 : ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (Set.ncard {n : ℕ | n ∈ Finset.Ioc (X / 2) X ∧
        (Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧ q < p ∧
          (p - q) ^ 2 ≤ n ∧ (p - q + 1).primeFactorsList.length ≤ 3) ∧ n % 4 = 2} : ℝ) *
        (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) / 2) :
    (let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ q < p ∧ (p-q)^2 ≤ n ∧ (p-q+1).primeFactorsList.length ≤ 3;
      ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  classical
  dsimp only
  intro A
  obtain ⟨X0, hX0⟩ := h0 A
  obtain ⟨X2, hX2⟩ := h2 A
  refine ⟨max X0 X2, ?_⟩
  intro X hX
  let s : Finset ℕ := Finset.Ioc (X / 2) X
  let P : ℕ → Prop := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n ∧
    q < p ∧ (p - q) ^ 2 ≤ n ∧ (p - q + 1).primeFactorsList.length ≤ 3
  change ((@Finset.filter ℕ P (Classical.decPred P) s).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ)
  rw [Finset.filter_congr_decidable (s := s) (p := P)]
  have hX0' : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX2' : X2 ≤ X := le_trans (le_max_right _ _) hX
  have hsub : s.filter P ⊆ (s.filter (fun n => P n ∧ n % 4 = 0)) ∪
      (s.filter (fun n => P n ∧ n % 4 = 2)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    obtain ⟨hmem, hbad⟩ := hn
    rcases hbad.1 with ⟨k, hk⟩
    have hmod : n % 4 = 0 ∨ n % 4 = 2 := by omega
    rcases hmod with h | h
    · exact Or.inl ⟨hmem, hbad, h⟩
    · exact Or.inr ⟨hmem, hbad, h⟩
  have hcard : (s.filter P).card ≤ (s.filter (fun n => P n ∧ n % 4 = 0)).card +
      (s.filter (fun n => P n ∧ n % 4 = 2)).card := by
    calc
      (s.filter P).card ≤ ((s.filter (fun n => P n ∧ n % 4 = 0)) ∪
          (s.filter (fun n => P n ∧ n % 4 = 2))).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hcardR : ((s.filter P).card : ℝ) ≤
      ((s.filter (fun n => P n ∧ n % 4 = 0)).card : ℝ) +
      ((s.filter (fun n => P n ∧ n % 4 = 2)).card : ℝ) := by exact_mod_cast hcard
  have hset0 : (Set.ncard {n : ℕ | n ∈ s ∧ P n ∧ n % 4 = 0} : ℕ) =
      (s.filter (fun n => P n ∧ n % 4 = 0)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp
  have hset2 : (Set.ncard {n : ℕ | n ∈ s ∧ P n ∧ n % 4 = 2} : ℕ) =
      (s.filter (fun n => P n ∧ n % 4 = 2)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp
  have hlog : (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ A := by
    have : (0 : ℝ) ≤ Real.log (X : ℝ) := by
      rcases Nat.eq_zero_or_pos X with hz | hp
      · simp [hz]
      · exact Real.log_nonneg (by exact_mod_cast hp)
    exact pow_nonneg this A
  have b0 := hX0 X hX0'
  have b2 := hX2 X hX2'
  have hset0' := hset0
  have hset2' := hset2
  simp only [s, P] at hset0' hset2'
  rw [hset0'] at b0
  rw [hset2'] at b2
  have hstep : ((s.filter P).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤
      (((s.filter (fun n => P n ∧ n % 4 = 0)).card : ℝ) +
        ((s.filter (fun n => P n ∧ n % 4 = 2)).card : ℝ)) * (Real.log (X : ℝ)) ^ A :=
    mul_le_mul_of_nonneg_right hcardR hlog
  nlinarith [hstep, b0, b2]
