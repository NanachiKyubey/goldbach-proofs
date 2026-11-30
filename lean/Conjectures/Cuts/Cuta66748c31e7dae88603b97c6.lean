import Mathlib

open scoped BigOperators

-- child 1 zh: 除去任意对数幂节省的例外，六的倍数有至少 X 除以 log X 的六次幂个粗糙素数对，粗糙截点为 X 的二十四次方根。
-- child 1 en: Outside an arbitrary log-saving exceptional set, multiples of six have at least X over log to the sixth rough prime pairs at the twenty-fourth root of X.
-- child 2 zh: 除去任意对数幂节省的例外，粗糙素数对按不同素因子计算的总对数惩罚至多为对数乘以 3/2 倍配对数。
-- child 2 en: Outside an arbitrary log-saving exceptional set, the distinct-prime log penalty of rough pairs is at most three halves of log X per pair.
-- child 3 zh: 除去任意对数幂节省的例外，粗糙素数对中移位乘积有平方因子的配对数至多为 X 除以八倍 log X 的六次幂。
-- child 3 en: Outside an arbitrary log-saving exceptional set, at most X over eight times log to the sixth rough pairs have a repeated prime factor.

theorem Conjectures.Cuts.Cuta66748c31e7dae88603b97c6
    (hMass : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)
      let Q := fun n p : ℕ => 2 * p * (n - p) + 1
      let R := fun n : ℕ => (P n).filter (fun p =>
        (Q n p).primeFactorsList.all (fun r : ℕ => decide (X ≤ r^24)) = true)
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        (X : ℝ) / (Real.log (X : ℝ))^6 > ((R n).card : ℝ))).card : ℝ) * Real.log (X : ℝ)^A ≤ (X : ℝ) / 3)
    (hPenalty : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)
      let Q := fun n p : ℕ => 2 * p * (n - p) + 1
      let R := fun n : ℕ => (P n).filter (fun p =>
        (Q n p).primeFactorsList.all (fun r : ℕ => decide (X ≤ r^24)) = true)
      let W := fun m : ℕ => (m.primeFactorsList.dedup.map (fun r : ℕ =>
        max 0 (Real.log (X : ℝ) - 3 * Real.log (r : ℝ)))).sum
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        3 * ((R n).card : ℝ) * Real.log (X : ℝ) / 2 < ∑ p ∈ R n, W (Q n p))).card : ℝ) * Real.log (X : ℝ)^A ≤ (X : ℝ) / 3)
    (hSquares : ∀ A : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)
      let Q := fun n p : ℕ => 2 * p * (n - p) + 1
      let R := fun n : ℕ => (P n).filter (fun p =>
        (Q n p).primeFactorsList.all (fun r : ℕ => decide (X ≤ r^24)) = true)
      let S := fun n : ℕ => (R n).filter (fun p => ¬ (Q n p).primeFactorsList.Nodup)
      (((Finset.Ioc (X / 2) X).filter (fun n => 6 ∣ n ∧
        (X : ℝ) / (Real.log (X : ℝ))^6 / 8 < ((S n).card : ℝ))).card : ℝ) * Real.log (X : ℝ)^A ≤ (X : ℝ) / 3) :
    (let bad := fun n : ℕ => 6 ∣ n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (2*p*q+1).primeFactorsList.length ≤ 7; ∀ A : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc (X/2) X)).card : ℝ)*(Real.log (X : ℝ))^A) ≤ (X : ℝ)) := by
  classical
  intro bad A
  obtain ⟨N₁, h₁⟩ := hMass A
  obtain ⟨N₂, h₂⟩ := hPenalty A
  obtain ⟨N₃, h₃⟩ := hSquares A
  refine ⟨max 2 (max N₁ (max N₂ N₃)), ?_⟩
  intro X hX
  have hTwo : 2 ≤ X := (le_max_left _ _).trans hX
  have hLarge : max N₁ (max N₂ N₃) ≤ X := (le_max_right _ _).trans hX
  have hX₁ : N₁ ≤ X := (le_max_left _ _).trans hLarge
  have hX₂ : N₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
  have hX₃ : N₃ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hLarge)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  let L := Real.log (X : ℝ)
  let T := (X : ℝ) / L^6
  have hT : 0 < T := div_pos (by exact_mod_cast (show 0 < X by omega)) (pow_pos hLog _)
  let P := fun n : ℕ => (Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime)
  let Q := fun n p : ℕ => 2 * p * (n - p) + 1
  let R := fun n : ℕ => (P n).filter (fun p =>
    (Q n p).primeFactorsList.all (fun r : ℕ => decide (X ≤ r^24)) = true)
  let W := fun m : ℕ => (m.primeFactorsList.dedup.map (fun r : ℕ =>
    max 0 (Real.log (X : ℝ) - 3 * Real.log (r : ℝ)))).sum
  let S := fun n : ℕ => (R n).filter (fun p => ¬ (Q n p).primeFactorsList.Nodup)
  let G := fun n : ℕ => (R n).filter (fun p => (Q n p).primeFactorsList.Nodup)
  let I := Finset.Ioc (X / 2) X
  let Mass := I.filter (fun n => 6 ∣ n ∧ (R n).card < T)
  let Penalty := I.filter (fun n => 6 ∣ n ∧ 3 * ((R n).card : ℝ) * L / 2 < ∑ p ∈ R n, W (Q n p))
  let Squares := I.filter (fun n => 6 ∣ n ∧ T / 8 < (S n).card)
  let Bad := @Finset.filter ℕ bad (Classical.decPred bad) I
  -- The list-weight bound follows the approach used in Cut77d5dcf781b3b62a523a97bf.
  have distinctPenaltyLower (m : ℕ) (hm : 0 < m) (hmX : m ≤ X^2)
      (hnd : m.primeFactorsList.Nodup) (hΩ : 8 ≤ m.primeFactorsList.length) :
      2 * L ≤ W m := by
    dsimp only [L, W]
    rw [List.dedup_eq_self.mpr hnd]
    have hLower (L : List ℕ) :
        (L.length : ℝ) * Real.log (X : ℝ) - 3 * (L.map (fun r : ℕ => Real.log (r : ℝ))).sum ≤
          (L.map (fun r : ℕ => max 0 (Real.log (X : ℝ) - 3 * Real.log (r : ℝ)))).sum := by
      induction L with
      | nil => simp
      | cons p L ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          linarith only [ih, le_max_right (0 : ℝ) (Real.log (X : ℝ) - 3 * Real.log (p : ℝ))]
    have hNe (x : ℝ) (hx : x ∈ m.primeFactorsList.map (fun r : ℕ => (r : ℝ))) : x ≠ 0 := by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast (Nat.prime_of_mem_primeFactorsList hr).ne_zero
    have hProduct : (m.primeFactorsList.map (fun r : ℕ => Real.log (r : ℝ))).sum =
        Real.log (m : ℝ) := by
      simpa only [← Nat.cast_list_prod, Nat.prod_primeFactorsList hm.ne', List.map_map,
        Function.comp_def] using (Real.log_list_prod hNe).symm
    have hLogM : Real.log (m : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm)
        (show (m : ℝ) ≤ (X : ℝ)^2 by exact_mod_cast hmX)
    have hLogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have hCount := mul_le_mul_of_nonneg_right
      (show (8 : ℝ) ≤ (m.primeFactorsList.length : ℝ) by exact_mod_cast hΩ) hLogX
    have hCharged := hLower m.primeFactorsList
    rw [hProduct] at hCharged
    linarith only [hCharged, hLogM, hCount]
  have hSubset : Bad ⊆ (Mass ∪ Penalty) ∪ Squares := by
    intro n hn
    obtain ⟨hnI, hnSix, hnBad⟩ := (@Finset.mem_filter ℕ bad (Classical.decPred bad) I n).mp hn
    by_contra hNot
    have hM : T ≤ ((R n).card : ℝ) := by
      apply le_of_not_gt
      intro h
      exact hNot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hnI, hnSix, h⟩)))))
    have hP : (∑ p ∈ R n, W (Q n p)) ≤ 3 * ((R n).card : ℝ) * L / 2 := by
      apply le_of_not_gt
      intro h
      exact hNot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hnI, hnSix, h⟩)))))
    have hS : ((S n).card : ℝ) ≤ T / 8 := by
      apply le_of_not_gt
      intro h
      exact hNot (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hnI, hnSix, h⟩)))
    have hCover : R n ⊆ G n ∪ S n := by
      intro p hp
      by_cases hpG : (Q n p).primeFactorsList.Nodup
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, hpG⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, hpG⟩))
    have hCount : ((R n).card : ℝ) ≤ ((G n).card : ℝ) + ((S n).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
    have hEach (p : ℕ) (hp : p ∈ G n) : 2 * L ≤ W (Q n p) := by
      obtain ⟨hpR, hpNodup⟩ := Finset.mem_filter.mp hp
      have hpP : p ∈ P n := (Finset.mem_filter.mp hpR).1
      obtain ⟨hpRange, hpPrime, hqPrime⟩ := Finset.mem_filter.mp hpP
      have hpLe : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hpRange)
      have hSum : p + (n - p) = n := by omega
      have hnLe : n ≤ X := (Finset.mem_Ioc.mp hnI).2
      have hBound : Q n p ≤ X^2 := by
        have hSquare := Nat.mul_le_mul hpPrime.two_le hpPrime.two_le
        calc
          Q n p ≤ 2 * p * (n - p) + (p * p + (n - p) * (n - p)) := by
            dsimp only [Q]
            omega
          _ = (p + (n - p))^2 := by ring
          _ ≤ X^2 := by rw [hSum]; exact Nat.pow_le_pow_left hnLe 2
      apply distinctPenaltyLower (Q n p) (by dsimp only [Q]; omega) hBound hpNodup
      by_contra! hSmall
      exact hnBad ⟨p, n - p, hpPrime, hqPrime, hSum, by
        change (Q n p).primeFactorsList.length ≤ 7
        omega⟩
    have hTotal : ((G n).card : ℝ) * (2 * L) ≤ ∑ p ∈ R n, W (Q n p) := by
      calc
        _ = ∑ _p ∈ G n, 2 * L := by simp
        _ ≤ ∑ p ∈ G n, W (Q n p) := Finset.sum_le_sum hEach
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p _ _
          dsimp only [W]
          apply List.sum_nonneg
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          exact le_max_left _ _
    have hGood : 7 / 8 * ((R n).card : ℝ) ≤ ((G n).card : ℝ) := by
      linarith only [hM, hS, hCount]
    have hPositive : 0 < ((R n).card : ℝ) := hT.trans_le hM
    have hMult := mul_le_mul_of_nonneg_right hGood (show 0 ≤ 2 * L by positivity)
    linarith only [hP, hTotal, hMult, mul_pos hPositive hLog]
  have hCard : (Bad.card : ℝ) ≤ (Mass.card : ℝ) + (Penalty.card : ℝ) + (Squares.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSubset).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hTotal := mul_le_mul_of_nonneg_right hCard (pow_nonneg hLog.le A)
  rw [add_mul, add_mul] at hTotal
  have hMassBudget : (Mass.card : ℝ) * L^A ≤ (X : ℝ) / 3 := h₁ X hX₁
  have hPenaltyBudget : (Penalty.card : ℝ) * L^A ≤ (X : ℝ) / 3 := h₂ X hX₂
  have hSquareBudget : (Squares.card : ℝ) * L^A ≤ (X : ℝ) / 3 := h₃ X hX₃
  change (Bad.card : ℝ) * L^A ≤ (X : ℝ)
  linarith only [hTotal, hMassBudget, hPenaltyBudget, hSquareBudget]
