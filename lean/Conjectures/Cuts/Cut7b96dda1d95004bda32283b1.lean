import Mathlib

-- child 1 en: Bound the long-window count of even targets whose locally admissible gap-six prime-pair supply, scaled by log cubed over n+1, falls below one.
-- child 1 zh: 将满足互素条件的间距六素数对数乘以对数三次方再除以 n+1，证明供应量低于一的偶数目标具有任意对数幂节省。
-- child 2 en: Obtain arbitrary logarithmic savings for the sum of squared positive deficits between that pair supply and the true triple count scaled by log to the fifth over n+1.
-- child 2 zh: 比较归一化素数对供应量与按对数五次方归一化的三素数表示数，证明正亏损的平方和具有任意对数幂节省。

theorem Conjectures.Cuts.Cut7b96dda1d95004bda32283b1
    (supply : let M := fun n : ℕ =>
        ((((Finset.range (n+1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q+6) ∧
          Nat.Coprime (n-q) 6)).card : ℝ) * Real.log (n+2 : ℝ)^3) / (n+1 : ℝ)
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ (7 / 120 + ε) ≤ (H : ℝ) →
          (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) →
          (((Finset.Icc (X-H) X).filter (fun n => Even n ∧ M n < 1)).card : ℝ) ≤
            C * (H : ℝ) / (1 + Real.log (X : ℝ))^A)
    (dispersion : let M := fun n : ℕ =>
        ((((Finset.range (n+1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q+6) ∧
          Nat.Coprime (n-q) 6)).card : ℝ) * Real.log (n+2 : ℝ)^3) / (n+1 : ℝ)
      let R := fun n : ℕ => ((Finset.range (n+1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n-p) ∧ Nat.Prime (n-p+6))).card
      let scale := fun n : ℕ => Real.log (n+2 : ℝ)^5 / (n+1 : ℝ)
      ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
        ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ (7 / 120 + ε) ≤ (H : ℝ) →
          (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) →
          (∑ n ∈ (Finset.Icc (X-H) X).filter Even,
            (max 0 (M n - (R n : ℝ) * scale n))^2) ≤ C * (H : ℝ) / (1 + Real.log (X : ℝ))^A) :
    (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 : ℕ), ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑{x12 ∈ Finset.Icc (x6 - x7) x6 | Even x12 ∧ ¬(0 : ℕ) < {x13 ∈ Finset.range (x12 + (1 : ℕ)) | Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ Nat.Prime (x12 - x13 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ x3) := by
  classical
  let M := fun n : ℕ =>
        ((((Finset.range (n+1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q+6) ∧
          Nat.Coprime (n-q) 6)).card : ℝ) * Real.log (n+2 : ℝ)^3) / (n+1 : ℝ)
  let R := fun n : ℕ => ((Finset.range (n+1)).filter (fun p =>
        Nat.Prime p ∧ Nat.Prime (n-p) ∧ Nat.Prime (n-p+6))).card
  let scale := fun n : ℕ => Real.log (n+2 : ℝ)^5 / (n+1 : ℝ)
  intro ε hε A
  obtain ⟨C, hC, T, hSupply⟩ := supply ε hε A
  obtain ⟨D, hD, U, hDisp⟩ := dispersion ε hε A
  refine ⟨C+D, add_pos hC hD, max T U, ?_⟩
  intro X H hX hHX hlo hhi
  let W := Finset.Icc (X-H) X
  let E := W.filter Even
  let loss := fun n => (max 0 (M n - (R n : ℝ) * scale n))^2
  have hs : ((W.filter (fun n => Even n ∧ M n < 1)).card : ℝ) ≤
      C * H / (1 + Real.log (X : ℝ))^A :=
    hSupply X H (le_trans (le_max_left _ _) hX) hHX hlo hhi
  have hd : (∑ n ∈ E, loss n) ≤ D * H / (1 + Real.log (X : ℝ))^A :=
    hDisp X H (le_trans (le_max_right _ _) hX) hHX hlo hhi
  have charge (n : ℕ) : (if ¬ 0 < R n then (1 : ℝ) else 0) ≤
      (if M n < 1 then 1 else 0) + loss n := by
    by_cases h : 0 < R n
    · simp only [h, not_true_eq_false, ite_false]
      have hnn : 0 ≤ loss n := sq_nonneg _
      split_ifs <;> linarith
    · have hz : R n = 0 := by omega
      simp only [h, not_false_eq_true, ite_true]
      by_cases small : M n < 1
      · rw [if_pos small]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · have hm : 1 ≤ M n := le_of_not_gt small
        simp only [if_neg small, zero_add, loss, hz, Nat.cast_zero, zero_mul, sub_zero,
          max_eq_right (le_trans zero_le_one hm)]
        simpa using (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hm 2)
  have ht := Finset.sum_le_sum (s := E) (fun n _ => charge n)
  rw [Finset.sum_add_distrib] at ht
  have hcount (P : ℕ → Prop) [DecidablePred P] :
      (∑ n ∈ E, (if P n then (1 : ℝ) else 0)) =
      ((W.filter (fun n => Even n ∧ P n)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [E, Finset.filter_filter]
  rw [hcount, hcount] at ht
  change ((W.filter (fun n => Even n ∧ ¬ 0 < R n)).card : ℝ) ≤ _
  calc
    _ ≤ _ := ht
    _ ≤ _ := add_le_add hs hd
    _ = _ := by ring
