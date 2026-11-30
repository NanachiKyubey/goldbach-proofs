import Mathlib

open Finset

-- child 1 zh: 在短窗内，对两端均在中央半区的素数对计数按对数和局部素因子归一化，其在偶数目标上的平均值最终有一致正下界。
-- child 1 en: The even-target mean of the central prime-pair count, normalized by logarithms and local prime factors, stays uniformly positive in the short windows.
-- child 2 zh: 对同一归一化计数，仅对低于窗口均值一半的部分计算平方亏损；其和对窗口长度具有任意对数幂节省。
-- child 2 en: The sum of squared shortfalls below half the window mean of the normalized counts saves every logarithmic power relative to the window length.

theorem Conjectures.Cuts.Cut21b586bada851fcb88150087
    (hMean : by
      classical
      exact
        let Z := fun n : ℕ =>
          let R := ((Finset.range (n+1)).filter (fun p =>
            n ≤ 4*p ∧ 4*p ≤ 3*n ∧ Nat.Prime p ∧ Nat.Prime (n-p))).card
          let s := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          (R:ℝ) * (Real.log n)^2 / ((n:ℝ)*s)
        let W := fun X H : ℕ => (Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n)
        let avg := fun X H : ℕ => (∑ n ∈ W X H, Z n) / ((W X H).card : ℝ)
        ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ T : ℕ,
          ∀ X H : ℕ, T ≤ X → H ≤ X → H^2 ≤ X →
            (X:ℝ)^(7/120:ℝ) * (Real.log X)^B ≤ (H:ℝ) →
            c ≤ avg X H)
    (hDeficit : by
      classical
      exact
        let Z := fun n : ℕ =>
          let R := ((Finset.range (n+1)).filter (fun p =>
            n ≤ 4*p ∧ 4*p ≤ 3*n ∧ Nat.Prime p ∧ Nat.Prime (n-p))).card
          let s := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          (R:ℝ) * (Real.log n)^2 / ((n:ℝ)*s)
        let W := fun X H : ℕ => (Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n)
        let avg := fun X H : ℕ => (∑ n ∈ W X H, Z n) / ((W X H).card : ℝ)
        ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ T : ℕ,
          ∀ X H : ℕ, T ≤ X → H ≤ X → H^2 ≤ X →
            (X:ℝ)^(7/120:ℝ) * (Real.log X)^B ≤ (H:ℝ) →
            (∑ n ∈ W X H, (max 0 (avg X H / 2 - Z n))^2) ≤ C*(H:ℝ)/(Real.log X)^A)
    : (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1) := by
  classical
  have lowerThreshold {X H : ℕ} {Bi B : ℝ}
      (hX : 8 ≤ X) (hB : Bi ≤ B)
      (hH : (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log X) ^ B ≤ (H : ℝ)) :
      (X : ℝ) ^ (7 / 120 : ℝ) * (Real.log X) ^ Bi ≤ (H : ℝ) := by
    have h3 : (3 : ℝ) ≤ X := by exact_mod_cast (show 3 ≤ X by omega)
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    have hlogX : (1 : ℝ) ≤ Real.log X := hlog3.trans (Real.log_le_log (by norm_num) h3)
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlogX hB)
      (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans hH
  have charge    (W E : Finset ℕ) (Z : ℕ → ℝ) (μ c : ℝ)
      (hEW : E ⊆ W) (hzero : ∀ n ∈ E, Z n = 0) (hc : 0 < c) (hμ : c ≤ μ) :
      (E.card : ℝ) * (c/2)^2 ≤ ∑ n ∈ W, (max 0 (μ/2-Z n))^2 := by
    have hc2 : 0 ≤ c/2 := div_nonneg hc.le (by norm_num)
    have hμ2 : c/2 ≤ μ/2 := by gcongr
    calc
      (E.card : ℝ) * (c/2)^2 = ∑ _n ∈ E, (c/2)^2 := by simp
      _ ≤ ∑ n ∈ E, (max 0 (μ/2-Z n))^2 := by
        apply sum_le_sum
        intro n hn
        rw [hzero n hn, sub_zero]
        exact pow_le_pow_left₀ hc2 (hμ2.trans (le_max_right _ _)) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hEW (fun n _ _ => sq_nonneg _)
  let Z := fun n : ℕ =>
    let R := ((Finset.range (n+1)).filter (fun p =>
      n ≤ 4*p ∧ 4*p ≤ 3*n ∧ Nat.Prime p ∧ Nat.Prime (n-p))).card
    let s := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    (R:ℝ) * (Real.log n)^2 / ((n:ℝ)*s)
  let W := fun X H : ℕ => (Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n)
  let avg := fun X H : ℕ => (∑ n ∈ W X H, Z n) / ((W X H).card : ℝ)
  intro A hA
  obtain ⟨c, B₁, hc, hB₁, T₁, hmean⟩ := hMean
  obtain ⟨B₂, C, hB₂, hC, T₂, hdef⟩ := hDeficit A hA
  refine ⟨max B₁ B₂, C/(c/2)^2, hB₁.trans_le (le_max_left _ _), by positivity,
    max (max T₁ T₂) 8, ?_⟩
  intro X H hX hHX hshort hsize
  have hX8 : 8 ≤ X := by omega
  have hX1 : T₁ ≤ X := by omega
  have hX2 : T₂ ≤ X := by omega
  have hm : c ≤ avg X H := hmean X H hX1 hHX hshort
    (lowerThreshold hX8 (le_max_left B₁ B₂) hsize)
  have hd : (∑ n ∈ W X H, (max 0 (avg X H / 2 - Z n))^2) ≤ C*(H:ℝ)/(Real.log X)^A :=
    hdef X H hX2 hHX hshort (lowerThreshold hX8 (le_max_right B₁ B₂) hsize)
  let E := (Finset.Icc (X-H) X).filter (fun n => 4 ≤ n ∧ Even n ∧
    ∀ p ∈ Finset.range (n+1), ¬ (Nat.Prime p ∧ Nat.Prime (n-p)))
  have hsub : E ⊆ W X H := by
    intro n hn
    obtain ⟨hi, hn4, he, _⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi, hn4, he⟩
  have hz (n : ℕ) (hn : n ∈ E) : Z n = 0 := by
    have hno := (Finset.mem_filter.mp hn).2.2.2
    have empty : ((Finset.range (n+1)).filter (fun p =>
        n ≤ 4*p ∧ 4*p ≤ 3*n ∧ Nat.Prime p ∧ Nat.Prime (n-p))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpRange, _, _, hprime, hprime'⟩ := Finset.mem_filter.mp hp
      exact hno p hpRange ⟨hprime,hprime'⟩
    simp [Z, empty]
  have hmass := (charge (W X H) E Z (avg X H) c hsub hz hc hm).trans hd
  change (E.card:ℝ) ≤ C/(c/2)^2 * (H:ℝ)/(Real.log X)^A
  calc
    (E.card:ℝ) ≤ (C*(H:ℝ)/(Real.log X)^A)/(c/2)^2 :=
      (le_div_iff₀ (by positivity)).mpr hmass
    _ = _ := by ring
