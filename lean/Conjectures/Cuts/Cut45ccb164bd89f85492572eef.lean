import Mathlib

open Finset

-- child 1 zh: 对每个合法进制和至少含两个数字的字母表，恰有 k+1 位的允许正整数共有 |D 去掉零|·|D|^k 个。
-- child 1 en: For each admissible base and alphabet with at least two digits, the exact (k+1)-digit population equals the number of allowed nonzero leading digits times |D|^k.
-- child 2 zh: 对每个合法进制和字母表，存在统一正数 C，使每个完整的 k+1 位区间中不能表成两素数之和的允许偶数至多有 C·(√|D|)^k 个。
-- child 2 en: For each admissible base and alphabet there is a positive C bounding the exceptional even targets in each full (k+1)-digit block by C times (sqrt |D|)^k.

theorem Conjectures.Cuts.Cut45ccb164bd89f85492572eef
    (h₁ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∀ k : ℕ, ((Finset.Ico (b ^ k) (b ^ (k + 1))).filter
        (fun n => (b.digits n).all (fun d => decide (d ∈ D)))).card =
        (D.erase 0).card * D.card ^ k)
    (h₂ : ∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card →
      ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
        ((((Finset.Ico (b ^ k) (b ^ (k + 1))).filter
          (fun n => (b.digits n).all (fun d => decide (d ∈ D)))).filter
          (fun n => Even n ∧ ∀ p ∈ Finset.range (n + 1),
            ¬ (Nat.Prime p ∧ Nat.Prime (n - p)))).card : ℝ) ≤
          C * (Real.sqrt (D.card : ℝ)) ^ k) :
    (∀ b : ℕ, 2 ≤ b → ∀ D : Finset ℕ, D ⊆ Finset.range b → 2 ≤ D.card → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → let A := (Finset.Icc 1 X).filter (fun n => (b.digits n).all (fun d => decide (d ∈ D))); let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ((@Finset.filter ℕ bad (Classical.decPred bad) A).card : ℝ) ≤ C * Real.sqrt (A.card : ℝ)) := by
  classical
  intro b hb D hD hd
  obtain ⟨C, hC, hblock⟩ := h₂ b hb D hD hd
  let r := Real.sqrt (D.card : ℝ)
  have hr : 1 < r :=
    Real.one_lt_sqrt_two.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hd))
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 = (D.card : ℝ) := Real.sq_sqrt (by positivity)
  let A (X : ℕ) := (Finset.Icc 1 X).filter
    (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
  let S (j : ℕ) := (Finset.Ico (b ^ j) (b ^ (j + 1))).filter
    (fun n => (b.digits n).all (fun d => decide (d ∈ D)))
  let bad := fun n : ℕ => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n
  let instBad : DecidablePred bad := Classical.decPred bad
  have hlead : 1 ≤ (D.erase 0).card := by
    by_cases h : 0 ∈ D
    · have := Finset.card_erase_add_one h
      omega
    · simpa [Finset.erase_eq_of_notMem h] using (show 1 ≤ D.card by omega)
  refine ⟨C * r ^ 2 / (r - 1), by positivity, b, ?_⟩
  intro X hX
  change (((A X).filter bad).card : ℝ) ≤ (C * r ^ 2 / (r - 1)) * Real.sqrt ((A X).card : ℝ)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.log_pos (by omega : 1 < b) hX).ne'
  have hfloor : b ^ (k + 1) ≤ X := by
    simpa only [hk] using Nat.pow_log_le_self b (by omega : X ≠ 0)
  have hceil : X < b ^ (k + 2) := by
    simpa only [hk] using Nat.lt_pow_succ_log_self (by omega : 1 < b) X
  have hsub : S k ⊆ A X := by
    intro n hn
    obtain ⟨hn, hdigits⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by omega)).trans hlo, by omega⟩, hdigits⟩
  have hpop : D.card ^ k ≤ (A X).card := calc
    D.card ^ k ≤ (D.erase 0).card * D.card ^ k := by simpa using Nat.mul_le_mul_right (D.card ^ k) hlead
    _ = (S k).card := (h₁ b hb D hD hd k).symm
    _ ≤ (A X).card := Finset.card_le_card hsub
  have hsqrt : r ^ k ≤ Real.sqrt ((A X).card : ℝ) := by
    have hsq : (r ^ k) ^ 2 = (D.card : ℝ) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr2]
    have hreal : (D.card : ℝ) ^ k ≤ ((A X).card : ℝ) := by exact_mod_cast hpop
    rw [← hsq] at hreal
    simpa [Real.sqrt_sq (show 0 ≤ r ^ k by positivity)] using Real.sqrt_le_sqrt hreal
  have hcover : (A X).filter bad ⊆ (Finset.range (k + 2)).biUnion (fun j => (S j).filter bad) := by
    intro n hn
    obtain ⟨hA, hbad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hbounds, hdigits⟩ := Finset.mem_filter.mp hA
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hbounds
    have hn0 : n ≠ 0 := by omega
    refine Finset.mem_biUnion.mpr ⟨Nat.log b n, Finset.mem_range.mpr
      (Nat.log_lt_of_lt_pow hn0 (hnX.trans_lt hceil)), Finset.mem_filter.mpr ⟨?_, hbad⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self b hn0,
      Nat.lt_pow_succ_log_self (by omega) n⟩, hdigits⟩
  have hcount := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hfinite (j : ℕ) : (S j).filter bad = (S j).filter
      (fun n => Even n ∧ ∀ p ∈ Finset.range (n + 1), ¬ (Nat.Prime p ∧ Nat.Prime (n - p))) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨he, hnone⟩
      refine ⟨he, ?_⟩
      intro p hp hpair
      have := Finset.mem_range.mp hp
      exact hnone ⟨p, n - p, hpair.1, hpair.2, by omega⟩
    · rintro ⟨he, hnone⟩
      refine ⟨he, ?_⟩
      rintro ⟨p, q, hp, hq, hsum⟩
      exact hnone p (Finset.mem_range.mpr (by omega)) ⟨hp, by rwa [show n - p = q by omega]⟩
  have hsum : (((A X).filter bad).card : ℝ) ≤ C * ∑ j ∈ Finset.range (k + 2), r ^ j := calc
    _ ≤ ∑ j ∈ Finset.range (k + 2), (((S j).filter bad).card : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ j ∈ Finset.range (k + 2), C * r ^ j := by
      apply Finset.sum_le_sum
      intro j _
      rw [hfinite]
      exact hblock j
    _ = _ := (Finset.mul_sum ..).symm
  have hgeom : (∑ j ∈ Finset.range (k + 2), r ^ j) ≤ r ^ k * r ^ 2 / (r - 1) := by
    apply (le_div_iff₀ (by linarith : 0 < r - 1)).mpr
    rw [geom_sum_mul, pow_add]
    linarith
  calc
    _ ≤ C * (r ^ k * r ^ 2 / (r - 1)) := hsum.trans (mul_le_mul_of_nonneg_left hgeom hC.le)
    _ = (C * r ^ 2 / (r - 1)) * r ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
