import Mathlib
import Conjectures.Goldbach.CentralGoldbachDyadic

/-!
# A global quantitative central Goldbach theorem

The dyadic theorem `Conjectures.Goldbach.BulkQuantitative.central_goldbach_dyadic` bounds
the number of even targets in `[Y, 2Y)` without a representation by two primes of the
central third by `K Y / (log Y)^21`.  Summing over the dyadic intervals `[2^j, 2^(j+1))`
that fill `[1, X]` gives the global bound: for every large `X`, all but
`2 K 3^21 · X / (log X)^21 + 2 √X` even numbers `n ≤ X` are sums of two primes both
lying in `[n/3, 2n/3]`.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace BulkQuantitative

open Finset Classical Filter
open scoped Topology

/-- Global quantitative central Goldbach: there are `C > 0` and `X₁` such that for every
`X ≥ X₁` all but `C X / (log X)^21 + 2 √X` even `n ≤ X` are sums of two primes both
lying in `[n/3, 2n/3]`. -/
theorem central_goldbach_global :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (((Finset.range (X + 1)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 + 2 * Real.sqrt (X : ℝ) := by
  obtain ⟨K, hK, Xd, hD⟩ := central_goldbach_dyadic
  set j₀ := Nat.log 2 Xd + 1
  have hj₀ : Xd < 2 ^ j₀ := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) Xd
    have h2 : (Nat.log 2 Xd).succ = j₀ := rfl
    omega
  refine ⟨2 * K * 3 ^ 21, by positivity, max (max Xd 8) (2 ^ (2 * j₀ + 2)), ?_⟩
  intro X hX
  have hXd : Xd ≤ X := (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans hX)
  have hX8 : 8 ≤ X := (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans hX)
  have hXbig : 2 ^ (2 * j₀ + 2) ≤ X := (Nat.le_max_right _ _).trans hX
  set J := Nat.log 2 X
  set m := (J + 1) / 2
  have h2J : 2 ^ J ≤ X := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hJ2 : X < 2 ^ (J + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) X
    dsimp [J] at h1 ⊢
    simpa [Nat.succ_eq_add_one] using h1
  have hm : j₀ ≤ m := by
    have h1 : 2 ^ (2 * j₀ + 2) < 2 ^ (J + 1) := lt_of_le_of_lt hXbig hJ2
    have h2 : 2 * j₀ + 2 < J + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
    omega
  set B := (Finset.range (X + 1)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)
  have hsub : B ⊆ Finset.range (2 ^ m) ∪ (Finset.Icc m J).biUnion (fun j =>
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnr, heven, hno⟩
    have hnX : n ≤ X := by have := Finset.mem_range.mp hnr; omega
    by_cases hsmall : n < 2 ^ m
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      set j := Nat.log 2 n
      have hjle : j ≤ J := Nat.log_mono_right (b := 2) hnX
      have hm1 : 0 < 2 ^ m := pow_pos (by norm_num) m
      have hlow : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hhigh : n < 2 ^ (j + 1) := by
        have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
        have h2 : (Nat.log 2 n).succ = j + 1 := by rw [Nat.succ_eq_add_one]
        rw [h2] at h1
        exact h1
      have hjm : m ≤ j := by
        by_contra hlt
        have hlt' : j < m := Nat.lt_of_not_ge hlt
        have hle : 2 ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hlt'
        exact hsmall (lt_of_lt_of_le hhigh hle)
      refine ⟨j, Finset.mem_Icc.mpr ⟨hjm, hjle⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Ico.mpr ⟨hlow, hhigh⟩, heven, hno⟩
  have hcard1 : B.card ≤ (2 ^ m : ℕ) + ((Finset.Icc m J).biUnion (fun j =>
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.range (2 ^ m)) ((Finset.Icc m J).biUnion (fun j =>
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)))
    have h3 : (Finset.range (2 ^ m)).card = 2 ^ m := Finset.card_range _
    omega
  have hcard2 : ((Finset.Icc m J).biUnion (fun j =>
      (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card ≤
      ∑ j ∈ Finset.Icc m J, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card :=
    Finset.card_biUnion_le
  have hterm : ∀ j ∈ Finset.Icc m J,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        K * (2 : ℝ) ^ j * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 := by
    intro j hj
    have hjm : m ≤ j := (Finset.mem_Icc.mp hj).1
    have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
    have hXd2 : Xd ≤ 2 ^ j := by
      have : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h1 := hD (2 ^ j) hXd2
    have hlogj : Real.log ((2 : ℝ) ^ j) = (j : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlogX : Real.log (X : ℝ) ≤ ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : Real.log (X : ℝ) < ((J + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h2 : Real.log (X : ℝ) < Real.log ((2 : ℝ) ^ (J + 1)) :=
          Real.log_lt_log (by positivity) (by exact_mod_cast hJ2)
        rw [Real.log_pow] at h2
        exact h2
      exact le_of_lt h1
    have hJlog : (J : ℝ) * Real.log 2 ≥ Real.log (X : ℝ) - Real.log 2 := by
      have hcast : ((J + 1 : ℕ) : ℝ) = (J : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hlogX
      linarith
    have hmJ : m ≥ (J : ℝ) / 2 := by
      have : (m : ℝ) ≥ (J : ℝ) / 2 := by
        have : (J : ℝ) ≤ 2 * (m : ℝ) := by
          have : 2 * m ≥ J := by dsimp [m]; omega
          exact_mod_cast this
        linarith
      linarith
    have hlog2 : Real.log 2 ≤ Real.log (X : ℝ) / 3 := by
      have hX8R : (8 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8
      have : Real.log 8 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) hX8R
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
        rw [this, Real.log_pow]
        push_cast
        ring
      linarith
    have hlogjX : Real.log (X : ℝ) / 3 ≤ Real.log ((2 : ℝ) ^ j) := by
      rw [hlogj]
      have hjR : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjm
      have hmR : (J : ℝ) / 2 ≤ (m : ℝ) := hmJ
      have hlog2n : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hA : (m : ℝ) * Real.log 2 ≤ (j : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hjR hlog2n
      have hB : (J : ℝ) / 2 * Real.log 2 ≤ (m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hmR hlog2n
      have hC : (Real.log (X : ℝ) - Real.log 2) / 2 ≤ (J : ℝ) / 2 * Real.log 2 := by
        linarith [hJlog]
      have hD : Real.log (X : ℝ) / 3 ≤ (Real.log (X : ℝ) - Real.log 2) / 2 := by
        linarith [hlog2]
      linarith
    have hpow : (Real.log (X : ℝ) / 3) ^ 21 ≤ (Real.log ((2 : ℝ) ^ j)) ^ 21 :=
      pow_le_pow_left₀ (by positivity) hlogjX 21
    have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlogjpos : 0 < Real.log ((2 : ℝ) ^ j) := by
      rw [hlogj]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    have h1' : ((((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        K * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 21) := by
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
      simpa [h2] using h1
    have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; ring
    rw [hcast] at h1'
    have hdiv : K * (2 : ℝ) ^ j / (Real.log ((2 : ℝ) ^ j)) ^ 21 ≤
        K * (2 : ℝ) ^ j * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 := by
      rw [div_le_div_iff₀ (pow_pos hlogjpos 21) (pow_pos hlogXpos 21)]
      have h3 : (Real.log (X : ℝ)) ^ 21 ≤ 3 ^ 21 * (Real.log ((2 : ℝ) ^ j)) ^ 21 := by
        have : (Real.log (X : ℝ) / 3) ^ 21 = (Real.log (X : ℝ)) ^ 21 / 3 ^ 21 := by ring
        linarith [hpow, this]
      have hK0 : 0 ≤ K := hK.le
      have h4 : K * (2 : ℝ) ^ j * (Real.log (X : ℝ)) ^ 21 ≤
          K * (2 : ℝ) ^ j * (3 ^ 21 * (Real.log ((2 : ℝ) ^ j)) ^ 21) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    linarith
  have hsum : (∑ j ∈ Finset.Icc m J, (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ)) ≤
      K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * ∑ j ∈ Finset.Icc m J, (2 : ℝ) ^ j := by
    have h1 : (∑ j ∈ Finset.Icc m J, (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ)) ≤
        ∑ j ∈ Finset.Icc m J, K * (2 : ℝ) ^ j * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 :=
      Finset.sum_le_sum hterm
    have h2 : (∑ j ∈ Finset.Icc m J, K * (2 : ℝ) ^ j * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21) =
        K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * ∑ j ∈ Finset.Icc m J, (2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    linarith
  have hgeom : (∑ j ∈ Finset.Icc m J, (2 : ℝ) ^ j) ≤ 2 * (X : ℝ) := by
    have h1 : (∑ j ∈ Finset.Icc m J, (2 : ℝ) ^ j) ≤ ∑ j ∈ Finset.Icc 0 J, (2 : ℝ) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le m))
        (fun _ _ _ => by positivity)
    have h2 : (∑ j ∈ Finset.Icc 0 J, (2 : ℝ) ^ j) = ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext j
      simp [Finset.mem_Icc, Finset.mem_range]
    have h3 : (∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j) = 2 ^ (J + 1) - 1 := by
      induction J with
      | zero => norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have h4 : (2 : ℝ) ^ (J + 1) ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
      have : ((2 ^ J : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2J
      have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
      linarith
    linarith
  have hsqrt : ((2 ^ m : ℕ) : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; ring
    rw [hcast]
    have hm2 : 2 * m ≤ J + 1 := by dsimp [m]; omega
    have h1 : (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (J + 1) :=
      pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hm2)
    have h2 : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3 : (2 : ℝ) ^ (J + 1) ≤ 2 * (X : ℝ) := by
      have : (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J := by ring
      have : ((2 ^ J : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2J
      have hcast2 : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := by push_cast; ring
      linarith
    have h4 : ((2 : ℝ) ^ m) ^ 2 ≤ 2 * (X : ℝ) := by linarith
    have hpos : 0 ≤ (2 : ℝ) ^ m := by positivity
    have h5 : (2 : ℝ) ^ m ≤ Real.sqrt (2 * (X : ℝ)) := by
      have := Real.le_sqrt_of_sq_le h4
      linarith
    have h6 : Real.sqrt (2 * (X : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
    have h7 : Real.sqrt 2 ≤ 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have h8 : Real.sqrt 2 * Real.sqrt (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) :=
      mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg _)
    linarith
  have htotal : (B.card : ℝ) ≤
      2 * K * 3 ^ 21 * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 + 2 * Real.sqrt (X : ℝ) := by
    have h1 : (B.card : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) + (∑ j ∈ Finset.Icc m J,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ)) := by
      have h2 : B.card ≤ (2 ^ m : ℕ) + ((Finset.Icc m J).biUnion (fun j =>
          (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
              n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card := hcard1
      have h3 : ((Finset.Icc m J).biUnion (fun j =>
          (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
              n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n))).card ≤
          ∑ j ∈ Finset.Icc m J, ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
            ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
              n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card := hcard2
      exact_mod_cast (by omega : B.card ≤ (2 ^ m : ℕ) + ∑ j ∈ Finset.Icc m J,
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
          ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
            n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card)
    have h4 : (∑ j ∈ Finset.Icc m J, (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun n => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧
          n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ)) ≤
        K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * (2 * (X : ℝ)) := by
      have hK0 : 0 ≤ K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 := by positivity
      have hmul : K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * (∑ j ∈ Finset.Icc m J, (2 : ℝ) ^ j) ≤
          K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * (2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left hgeom hK0
      linarith [hsum, hmul]
    have h5 : K * 3 ^ 21 / (Real.log (X : ℝ)) ^ 21 * (2 * (X : ℝ)) =
        2 * K * 3 ^ 21 * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by ring
    linarith [hsqrt]
  exact htotal

/-- The same statement with the `√X` term absorbed: there are `C > 0` and `X₁` such that
for every `X ≥ X₁` all but `C X / (log X)^21` even `n ≤ X` are sums of two primes both
lying in `[n/3, 2n/3]`. -/
theorem central_goldbach_global_clean :
    ∃ C : ℝ, 0 < C ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      (((Finset.range (X + 1)).filter (fun n => Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        n ≤ 3 * p ∧ 3 * p ≤ 2 * n ∧ n ≤ 3 * q ∧ 3 * q ≤ 2 * n ∧ p + q = n)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by
  obtain ⟨C₀, hC₀, X₀, hG⟩ := central_goldbach_global
  have ht : Tendsto (fun y : ℝ => (Real.log y) ^ 21 / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 21 one_ne_zero
  have ht' : Tendsto (fun y : ℝ => 2 ^ 22 * (Real.log y) ^ 21 / y) atTop (𝓝 0) := by
    have h1 := ht.const_mul (2 ^ 22 : ℝ)
    simpa only [mul_div_assoc, mul_zero] using h1
  have hev : ∀ᶠ y : ℝ in atTop, 2 ^ 22 * (Real.log y) ^ 21 / y < 1 :=
    ht'.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C₀ + 1, by positivity, max X₀ (⌈max Y 1 ^ 2⌉₊ + 1), ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := (Nat.le_max_left _ _).trans hX
  have hXbig : ⌈max Y 1 ^ 2⌉₊ + 1 ≤ X := (Nat.le_max_right _ _).trans hX
  have hG' := hG X hX0
  have hYpos : 0 < max Y 1 := by positivity
  have hsq : (max Y 1) ^ 2 < (X : ℝ) := by
    have h1 : (⌈max Y 1 ^ 2⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hXbig
    have h2 : (max Y 1) ^ 2 ≤ (⌈max Y 1 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hYlt : max Y 1 < Real.sqrt (X : ℝ) := by
    have h1 : Real.sqrt ((max Y 1) ^ 2) < Real.sqrt (X : ℝ) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq hYpos.le] at h1
  have hY' : 2 ^ 22 * (Real.log (Real.sqrt (X : ℝ))) ^ 21 < Real.sqrt (X : ℝ) := by
    have h1 := hY (Real.sqrt (X : ℝ)) (le_trans (le_max_left Y 1) hYlt.le)
    have hpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < X))
    exact (div_lt_one hpos).mp h1
  have hlogX : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
    have h1 : (X : ℝ) = Real.sqrt (X : ℝ) ^ 2 :=
      (Real.sq_sqrt (Nat.cast_nonneg X)).symm
    rw [h1, Real.log_pow]
    norm_num
  have h21 : (Real.log (X : ℝ)) ^ 21 = 2 ^ 21 * (Real.log (Real.sqrt (X : ℝ))) ^ 21 := by
    rw [hlogX]
    ring
  have hkey : 2 * (Real.log (X : ℝ)) ^ 21 ≤ Real.sqrt (X : ℝ) := by
    rw [h21]
    have h2 : 2 * (2 ^ 21 * (Real.log (Real.sqrt (X : ℝ))) ^ 21) =
        2 ^ 22 * (Real.log (Real.sqrt (X : ℝ))) ^ 21 := by ring
    linarith
  have hlogpos : 0 < (Real.log (X : ℝ)) ^ 21 := by
    have h2X : 2 ≤ X := by
      have h1 : 1 ≤ ⌈max Y 1 ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
      omega
    have : 1 < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact pow_pos (Real.log_pos this) 21
  have hfin : 2 * Real.sqrt (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by
    rw [le_div_iff₀ hlogpos]
    have hXeq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
    have hsqrtpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < X))
    nlinarith
  have hC : C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 + 2 * Real.sqrt (X : ℝ) ≤
      (C₀ + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by
    have : (C₀ + 1) * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 =
        C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ 21 + (X : ℝ) / (Real.log (X : ℝ)) ^ 21 := by ring
    linarith
  linarith

end BulkQuantitative
end Conjectures.Goldbach
