import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

-- L-goldbach-cut-7f84680458909585fc60a706, route farey-inverse-sieve, program correlation.
-- Adapted from the scratch development of worker w169 (attempt 1795944381), which builds the
-- whole argument on the verified module Conjectures.Goldbach.CentralSieveUpper; the
-- interval-versus-residue-class discrepancy step uses
-- OAI.Problem337.zmod_predicate_Ico_discrepancy from that module.
--
-- Method: for p in the counted set, x5 - p = q1 q2 q3 with q1 < q2 at most 2^x3 q1 and
-- x5 < q1^5, x5 < q3^5, so M = q1 q2 lies between x5^(2/5) and x5^(4/5) and q3 lies in a
-- short interval. For each close pair M a Selberg upper-bound sieve of dimension two (both q3
-- and x5 - M q3 sieved by the primorial of y = floor x5^(1/2000)) bounds the number of q3 by
-- 4 V(x5) times the length of that interval over (log (y+1))^2, plus the standard error
-- z^2 (1 + log z)^4 with z = y^8. Summing over close pairs with Chebyshev bounds on dyadic
-- blocks gives card S times (log x5)^2 at most x1 V(x5) x6 for x5 at least x4(x1, x3).

namespace Conjectures.Cuts.Task7f84680458909585fc60a706_aux
noncomputable section
open Finset OAI.Problem337

def chebC : ℝ := Real.log 4 + 1

private lemma chebC_nonneg : 0 ≤ chebC := by
  unfold chebC
  have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  linarith

lemma card_le_primeCounting {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n) : S.card ≤ Nat.primeCounting n := by
  have hsub : S ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    have hp' := hS p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.1⟩
  calc S.card ≤ ((Finset.range (n + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
    _ = Nat.primeCounting n := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma card_le_primeCounting_floor {y : ℝ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p : ℝ) ≤ y) : S.card ≤ Nat.primeCounting ⌊y⌋₊ := by
  apply card_le_primeCounting
  intro p hp
  exact ⟨(hS p hp).1, Nat.le_floor (hS p hp).2⟩

lemma cheb_exists_two :
    ∃ X0 : ℕ, 2 ≤ X0 ∧ ∀ n : ℕ, X0 ≤ n →
      (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ) := by
  have h := Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨max 2 ⌈N⌉₊, le_max_left _ _, fun n hn => ?_⟩
  have hnN : N ≤ (n : ℝ) := le_trans (Nat.le_ceil N) (by exact_mod_cast le_of_max_le_right hn)
  have hx := hN (n : ℝ) hnN
  simpa [chebC, Nat.floor_natCast] using hx

lemma cheb_exists : ∃ X0 : ℕ, ∀ n : ℕ, X0 ≤ n →
    (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨X0, _, hX⟩ := cheb_exists_two
  exact ⟨X0, hX⟩

private lemma exists_block (A : ℝ) :
    ∀ (K : ℕ) (p : ℝ), A < p → p ≤ A * 2 ^ K →
      ∃ k < K, A * 2 ^ k < p ∧ p ≤ A * 2 ^ (k + 1) := by
  intro K
  induction K with
  | zero =>
    intro p hp hpK
    simp at hpK
    linarith
  | succ K ih =>
    intro p hp hpK
    by_cases h : p ≤ A * 2 ^ K
    · obtain ⟨k, hk, h1, h2⟩ := ih p hp h
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨K, Nat.lt_succ_self K, by linarith, hpK⟩

private def blk (A p : ℝ) (k : ℕ) : ℝ :=
  if A * 2 ^ k < p ∧ p ≤ A * 2 ^ (k + 1) then 1 / (A * 2 ^ k * Real.log A) else 0

private lemma block_le {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (S : Finset ℕ) (A : ℝ) (hA : 1 < A) (hAX : (X0 : ℝ) ≤ A) (k : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ A < (p : ℝ)) :
    ∑ p ∈ S, blk A (p : ℝ) k ≤ 2 * chebC / (Real.log A) ^ 2 := by
  have hApos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2k1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2s : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    linarith
  have hy2A : 2 * A ≤ A * 2 ^ (k + 1) := by
    have h1 : (2 : ℝ) * A ≤ 2 ^ (k + 1) * A := mul_le_mul_of_nonneg_right h2s (le_of_lt hApos)
    linarith
  have hyA : A ≤ A * 2 ^ (k + 1) := by linarith
  have hfl_le : ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) ≤ A * 2 ^ (k + 1) := Nat.floor_le (by positivity)
  have hfl_lt : A * 2 ^ (k + 1) < ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hAfloor : A ≤ ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) := by linarith
  have hlogfl : 0 < Real.log ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) := Real.log_pos (by linarith)
  have hlogle : Real.log A ≤ Real.log ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) := Real.log_le_log hApos hAfloor
  let c : ℕ → Prop := fun p => A * 2 ^ k < (p : ℝ) ∧ (p : ℝ) ≤ A * 2 ^ (k + 1)
  have hsum : ∑ p ∈ S, blk A (p : ℝ) k = ((S.filter c).card : ℝ) * (1 / (A * 2 ^ k * Real.log A)) := by
    have h1 : ∑ p ∈ S, blk A (p : ℝ) k =
        ∑ p ∈ S.filter c, (1 / (A * 2 ^ k * Real.log A)) := by
      rw [Finset.sum_filter]
      rfl
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.filter c).card ≤ Nat.primeCounting ⌊A * 2 ^ (k + 1)⌋₊ := by
    apply card_le_primeCounting_floor
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact ⟨(hS p hp'.1).1, hp'.2.2⟩
  have hXy : X0 ≤ ⌊A * 2 ^ (k + 1)⌋₊ := Nat.le_floor (le_trans hAX hyA)
  have hπ := hX ⌊A * 2 ^ (k + 1)⌋₊ hXy
  have hstep1 : chebC * ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) / Real.log ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) ≤
      chebC * (A * 2 ^ (k + 1)) / Real.log ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfl_le chebC_nonneg) (le_of_lt hlogfl)
  have hstep2 : chebC * (A * 2 ^ (k + 1)) / Real.log ((⌊A * 2 ^ (k + 1)⌋₊ : ℕ) : ℝ) ≤
      chebC * (A * 2 ^ (k + 1)) / Real.log A :=
    div_le_div_of_nonneg_left (mul_nonneg chebC_nonneg (by positivity)) hlogA hlogle
  have hcount : ((S.filter c).card : ℝ) ≤ chebC * (A * 2 ^ (k + 1)) / Real.log A :=
    le_trans (by exact_mod_cast hcard) (le_trans hπ (hstep1.trans hstep2))
  have hpos : 0 ≤ (1 : ℝ) / (A * 2 ^ k * Real.log A) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (le_of_lt hApos) (le_of_lt h2k)) (le_of_lt hlogA))
  have hA0 : A ≠ 0 := ne_of_gt hApos
  have h2k0 : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
  have hl0 : Real.log A ≠ 0 := ne_of_gt hlogA
  calc ∑ p ∈ S, blk A (p : ℝ) k
      = ((S.filter c).card : ℝ) * (1 / (A * 2 ^ k * Real.log A)) := hsum
    _ ≤ (chebC * (A * 2 ^ (k + 1)) / Real.log A) * (1 / (A * 2 ^ k * Real.log A)) :=
        mul_le_mul_of_nonneg_right hcount hpos
    _ = 2 * chebC / (Real.log A) ^ 2 := by
        rw [pow_succ]
        field_simp

lemma dyadic_inv {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (S : Finset ℕ) (A : ℝ) (hA : 1 < A) (hAX : (X0 : ℝ) ≤ A) (K : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ A * (2 : ℝ) ^ K) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      (K : ℝ) * 2 * chebC / (Real.log A) ^ 2 := by
  have hApos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hpt : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ k ∈ Finset.range K, blk A (p : ℝ) k := by
    intro p hp
    obtain ⟨_, hAp, hpK⟩ := hS p hp
    obtain ⟨k, hk, h1, h2⟩ := exists_block A K (p : ℝ) hAp hpK
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hppos : 0 < (p : ℝ) := by linarith
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlogle : Real.log A ≤ Real.log (p : ℝ) := Real.log_le_log hApos (le_of_lt hAp)
    have hle : A * 2 ^ k * Real.log A ≤ (p : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul (le_of_lt h1) hlogle (le_of_lt hlogA) (le_of_lt hppos)
    have hnonneg : ∀ j ∈ Finset.range K, 0 ≤ blk A (p : ℝ) j := by
      intro j _
      unfold blk
      split_ifs
      · exact div_nonneg zero_le_one
          (mul_nonneg (mul_nonneg (le_of_lt hApos) (by positivity)) (le_of_lt hlogA))
      · norm_num
    calc (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)) ≤ 1 / (A * 2 ^ k * Real.log A) :=
        one_div_le_one_div_of_le (mul_pos (mul_pos hApos h2k) hlogA) hle
      _ = blk A (p : ℝ) k := by simp [blk, h1, h2]
      _ ≤ ∑ j ∈ Finset.range K, blk A (p : ℝ) j :=
        Finset.single_le_sum hnonneg (Finset.mem_range.mpr hk)
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ))
      ≤ ∑ p ∈ S, ∑ k ∈ Finset.range K, blk A (p : ℝ) k := Finset.sum_le_sum hpt
    _ = ∑ k ∈ Finset.range K, ∑ p ∈ S, blk A (p : ℝ) k := Finset.sum_comm
    _ ≤ ∑ _k ∈ Finset.range K, 2 * chebC / (Real.log A) ^ 2 :=
        Finset.sum_le_sum (fun k _ => block_le hX S A hA hAX k (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩))
    _ = (K : ℝ) * 2 * chebC / (Real.log A) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

lemma inner_recip {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (q k : ℕ) (hqX : X0 ≤ q) (hq : 1 < q) :
    ∑ q2 ∈ (Finset.Ioc q (2 ^ k * q)).filter Nat.Prime, (1 : ℝ) / (q2 : ℝ) ≤
      chebC * (2 : ℝ) ^ k / Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hm : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
  have hXm := hX (2 ^ k * q) (le_trans hqX hm)
  have hlogm : Real.log (q : ℝ) ≤ Real.log ((2 ^ k * q : ℕ) : ℝ) :=
    Real.log_le_log hqpos (by exact_mod_cast hm)
  have hcard : (((Finset.Ioc q (2 ^ k * q)).filter Nat.Prime).card : ℝ) ≤
      (Nat.primeCounting (2 ^ k * q) : ℝ) := by
    exact_mod_cast card_le_primeCounting (fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hinvq : 0 ≤ (1 : ℝ) / (q : ℝ) := div_nonneg zero_le_one (le_of_lt hqpos)
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hlq0 : Real.log (q : ℝ) ≠ 0 := ne_of_gt hlogq
  calc ∑ q2 ∈ (Finset.Ioc q (2 ^ k * q)).filter Nat.Prime, (1 : ℝ) / (q2 : ℝ)
      ≤ ∑ _q2 ∈ (Finset.Ioc q (2 ^ k * q)).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
        apply Finset.sum_le_sum
        intro q2 hq2
        have hq2' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1
        exact one_div_le_one_div_of_le hqpos (by exact_mod_cast le_of_lt hq2'.1)
    _ = (((Finset.Ioc q (2 ^ k * q)).filter Nat.Prime).card : ℝ) * (1 / (q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.primeCounting (2 ^ k * q) : ℝ) * (1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard hinvq
    _ ≤ (chebC * ((2 ^ k * q : ℕ) : ℝ) / Real.log ((2 ^ k * q : ℕ) : ℝ)) * (1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hXm hinvq
    _ ≤ (chebC * ((2 ^ k * q : ℕ) : ℝ) / Real.log (q : ℝ)) * (1 / (q : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (mul_nonneg chebC_nonneg (by positivity)) hlogq hlogm) hinvq
    _ = chebC * (2 : ℝ) ^ k / Real.log (q : ℝ) := by
        push_cast
        field_simp

lemma sum_primes_le {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (B : ℕ) (hB : X0 ≤ B) :
    ∑ q ∈ (Finset.Icc 1 B).filter Nat.Prime, (q : ℝ) ≤ chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ) := by
  by_cases hB1 : 1 < B
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hcard : (((Finset.Icc 1 B).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting B : ℝ) := by
      exact_mod_cast card_le_primeCounting (fun p hp =>
        ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
    calc ∑ q ∈ (Finset.Icc 1 B).filter Nat.Prime, (q : ℝ)
        ≤ ∑ _q ∈ (Finset.Icc 1 B).filter Nat.Prime, (B : ℝ) := by
          apply Finset.sum_le_sum
          intro q hq
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      _ = (((Finset.Icc 1 B).filter Nat.Prime).card : ℝ) * (B : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting B : ℝ) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt hBpos)
      _ ≤ (chebC * (B : ℝ) / Real.log (B : ℝ)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right (hX B hB) (le_of_lt hBpos)
      _ = chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ) := by ring
  · have hempty : (Finset.Icc 1 B).filter Nat.Prime = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp1 : p = 1 := by
        have := Finset.mem_Icc.mp hp'.1
        omega
      subst hp1
      exact Nat.not_prime_one hp'.2
    rw [hempty, Finset.sum_empty]
    have hB0 : B = 0 ∨ B = 1 := by omega
    rcases hB0 with rfl | rfl
    · simp
    · simp

lemma card_primes_Ioc {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (q k : ℕ) (hqX : X0 ≤ q) (hq : 1 < q) :
    (((Finset.Ioc q (2 ^ k * q)).filter Nat.Prime).card : ℝ) ≤
      chebC * (2 : ℝ) ^ k * (q : ℝ) / Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  have hm : q ≤ 2 ^ k * q := Nat.le_mul_of_pos_left q (by positivity)
  have hXm := hX (2 ^ k * q) (le_trans hqX hm)
  have hlogm : Real.log (q : ℝ) ≤ Real.log ((2 ^ k * q : ℕ) : ℝ) :=
    Real.log_le_log hqpos (by exact_mod_cast hm)
  have hcard : (((Finset.Ioc q (2 ^ k * q)).filter Nat.Prime).card : ℝ) ≤
      (Nat.primeCounting (2 ^ k * q) : ℝ) := by
    exact_mod_cast card_le_primeCounting (fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2⟩)
  calc (((Finset.Ioc q (2 ^ k * q)).filter Nat.Prime).card : ℝ)
      ≤ (Nat.primeCounting (2 ^ k * q) : ℝ) := hcard
    _ ≤ chebC * ((2 ^ k * q : ℕ) : ℝ) / Real.log ((2 ^ k * q : ℕ) : ℝ) := hXm
    _ ≤ chebC * ((2 ^ k * q : ℕ) : ℝ) / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg chebC_nonneg (by positivity)) hlogq hlogm
    _ = chebC * (2 : ℝ) ^ k * (q : ℝ) / Real.log (q : ℝ) := by push_cast; ring



def pairSieve (x5 M lo hi P : ℕ) (hP : Squarefree P) (heven : 2 ∣ x5) : BoundingSieve :=
  PrimePairSieve.imageSieve (Icc lo hi) (fun t => t * (x5 - M * t)) P hP
    (goldbachSieveDensity x5) (goldbachSieveDensity_isMultiplicative x5)
    (fun p hp _ => goldbachSieveDensity_prime_pos x5 p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one x5 p hp (fun _ => heven))

lemma pairSieve_rem_bound (x5 M lo hi P d : ℕ) (hP : Squarefree P) (heven : 2 ∣ x5)
    (hcop : M.Coprime d) (hdP : d ∣ P) (hlo : lo ≤ hi + 1) (hMhi : M * hi ≤ x5) :
    |(pairSieve x5 M lo hi P hP heven).rem d| ≤ goldbachSieveRootCount x5 d := by
  classical
  have hd0 : d ≠ 0 := by
    intro h
    subst h
    have := zero_dvd_iff.mp hdP
    exact hP.ne_zero this
  letI : NeZero d := ⟨hd0⟩
  unfold pairSieve
  rw [PrimePairSieve.imageSieve_rem]
  have hMt : ∀ t, lo ≤ t → t ≤ hi → M * t ≤ x5 := by
    intro t _ hthi
    exact (Nat.mul_le_mul_left M hthi).trans hMhi
  have hset : (Icc lo hi).filter (fun x => d ∣ x * (x5 - M * x)) =
      (Icc lo hi).filter
        (fun t : ℕ => (t : ZMod d) * ((x5 : ZMod d) - (M : ZMod d) * (t : ZMod d)) = 0) := by
    ext t
    simp only [mem_filter, mem_Icc, mem_Ico]
    refine and_congr_right (fun ht => ?_)
    have hcast : ((t * (x5 - M * t) : ℕ) : ZMod d) =
        (t : ZMod d) * ((x5 : ZMod d) - (M : ZMod d) * (t : ZMod d)) := by
      rw [Nat.cast_mul, Nat.cast_sub (hMt t ht.1 ht.2)]
      push_cast
      ring
    rw [← ZMod.natCast_eq_zero_iff, hcast]
  have hIco : Ico lo (hi + 1) = Icc lo hi := by
    ext t
    simp only [mem_Ico, mem_Icc]
    omega
  have hunit : IsUnit (M : ZMod d) := (ZMod.isUnit_iff_coprime M d).mpr hcop
  have hinj : Function.Injective (fun x : ZMod d => (M : ZMod d) * x) := by
    intro a b hab
    exact hunit.mul_left_injective (by linear_combination hab)
  have himg : ((univ : Finset (ZMod d)).filter
        (fun x => x * ((x5 : ZMod d) - (M : ZMod d) * x) = 0)).image
      (fun x : ZMod d => (M : ZMod d) * x) =
      (univ : Finset (ZMod d)).filter (fun x => x * ((x5 : ZMod d) - x) = 0) := by
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h4 : (M : ZMod d) * (x * ((x5 : ZMod d) - (M : ZMod d) * x)) = 0 := by
        rw [hx, mul_zero]
      linear_combination h4
    · intro hy
      have hsurj : Function.Surjective (fun x : ZMod d => (M : ZMod d) * x) :=
        (Finite.injective_iff_surjective).mp hinj
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, ?_, rfl⟩
      exact hunit.mul_left_injective (by linear_combination hy)
  have hcard : ((univ : Finset (ZMod d)).filter
        (fun x => x * ((x5 : ZMod d) - (M : ZMod d) * x) = 0)).card =
      goldbachSieveRootCount x5 d := by
    rw [← Finset.card_image_of_injective _ hinj, himg,
      goldbachSieveRootCount_eq_filter_card x5 d]
  have hdisc := zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((x5 : ZMod d) - (M : ZMod d) * x) = 0) lo (hi + 1 - lo)
  have hN : lo + (hi + 1 - lo) = hi + 1 := by omega
  rw [hN] at hdisc
  rw [hIco] at hdisc
  rw [← hset, hcard] at hdisc
  have hcardIcc : ((Icc lo hi).card : ℝ) = ((hi + 1 - lo : ℕ) : ℝ) := by
    rw [Nat.card_Icc]
  have hν : goldbachSieveDensity x5 d * ((Icc lo hi).card : ℝ) =
      ((hi + 1 - lo : ℕ) : ℝ) * goldbachSieveRootCount x5 d / d := by
    rw [goldbachSieveDensity_apply, hcardIcc, mul_div_assoc, mul_comm]
  rw [hν]
  exact hdisc

lemma pairSieve_rem_lcm_bound (x5 M lo hi P : ℕ) (hP : Squarefree P) (heven : 2 ∣ x5)
    (hMP : M.Coprime P) (hlo : lo ≤ hi + 1) (hMhi : M * hi ≤ x5)
    (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
    |(pairSieve x5 M lo hi P hP heven).rem (Nat.lcm a b)| ≤
      (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
  let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
  let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
  let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  have hlcm : Nat.lcm a b ∣ P :=
    Nat.lcm_dvd (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb)
  have ha2 := goldbachSieveRootCount_le_two_pow x5 a
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
  have hb2 := goldbachSieveRootCount_le_two_pow x5 b
    (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
  calc
    _ ≤ (goldbachSieveRootCount x5 (Nat.lcm a b) : ℝ) :=
      pairSieve_rem_bound x5 M lo hi P _ hP heven (hMP.of_dvd_right hlcm) hlcm hlo hMhi
    _ ≤ (goldbachSieveRootCount x5 a : ℝ) * goldbachSieveRootCount x5 b := by
      exact_mod_cast goldbachSieveRootCount_lcm_le x5 a b
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2

lemma sifted_le (x5 M lo hi P : ℕ) (hP : Squarefree P) (heven : 2 ∣ x5)
    (hMP : M.Coprime P) (hlo : lo ≤ hi + 1) (hMhi : M * hi ≤ x5)
    {z : ℕ} (hz : 1 ≤ z) :
    (((Icc lo hi).filter (fun t => P.Coprime (t * (x5 - M * t)))).card : ℝ) ≤
      ((Icc lo hi).card : ℝ) / GoldbachSelberg.denominator x5 P z +
        (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  let s := pairSieve x5 M lo hi P hP heven
  have he := SelbergOptimal.siftedSum_le_log_error s hz
    (fun a ha b hb => pairSieve_rem_lcm_bound x5 M lo hi P hP heven hMP hlo hMhi a ha b hb)
  have hsum : s.siftedSum = (((Icc lo hi).filter
      (fun t => P.Coprime (t * (x5 - M * t)))).card : ℝ) :=
    PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  have hmass : s.totalMass = ((Icc lo hi).card : ℝ) := by
    simp [s, pairSieve, PrimePairSieve.imageSieve]
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator x5 P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro d hd
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  rw [hsum, hmass, hnorm] at he
  exact he

lemma denom_lower (x5 y : ℕ) (heven : 2 ∣ x5) (hpos : 0 < x5) (hy : 2 ≤ y) :
    (Real.log ((y : ℝ) + 1)) ^ 2 ≤
      4 * CentralSelberg.singular x5 * GoldbachSelberg.denominator x5 (primorial y) (y ^ 8) := by
  have h1 := CentralSelberg.euler_mass x5 y heven hpos
  have h2 := CentralSelberg.retained x5 y heven hy
  calc
    (Real.log ((y : ℝ) + 1)) ^ 2 ≤
        2 * CentralSelberg.singular x5 * (∏ p ∈ y.primesLE, (1 + CentralSelberg.wgt x5 p)) := h1
    _ ≤ 2 * CentralSelberg.singular x5 *
          (2 * GoldbachSelberg.denominator x5 (primorial y) (y ^ 8)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [CentralSelberg.singular_one_le x5])
    _ = _ := by ring

lemma sifted_le' (x5 M lo hi y : ℕ) (heven : 2 ∣ x5) (hpos : 0 < x5) (hy : 2 ≤ y)
    (hMP : M.Coprime (primorial y)) (hlo : lo ≤ hi + 1) (hMhi : M * hi ≤ x5) :
    (((Icc lo hi).filter
        (fun t => (primorial y).Coprime (t * (x5 - M * t)))).card : ℝ) ≤
      4 * CentralSelberg.singular x5 * ((Icc lo hi).card : ℝ) /
          (Real.log ((y : ℝ) + 1)) ^ 2 +
        ((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4 := by
  have hz : 1 ≤ y ^ 8 := by
    have : 2 ^ 8 ≤ y ^ 8 := Nat.pow_le_pow_left hy 8
    omega
  have hmain := sifted_le x5 M lo hi (primorial y) (squarefree_primorial y) heven hMP hlo hMhi hz
  have hd := denom_lower x5 y heven hpos hy
  have hdpos : 0 < GoldbachSelberg.denominator x5 (primorial y) (y ^ 8) :=
    GoldbachSelberg.denominator_pos x5 (primorial y) heven (squarefree_primorial y) hz
  have hlog : (0 : ℝ) < (Real.log ((y : ℝ) + 1)) ^ 2 :=
    pow_pos (Real.log_pos (by exact_mod_cast (show (1 : ℕ) < y + 1 by omega))) 2
  have hS : (0 : ℝ) ≤ CentralSelberg.singular x5 := by
    linarith [CentralSelberg.singular_one_le x5]
  have hdiv : ((Icc lo hi).card : ℝ) / GoldbachSelberg.denominator x5 (primorial y) (y ^ 8) ≤
      4 * CentralSelberg.singular x5 * ((Icc lo hi).card : ℝ) /
        (Real.log ((y : ℝ) + 1)) ^ 2 := by
    rw [div_le_div_iff₀ hdpos hlog]
    calc
      ((Icc lo hi).card : ℝ) * (Real.log ((y : ℝ) + 1)) ^ 2
          ≤ ((Icc lo hi).card : ℝ) *
              (4 * CentralSelberg.singular x5 *
                GoldbachSelberg.denominator x5 (primorial y) (y ^ 8)) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = 4 * CentralSelberg.singular x5 * ((Icc lo hi).card : ℝ) *
            GoldbachSelberg.denominator x5 (primorial y) (y ^ 8) := by ring
  have h8 : ((y ^ 8 : ℕ) : ℝ) = (y : ℝ) ^ 8 := by push_cast; rfl
  rw [h8] at hmain
  linarith


def PairSet (x5 x3 : ℕ) : Finset (ℕ × ℕ) :=
  ((range (x5 + 1)) ×ˢ (range (x5 + 1))).filter
    (fun q => q.1.Prime ∧ q.2.Prime ∧ q.1 < q.2 ∧ q.2 ≤ 2 ^ x3 * q.1 ∧ x5 < q.1 ^ 5 ∧
      q.1 ^ 10 ≤ x5 ^ 4)

def Sset (x5 x6 x3 : ℕ) : Finset ℕ :=
  (Icc 0 (0 + x6)).filter
    (fun p => p.Prime ∧ ∃ q1 ∈ range (x5 + 1), ∃ q2 ∈ range (x5 + 1), ∃ q3 ∈ range (x5 + 1),
      q1.Prime ∧ q2.Prime ∧ q3.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1 ∧ x5 - p = q1 * q2 * q3 ∧
        x5 < q1 ^ 5 ∧ x5 < q3 ^ 5)

def Tset (x5 x6 y M : ℕ) : Finset ℕ :=
  (Icc ((x5 - x6) / M) (x5 / M)).filter
    (fun t => (primorial y).Coprime (t * (x5 - M * t)))

lemma coprime_primorial_of_prime_gt {y p : ℕ} (hp : p.Prime) (hpy : y < p) :
    (primorial y).Coprime p := by
  by_contra h
  obtain ⟨q, hq, hqa, hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle : q ≤ y := hq.dvd_primorial_iff.mp hqa
  have hqp : q = p := by
    rcases Nat.dvd_prime hp |>.mp hqb with h | h
    · exact absurd h hq.ne_one
    · exact h
  omega

lemma coprime_primorial_mul {y a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hya : y < a) (hyb : y < b) :
    (primorial y).Coprime (a * b) := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle : p ≤ y := hp.dvd_primorial_iff.mp hpa
  rcases hp.dvd_mul.mp hpb with h1 | h2
  · have : p = a := by
      rcases Nat.dvd_prime ha |>.mp h1 with h | h
      · exact absurd h hp.ne_one
      · exact h
    omega
  · have : p = b := by
      rcases Nat.dvd_prime hb |>.mp h2 with h | h
      · exact absurd h hp.ne_one
      · exact h
    omega

lemma card_Sset_le (x5 x6 x3 y : ℕ) (hpos : 0 < x5) (hx6 : x6 ≤ x5) (hy5 : y ^ 5 ≤ x5)
    (hyq : ∀ q ∈ PairSet x5 x3, y < q.1) :
    ((Sset x5 x6 x3).card : ℝ) ≤ (y : ℝ) + 1 +
      ∑ q ∈ PairSet x5 x3, ((Tset x5 x6 y (q.1 * q.2)).card : ℝ) := by
  classical
  let Ssmall := (Sset x5 x6 x3).filter (fun p => p ≤ y)
  let Sbig := (Sset x5 x6 x3).filter (fun p => y < p)
  have hsplit : Sset x5 x6 x3 = Ssmall ∪ Sbig := by
    ext p
    simp only [Ssmall, Sbig, mem_filter, mem_union]
    by_cases h : p ≤ y
    · simp [h]
    · have h' : y < p := by omega
      simp [h, h']
  have hdisj : Disjoint Ssmall Sbig := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Ssmall, Sbig, mem_filter] at hp1 hp2
    omega
  have hsmall : Ssmall ⊆ Icc 0 y := by
    intro p hp
    simp only [Ssmall, mem_filter] at hp
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp.2⟩
  have hsmallcard : (Ssmall.card : ℝ) ≤ (y : ℝ) + 1 := by
    have h1 : Ssmall.card ≤ (Icc 0 y).card := Finset.card_le_card hsmall
    rw [Nat.card_Icc] at h1
    have h2 : (0 : ℕ) ≤ y + 1 := by omega
    have h3 : ((Ssmall.card : ℕ) : ℝ) ≤ ((y + 1 - 0 : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.sub_zero] at h3
    push_cast at h3
    linarith
  have hsub : Sbig ⊆ ((PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2))).image
      (fun qt => x5 - (qt.1.1 * qt.1.2) * qt.2) := by
    intro p hp
    simp only [Sbig, mem_filter] at hp
    obtain ⟨hpS, hpy⟩ := hp
    simp only [Sset, mem_filter, mem_Icc] at hpS
    obtain ⟨hpI, hpP, q1, hq1, q2, hq2, q3, hq3, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpS
    have hq3pos : 0 < q3 := h3.pos
    have hM : x5 - (q1 * q2) * q3 = p := by omega
    have h10 : q1 ^ 10 ≤ x5 ^ 4 := by
      have ha : q1 ^ 2 ≤ q1 * q2 := by
        have : q1 ≤ q2 := by omega
        calc q1 ^ 2 = q1 * q1 := by ring
          _ ≤ q1 * q2 := Nat.mul_le_mul_left q1 this
      have hb : q1 ^ 10 * q3 ^ 5 ≤ ((q1 * q2) * q3) ^ 5 := by
        have hq10 : q1 ^ 10 = (q1 ^ 2) ^ 5 := by ring
        calc q1 ^ 10 * q3 ^ 5 = (q1 ^ 2) ^ 5 * q3 ^ 5 := by rw [hq10]
          _ ≤ (q1 * q2) ^ 5 * q3 ^ 5 :=
            Nat.mul_le_mul_right (q3 ^ 5) (Nat.pow_le_pow_left ha 5)
          _ = ((q1 * q2) * q3) ^ 5 := by ring
      have hc : ((q1 * q2) * q3) ^ 5 ≤ x5 ^ 5 :=
        Nat.pow_le_pow_left (by omega : q1 * q2 * q3 ≤ x5) 5
      have hd : q1 ^ 10 * q3 ^ 5 ≤ x5 ^ 5 := hb.trans hc
      have he : q1 ^ 10 * x5 < x5 ^ 5 := by
        calc q1 ^ 10 * x5 < q1 ^ 10 * q3 ^ 5 :=
              Nat.mul_lt_mul_of_pos_left h8 (Nat.pow_pos h1.pos)
          _ ≤ x5 ^ 5 := hd
      have hf : x5 ^ 5 = x5 ^ 4 * x5 := by ring
      rw [hf] at he
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right he)
    have hqmem : (q1, q2) ∈ PairSet x5 x3 := by
      simp only [PairSet, mem_filter, mem_product, mem_range]
      exact ⟨⟨Finset.mem_range.mp hq1, Finset.mem_range.mp hq2⟩, h1, h2, h4, h5, h7, h10⟩
    have hq3y : y < q3 := by
      by_contra hlt
      have : q3 ^ 5 ≤ y ^ 5 := Nat.pow_le_pow_left (by omega) 5
      omega
    have htmem : q3 ∈ Tset x5 x6 y (q1 * q2) := by
      have hq3M : (q1 * q2) * q3 = x5 - p := by omega
      have hq3M' : q3 * (q1 * q2) = x5 - p := by rw [mul_comm q3 (q1 * q2)]; exact hq3M
      have hM1 : 1 ≤ q1 * q2 := by have := Nat.mul_pos h1.pos h2.pos; omega
      simp only [Tset, mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Nat.div_le_iff_le_mul (Nat.mul_pos h1.pos h2.pos)]
        omega
      · rw [Nat.le_div_iff_mul_le (Nat.mul_pos h1.pos h2.pos)]
        omega
      · rw [hM]
        exact coprime_primorial_mul h3 hpP hq3y hpy
    exact Finset.mem_image.mpr ⟨⟨(q1, q2), q3⟩, Finset.mem_sigma.mpr ⟨hqmem, htmem⟩, hM⟩
  have hbigcard : (Sbig.card : ℝ) ≤ ∑ q ∈ PairSet x5 x3, ((Tset x5 x6 y (q.1 * q.2)).card : ℝ) := by
    have h1 : Sbig.card ≤ (((PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2))).image
        (fun qt => x5 - (qt.1.1 * qt.1.2) * qt.2)).card := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2)))
      (f := fun qt => x5 - (qt.1.1 * qt.1.2) * qt.2)
    have h3 : ((PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2))).card =
        ∑ q ∈ PairSet x5 x3, (Tset x5 x6 y (q.1 * q.2)).card := Finset.card_sigma _ _
    have h4 : (Sbig.card : ℝ) ≤ ((((PairSet x5 x3).sigma
        (fun q => Tset x5 x6 y (q.1 * q.2))).image
        (fun qt => x5 - (qt.1.1 * qt.1.2) * qt.2)).card : ℝ) := by exact_mod_cast h1
    have h5 : ((((PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2))).image
        (fun qt => x5 - (qt.1.1 * qt.1.2) * qt.2)).card : ℝ) ≤
        (((PairSet x5 x3).sigma (fun q => Tset x5 x6 y (q.1 * q.2))).card : ℝ) := by
      exact_mod_cast h2
    rw [h3] at h5
    push_cast at h5
    linarith
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  linarith

def T1set (x5 K : ℕ) : Finset ℕ :=
  (range (x5 + 1)).filter (fun q1 => q1.Prime ∧ (x5 : ℝ) ^ (1 / 5 : ℝ) < (q1 : ℝ) ∧
    (q1 : ℝ) ≤ (x5 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ K ∧ (q1 : ℝ) ≤ (x5 : ℝ) ^ (2 / 5 : ℝ))

lemma rpow_pow_cancel (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : 0 < n) :
    (a ^ n) ^ ((1 : ℝ) / (n : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha, mul_one_div_cancel (by exact_mod_cast hn.ne'),
    Real.rpow_one]

lemma rpow_pow_cancel_five (a : ℝ) (ha : 0 ≤ a) : (a ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = a :=
  rpow_pow_cancel a ha 5 (by norm_num)

lemma rpow_pow_cancel_ten (a : ℝ) (ha : 0 ≤ a) : (a ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = a :=
  rpow_pow_cancel a ha 10 (by norm_num)

lemma fifth_root_lt {a b : ℝ} (hb : 0 < b) (h : b < a ^ (5 : ℕ)) : b ^ (1 / 5 : ℝ) < a := by
  have ha : 0 ≤ a := by
    by_contra hlt
    have h2 : a < 0 := lt_of_not_ge hlt
    have h5 : a ^ (5 : ℕ) = a * ((a * a) * (a * a)) := by ring
    have h6 : 0 ≤ (a * a) * (a * a) := mul_self_nonneg _
    have h7 : a * ((a * a) * (a * a)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2.le h6
    linarith
  have h1 := Real.rpow_lt_rpow hb.le h (by norm_num : (0 : ℝ) < 1 / 5)
  rwa [rpow_pow_cancel_five a ha] at h1

lemma ten_pow_le_two_fifth {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ (10 : ℕ) ≤ b ^ (4 : ℕ)) :
    a ≤ b ^ (2 / 5 : ℝ) := by
  have h1 := Real.rpow_le_rpow (pow_nonneg ha 10) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rw [rpow_pow_cancel_ten a ha] at h1
  have h2 : (b ^ (4 : ℕ)) ^ ((1 : ℝ) / 10) = b ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
    congr 1
    norm_num
  rwa [h2] at h1

lemma pair_mem_T1 {x5 x3 K : ℕ} (hx5 : 0 < x5)
    (hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K)
    {q : ℕ × ℕ} (hq : q ∈ PairSet x5 x3) : q.1 ∈ T1set x5 K := by
  obtain ⟨hmem, h1, h2, h4, h5, h7, h10⟩ := Finset.mem_filter.mp hq
  obtain ⟨hm1, _⟩ := Finset.mem_product.mp hmem
  refine Finset.mem_filter.mpr ⟨hm1, h1, ?_, ?_, ?_⟩
  · exact fifth_root_lt (by exact_mod_cast hx5) (by exact_mod_cast h7)
  · have hq1 : (q.1 : ℝ) ≤ (x5 : ℝ) ^ (2 / 5 : ℝ) :=
      ten_pow_le_two_fifth (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast h10)
    have hA : (x5 : ℝ) ^ (2 / 5 : ℝ) =
        (x5 : ℝ) ^ (1 / 5 : ℝ) * (x5 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1 <;> norm_num
    have hApos : 0 < (x5 : ℝ) ^ (1 / 5 : ℝ) :=
      Real.rpow_pos_of_pos (by exact_mod_cast hx5) _
    calc (q.1 : ℝ) ≤ (x5 : ℝ) ^ (2 / 5 : ℝ) := hq1
      _ = (x5 : ℝ) ^ (1 / 5 : ℝ) * (x5 : ℝ) ^ (1 / 5 : ℝ) := hA
      _ ≤ (x5 : ℝ) ^ (1 / 5 : ℝ) * (2 : ℝ) ^ K :=
        mul_le_mul_of_nonneg_left hK hApos.le
  · exact ten_pow_le_two_fifth (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast h10)

def P2set (x5 x3 K : ℕ) : Finset (ℕ × ℕ) :=
  ((T1set x5 K) ×ˢ (range (x5 + 1))).filter
    (fun q => q.2.Prime ∧ q.1 < q.2 ∧ q.2 ≤ 2 ^ x3 * q.1)

lemma pair_mem_P2 {x5 x3 K : ℕ} (hx5 : 0 < x5)
    (hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K) {q : ℕ × ℕ} (hq : q ∈ PairSet x5 x3) :
    q ∈ P2set x5 x3 K := by
  obtain ⟨hmem, h1, h2, h4, h5, _, _⟩ := Finset.mem_filter.mp hq
  obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨pair_mem_T1 hx5 hK hq, hm2⟩, h2, h4, h5⟩

lemma pair_recip_le {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (x5 x3 K : ℕ) (hx5 : 0 < x5) (hA : 1 < (x5 : ℝ) ^ (1 / 5 : ℝ))
    (hAX : (X0 : ℝ) ≤ (x5 : ℝ) ^ (1 / 5 : ℝ))
    (hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K) :
    ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
      chebC * (2 : ℝ) ^ x3 * ((K : ℝ) * 2 * chebC / (Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ))) ^ 2) := by
  classical
  have h1 : ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
      ∑ q ∈ P2set x5 x3 K, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => pair_mem_P2 hx5 hK hq)
      (fun _ _ _ => by positivity)
  rw [P2set, Finset.sum_filter, Finset.sum_product] at h1
  have h2 : ∀ q1 ∈ T1set x5 K,
      (∑ q2 ∈ range (x5 + 1),
        if q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1 then (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) else 0) ≤
        (1 / (q1 : ℝ)) * (chebC * (2 : ℝ) ^ x3 / Real.log (q1 : ℝ)) := by
    intro q1 hq1
    obtain ⟨_, hpr, hlt, _, _⟩ := Finset.mem_filter.mp hq1
    have hq1X : X0 ≤ q1 := by
      have : (X0 : ℝ) < (q1 : ℝ) := lt_of_le_of_lt hAX hlt
      exact_mod_cast this.le
    have hq1one : 1 < q1 := by exact_mod_cast (lt_trans hA hlt)
    have hsub2 : (range (x5 + 1)).filter (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1) ⊆
        (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime := by
      intro q2 hq2
      obtain ⟨_, h2a, h2b, h2c⟩ := Finset.mem_filter.mp hq2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2b, h2c⟩, h2a⟩
    have hsum : (∑ q2 ∈ (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime,
        (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ))) =
        (1 / (q1 : ℝ)) * ∑ q2 ∈ (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime, (1 : ℝ) / (q2 : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q2 _
      rw [one_div_mul_one_div]
    calc (∑ q2 ∈ range (x5 + 1),
          if q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1 then (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) else 0)
        = ∑ q2 ∈ (range (x5 + 1)).filter (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1),
            (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ q2 ∈ (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime,
            (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      _ = (1 / (q1 : ℝ)) * ∑ q2 ∈ (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime,
            (1 : ℝ) / (q2 : ℝ) := hsum
      _ ≤ (1 / (q1 : ℝ)) * (chebC * (2 : ℝ) ^ x3 / Real.log (q1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (inner_recip hX q1 x3 hq1X hq1one) (by positivity)
  have h3 : ∑ q1 ∈ T1set x5 K, (1 / (q1 : ℝ)) * (chebC * (2 : ℝ) ^ x3 / Real.log (q1 : ℝ)) =
      chebC * (2 : ℝ) ^ x3 * ∑ q1 ∈ T1set x5 K, (1 : ℝ) / ((q1 : ℝ) * Real.log (q1 : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q1 hq1
    obtain ⟨_, hpr, hlt, _, _⟩ := Finset.mem_filter.mp hq1
    have hq1ne : (q1 : ℝ) ≠ 0 := by exact_mod_cast hpr.pos.ne'
    have hlogne : Real.log (q1 : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (lt_trans hA hlt)))
    field_simp
  have h4 := dyadic_inv hX (T1set x5 K) ((x5 : ℝ) ^ (1 / 5 : ℝ)) hA hAX K
    (fun p hp => by
      obtain ⟨_, hpr, hlt, hle, _⟩ := Finset.mem_filter.mp hp
      exact ⟨hpr, hlt, hle⟩)
  calc ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))
      ≤ ∑ q1 ∈ T1set x5 K, ∑ q2 ∈ range (x5 + 1),
          if q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1 then (1 : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) else 0 := h1
    _ ≤ ∑ q1 ∈ T1set x5 K, (1 / (q1 : ℝ)) * (chebC * (2 : ℝ) ^ x3 / Real.log (q1 : ℝ)) :=
      Finset.sum_le_sum h2
    _ = chebC * (2 : ℝ) ^ x3 * ∑ q1 ∈ T1set x5 K, (1 : ℝ) / ((q1 : ℝ) * Real.log (q1 : ℝ)) := h3
    _ ≤ chebC * (2 : ℝ) ^ x3 * ((K : ℝ) * 2 * chebC /
          (Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ))) ^ 2) :=
      mul_le_mul_of_nonneg_left h4 (by have := chebC_nonneg; positivity)

lemma pair_card_le {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (x5 x3 K B : ℕ) (hx5 : 0 < x5) (hA : 1 < (x5 : ℝ) ^ (1 / 5 : ℝ))
    (hAX : (X0 : ℝ) ≤ (x5 : ℝ) ^ (1 / 5 : ℝ))
    (hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K)
    (hB : ∀ q1 ∈ T1set x5 K, q1 ≤ B) (hBX : X0 ≤ B) :
    ((PairSet x5 x3).card : ℝ) ≤
      chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) *
        (chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ)) := by
  classical
  have h1 : (PairSet x5 x3).card ≤ (P2set x5 x3 K).card :=
    Finset.card_le_card (fun q hq => pair_mem_P2 hx5 hK hq)
  have h1c : (P2set x5 x3 K).card =
      ∑ q1 ∈ T1set x5 K, ((range (x5 + 1)).filter
        (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1)).card := by
    rw [P2set, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro q1 _
    exact (Finset.card_filter _ _).symm
  rw [h1c] at h1
  have h2 : ∀ q1 ∈ T1set x5 K,
      ((((range (x5 + 1)).filter
        (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1)).card : ℝ)) ≤
        chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) / Real.log (q1 : ℝ) := by
    intro q1 hq1
    obtain ⟨_, hpr, hlt, _, _⟩ := Finset.mem_filter.mp hq1
    have hq1X : X0 ≤ q1 := by
      have : (X0 : ℝ) < (q1 : ℝ) := lt_of_le_of_lt hAX hlt
      exact_mod_cast this.le
    have hq1one : 1 < q1 := by exact_mod_cast (lt_trans hA hlt)
    have hsub2 : (range (x5 + 1)).filter (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1) ⊆
        (Ioc q1 (2 ^ x3 * q1)).filter Nat.Prime := by
      intro q2 hq2
      obtain ⟨_, h2a, h2b, h2c⟩ := Finset.mem_filter.mp hq2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2b, h2c⟩, h2a⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub2) (card_primes_Ioc hX q1 x3 hq1X hq1one)
  have h3 : (∑ q1 ∈ T1set x5 K, ((((range (x5 + 1)).filter
        (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1)).card : ℝ))) ≤
      ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) / Real.log (q1 : ℝ) :=
    Finset.sum_le_sum h2
  have h4 : ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) / Real.log (q1 : ℝ) ≤
      ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) /
        Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) := by
    apply Finset.sum_le_sum
    intro q1 hq1
    obtain ⟨_, hpr, hlt, _, _⟩ := Finset.mem_filter.mp hq1
    have hlogpos : 0 < Real.log (q1 : ℝ) := Real.log_pos (by exact_mod_cast (lt_trans hA hlt))
    have hlogA : 0 < Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) := Real.log_pos hA
    exact div_le_div_of_nonneg_left (by have := chebC_nonneg; positivity) hlogA
      (Real.log_le_log (by linarith) (le_of_lt hlt))
  have h5 : ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) /
        Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) =
      chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) *
        ∑ q1 ∈ T1set x5 K, (q1 : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q1 _
    ring
  have h6 : ∑ q1 ∈ T1set x5 K, (q1 : ℝ) ≤ ∑ q ∈ (Icc 1 B).filter Nat.Prime, (q : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q1 hq1
      obtain ⟨_, hpr, _, _, _⟩ := Finset.mem_filter.mp hq1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hB q1 hq1⟩, hpr⟩
    · intro _ _ _
      exact Nat.cast_nonneg _
  have h7 := sum_primes_le hX B hBX
  have h1' : ((PairSet x5 x3).card : ℝ) ≤
      ∑ q1 ∈ T1set x5 K, ((((range (x5 + 1)).filter
        (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1)).card : ℝ)) := by
    exact_mod_cast h1
  have h6' : (∑ q1 ∈ T1set x5 K, (q1 : ℝ)) ≤ chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ) :=
    h6.trans h7
  have hmul : chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) ≥ 0 := by
    have := chebC_nonneg
    have := Real.log_pos hA
    positivity
  calc ((PairSet x5 x3).card : ℝ)
      ≤ ∑ q1 ∈ T1set x5 K, ((((range (x5 + 1)).filter
          (fun q2 => q2.Prime ∧ q1 < q2 ∧ q2 ≤ 2 ^ x3 * q1)).card : ℝ)) := h1'
    _ ≤ ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) / Real.log (q1 : ℝ) := h3
    _ ≤ ∑ q1 ∈ T1set x5 K, chebC * (2 : ℝ) ^ x3 * (q1 : ℝ) /
          Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) := h4
    _ = chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) *
          ∑ q1 ∈ T1set x5 K, (q1 : ℝ) := h5
    _ ≤ chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) *
          (chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ)) :=
      mul_le_mul_of_nonneg_left h6' hmul


def Vprod (x5 : ℕ) : ℝ :=
  ∏ p ∈ x5.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma Vprod_eq_singular (x5 : ℕ) : Vprod x5 = CentralSelberg.singular x5 := by
  unfold Vprod CentralSelberg.singular
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  have hp3 : (p : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

lemma card_Icc_div_le (x5 x6 M : ℕ) (hx6 : x6 ≤ x5) (hM : 0 < M) :
    (((Icc ((x5 - x6) / M) (x5 / M)).card : ℝ)) ≤ (x6 : ℝ) / (M : ℝ) + 2 := by
  have hlo : ((x5 - x6 : ℕ) : ℝ) / (M : ℝ) - 1 ≤ (((x5 - x6) / M : ℕ) : ℝ) := by
    have h3 : (x5 - x6 : ℕ) < M * ((x5 - x6) / M + 1) := by
      have h1 := Nat.div_add_mod (x5 - x6) M
      have h2 := Nat.mod_lt (x5 - x6) hM
      calc (x5 - x6) = M * ((x5 - x6) / M) + (x5 - x6) % M := h1.symm
        _ < M * ((x5 - x6) / M) + M := Nat.add_lt_add_left h2 _
        _ = M * ((x5 - x6) / M + 1) := by ring
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h5 : ((x5 - x6 : ℕ) : ℝ) / (M : ℝ) < (((x5 - x6) / M : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hMpos]
      have h3' : ((x5 - x6 : ℕ) : ℝ) < (M : ℝ) * ((((x5 - x6) / M : ℕ) : ℝ) + 1) := by
        exact_mod_cast h3
      linarith
    linarith
  have hhi : (((x5 / M : ℕ) : ℝ)) ≤ (x5 : ℝ) / (M : ℝ) := Nat.cast_div_le
  have hlohi : (x5 - x6) / M ≤ x5 / M + 1 := by
    have : (x5 - x6) / M ≤ x5 / M := Nat.div_le_div_right (Nat.sub_le x5 x6)
    omega
  have hcard : ((Icc ((x5 - x6) / M) (x5 / M)).card : ℝ) =
      (((x5 / M : ℕ) : ℝ) + 1 - (((x5 - x6) / M : ℕ) : ℝ)) := by
    rw [Nat.card_Icc, Nat.cast_sub hlohi]
    push_cast
    ring
  have hsub : ((x5 - x6 : ℕ) : ℝ) = (x5 : ℝ) - (x6 : ℝ) := by
    have h := Nat.sub_add_cancel hx6
    have h' : ((x5 - x6 : ℕ) : ℝ) + (x6 : ℝ) = (x5 : ℝ) := by exact_mod_cast h
    linarith
  rw [hcard]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hkey : (x5 : ℝ) / (M : ℝ) - ((x5 - x6 : ℕ) : ℝ) / (M : ℝ) = (x6 : ℝ) / (M : ℝ) := by
    rw [hsub]
    ring
  linarith

lemma sifted_sum_le (x5 x6 x3 y : ℕ) (heven : 2 ∣ x5) (hpos : 0 < x5) (hx6 : x6 ≤ x5)
    (hy : 2 ≤ y) (hyq : ∀ q ∈ PairSet x5 x3, y < q.1) :
    ∑ q ∈ PairSet x5 x3, ((Tset x5 x6 y (q.1 * q.2)).card : ℝ) ≤
      4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
          2 * ((PairSet x5 x3).card : ℝ)) +
      ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) := by
  classical
  have hterm : ∀ q ∈ PairSet x5 x3,
      ((Tset x5 x6 y (q.1 * q.2)).card : ℝ) ≤
        4 * CentralSelberg.singular x5 * ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ) /
            (Real.log ((y : ℝ) + 1)) ^ 2 +
          ((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4 := by
    intro q hq
    obtain ⟨_, h1, h2, h4, _, _, _⟩ := Finset.mem_filter.mp hq
    have hMP : (q.1 * q.2).Coprime (primorial y) :=
      (coprime_primorial_mul h1 h2 (hyq q hq) (lt_of_lt_of_le (hyq q hq) (le_of_lt h4))).symm
    have hlo : (x5 - x6) / (q.1 * q.2) ≤ x5 / (q.1 * q.2) + 1 := by
      have : (x5 - x6) / (q.1 * q.2) ≤ x5 / (q.1 * q.2) :=
        Nat.div_le_div_right (Nat.sub_le x5 x6)
      omega
    have hMhi : (q.1 * q.2) * (x5 / (q.1 * q.2)) ≤ x5 := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self x5 (q.1 * q.2)
    exact sifted_le' x5 (q.1 * q.2) ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2)) y
      heven hpos hy hMP hlo hMhi
  have hcardq : ∀ q ∈ PairSet x5 x3,
      (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) ≤
        (x6 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + 2 := by
    intro q hq
    obtain ⟨_, h1, h2, _, _, _, _⟩ := Finset.mem_filter.mp hq
    have hMpos : 0 < q.1 * q.2 := Nat.mul_pos h1.pos h2.pos
    have := card_Icc_div_le x5 x6 (q.1 * q.2) hx6 hMpos
    rwa [Nat.cast_mul] at this
  have h1 : ∑ q ∈ PairSet x5 x3, ((Tset x5 x6 y (q.1 * q.2)).card : ℝ) ≤
      ∑ q ∈ PairSet x5 x3, (4 * CentralSelberg.singular x5 *
          ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ) /
            (Real.log ((y : ℝ) + 1)) ^ 2 +
          ((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) :=
    Finset.sum_le_sum hterm
  have h2a : ∑ q ∈ PairSet x5 x3, (4 * CentralSelberg.singular x5 *
          ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ) /
            (Real.log ((y : ℝ) + 1)) ^ 2) =
      4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
        ∑ q ∈ PairSet x5 x3,
          (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) := by
    calc ∑ q ∈ PairSet x5 x3, (4 * CentralSelberg.singular x5 *
            ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ) /
              (Real.log ((y : ℝ) + 1)) ^ 2)
        = ∑ q ∈ PairSet x5 x3, ((4 * CentralSelberg.singular x5 /
              (Real.log ((y : ℝ) + 1)) ^ 2) *
              ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) := by
          apply Finset.sum_congr rfl
          intro q _
          ring
      _ = 4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
            ∑ q ∈ PairSet x5 x3,
              (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
  have h2b : ∑ _q ∈ PairSet x5 x3,
      (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) =
      ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ q ∈ PairSet x5 x3, (4 * CentralSelberg.singular x5 *
          ((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ) /
            (Real.log ((y : ℝ) + 1)) ^ 2 +
          ((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) =
      4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
        ∑ q ∈ PairSet x5 x3, (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) +
      ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) := by
    rw [Finset.sum_add_distrib, h2a, h2b]
  have h3a : ∑ q ∈ PairSet x5 x3, ((x6 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) =
      (x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    calc ∑ q ∈ PairSet x5 x3, ((x6 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))
        = ∑ q ∈ PairSet x5 x3, ((x6 : ℝ) * ((1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) := by
          apply Finset.sum_congr rfl
          intro q _
          ring
      _ = (x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
  have h3b : ∑ _q ∈ PairSet x5 x3, (2 : ℝ) = 2 * ((PairSet x5 x3).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : ∑ q ∈ PairSet x5 x3,
      (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) ≤
      (x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
        2 * ((PairSet x5 x3).card : ℝ) := by
    calc ∑ q ∈ PairSet x5 x3,
          (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ))
        ≤ ∑ q ∈ PairSet x5 x3, ((x6 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + 2) :=
          Finset.sum_le_sum hcardq
      _ = (∑ q ∈ PairSet x5 x3, (x6 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) +
            ∑ _q ∈ PairSet x5 x3, (2 : ℝ) := Finset.sum_add_distrib
      _ = _ := by
        rw [h3a, h3b]
  have hV : (0 : ℝ) ≤ 4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 := by
    have : (0 : ℝ) ≤ CentralSelberg.singular x5 := by
      linarith [CentralSelberg.singular_one_le x5]
    have : (0 : ℝ) < (Real.log ((y : ℝ) + 1)) ^ 2 :=
      pow_pos (Real.log_pos (by exact_mod_cast (show (1 : ℕ) < y + 1 by omega))) 2
    positivity
  calc ∑ q ∈ PairSet x5 x3, ((Tset x5 x6 y (q.1 * q.2)).card : ℝ)
      ≤ ∑ q ∈ PairSet x5 x3, _ := h1
    _ = 4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
          ∑ q ∈ PairSet x5 x3, (((Icc ((x5 - x6) / (q.1 * q.2)) (x5 / (q.1 * q.2))).card : ℝ)) +
        ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) := h2
    _ ≤ 4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
          ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
            2 * ((PairSet x5 x3).card : ℝ)) +
        ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) :=
      (add_le_add (mul_le_mul_of_nonneg_left h3 hV) le_rfl)

lemma eventually_log_pow_le_rpow (k : ℕ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ N : ℝ, ∀ x : ℝ, N ≤ x → (Real.log x) ^ k ≤ C * x ^ δ := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  obtain ⟨a, ha, hak⟩ : ∃ a : ℝ, 0 < a ∧ a * (k : ℝ) < δ := by
    refine ⟨δ / ((k : ℝ) + 2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk2]
    exact mul_lt_mul_of_pos_left (by linarith : (k : ℝ) < (k : ℝ) + 2) hδ
  have he : 0 < δ - a * (k : ℝ) := sub_pos.mpr hak
  refine ⟨max 1 ((1 / (a ^ k * C)) ^ (1 / (δ - a * (k : ℝ)))), fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_of_max_le_left hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxe : (1 / (a ^ k * C)) ^ (1 / (δ - a * (k : ℝ))) ≤ x := le_of_max_le_right hx
  have hlog : Real.log x ≤ x ^ a / a := by
    have h1 : Real.log x * a ≤ x ^ a := by
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 a)
      rw [Real.log_rpow hx0] at h2
      linarith
    exact (le_div_iff₀ ha).mpr h1
  have hpow : (x ^ a / a) ^ k = x ^ (a * (k : ℝ)) / a ^ k := by
    rw [div_pow, ← Real.rpow_natCast (x ^ a) k, ← Real.rpow_mul hx0.le]
  have hxp : x ^ (a * (k : ℝ)) ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx1 hak.le
  have h1e : 1 / (a ^ k * C) ≤ x ^ (δ - a * (k : ℝ)) := by
    have h3 := Real.rpow_le_rpow
      (by positivity : (0 : ℝ) ≤ (1 / (a ^ k * C)) ^ (1 / (δ - a * (k : ℝ)))) hxe he.le
    have h4 : ((1 / (a ^ k * C)) ^ (1 / (δ - a * (k : ℝ)))) ^ (δ - a * (k : ℝ)) =
        1 / (a ^ k * C) := by
      rw [← Real.rpow_mul (by positivity)]
      rw [one_div_mul_cancel he.ne', Real.rpow_one]
    rwa [h4] at h3
  have hsplit : x ^ δ = x ^ (a * (k : ℝ)) * x ^ (δ - a * (k : ℝ)) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hC1 : 1 / a ^ k ≤ C * x ^ (δ - a * (k : ℝ)) := by
    have hne : a ^ k * C ≠ 0 := by positivity
    have h5 : 1 ≤ x ^ (δ - a * (k : ℝ)) * (a ^ k * C) := by
      have h6 := mul_le_mul_of_nonneg_right h1e (by positivity : (0 : ℝ) ≤ a ^ k * C)
      rwa [div_mul_cancel₀ _ hne] at h6
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc (Real.log x) ^ k ≤ (x ^ a / a) ^ k := pow_le_pow_left₀ (Real.log_nonneg hx1) hlog k
    _ = x ^ (a * (k : ℝ)) / a ^ k := hpow
    _ = x ^ (a * (k : ℝ)) * (1 / a ^ k) := by ring
    _ ≤ x ^ (a * (k : ℝ)) * (C * x ^ (δ - a * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hC1 (by positivity)
    _ = C * x ^ δ := by
      rw [hsplit]
      ring

set_option maxHeartbeats 2000000 in
lemma main_bound {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (x1 : ℝ) (hx1 : 0 < x1) (x3 x5 x6 y K B : ℕ)
    (heven : 2 ∣ x5) (hpos : 0 < x5) (hx6 : x6 ≤ x5)
    (hband : (x5 : ℝ) ^ (817 / 1000 : ℝ) ≤ (x6 : ℝ))
    (hA : 1 < (x5 : ℝ) ^ (1 / 5 : ℝ)) (hAX : (X0 : ℝ) ≤ (x5 : ℝ) ^ (1 / 5 : ℝ))
    (hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K) (hKL : (K : ℝ) ≤ 2 * Real.log (x5 : ℝ))
    (hB : ∀ q1 ∈ T1set x5 K, q1 ≤ B) (hBX : X0 ≤ B)
    (hB2 : (B : ℝ) ^ 2 ≤ (x5 : ℝ) ^ (4 / 5 : ℝ))
    (hBlog : (1 / 5 : ℝ) * Real.log (x5 : ℝ) ≤ Real.log (B : ℝ))
    (hy : 2 ≤ y) (hy5 : y ^ 5 ≤ x5) (hyq : ∀ q ∈ PairSet x5 x3, y < q.1)
    (hlogy : (1 / 4000 : ℝ) * Real.log (x5 : ℝ) ≤ Real.log ((y : ℝ) + 1))
    (hy16 : ((y : ℝ) ^ 8) ^ 2 ≤ (x5 : ℝ) ^ (16 / 2000 : ℝ))
    (hlogz : (1 + Real.log ((y : ℝ) ^ 8)) ^ 4 ≤ (Real.log (x5 : ℝ)) ^ 4)
    (hy1 : (y : ℝ) + 1 ≤ 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ))
    (hT1 : 4 * 6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 ≤ x1 * Real.log (x5 : ℝ))
    (hT2 : 4 * 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 ≤
      x1 * (Real.log (x5 : ℝ)) ^ 2 * (x5 : ℝ) ^ (17 / 1000 : ℝ))
    (hT3 : 4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4 ≤
      x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ))
    (hT4 : 8 * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ)) :
    ((Sset x5 x6 x3).card : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ) := by
  have hx5ge1 : (1 : ℝ) ≤ (x5 : ℝ) := by
    by_contra hlt
    have hx : (x5 : ℝ) < 1 := lt_of_not_ge hlt
    have h1 := Real.rpow_lt_one (Nat.cast_nonneg _) hx (by norm_num : (0 : ℝ) < 1 / 5)
    linarith
  have hx5gt1 : (1 : ℝ) < (x5 : ℝ) := by
    rcases lt_or_eq_of_le hx5ge1 with h | h
    · exact h
    · exfalso
      rw [← h] at hA
      norm_num at hA
  have hx5pos : (0 : ℝ) < (x5 : ℝ) := by linarith
  have hL : 0 < Real.log (x5 : ℝ) := Real.log_pos hx5gt1
  have hlogA : Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) = (1 / 5 : ℝ) * Real.log (x5 : ℝ) := by
    rw [Real.log_rpow hx5pos]
  have hlogApos : 0 < Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) := by linarith
  have hcheb : 0 ≤ chebC := chebC_nonneg
  have hV : Vprod x5 = CentralSelberg.singular x5 := Vprod_eq_singular x5
  have hV1 : 1 ≤ Vprod x5 := by
    rw [hV]; exact CentralSelberg.singular_one_le x5
  have hV0 : 0 ≤ Vprod x5 := by linarith
  have hbandV : x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := by
    have h7 : x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) ≤
        x1 * Vprod x5 * (x5 : ℝ) ^ (817 / 1000 : ℝ) := by
      calc x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) = x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) * 1 := by ring
        _ ≤ x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) * Vprod x5 := by
          have h8 := mul_le_mul_of_nonneg_left hV1
            (by positivity : (0 : ℝ) ≤ x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ))
          linarith
        _ = x1 * Vprod x5 * (x5 : ℝ) ^ (817 / 1000 : ℝ) := by ring
    have h9 := mul_le_mul_of_nonneg_left hband (by positivity : (0 : ℝ) ≤ x1 * Vprod x5 / 4)
    linarith
  -- S1
  have hS1raw := pair_recip_le hX x5 x3 K hpos hA hAX hK
  have hS1 : ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
      100 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ) := by
    refine hS1raw.trans ?_
    have hlogA2 : (Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ))) ^ 2 =
        (Real.log (x5 : ℝ)) ^ 2 / 25 := by
      rw [hlogA]; ring
    have hK2 : (K : ℝ) * 2 * chebC / (Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ))) ^ 2 ≤
        100 * chebC / Real.log (x5 : ℝ) := by
      rw [hlogA2]
      have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 / 25 := by positivity
      rw [div_le_div_iff₀ hL2 hL]
      have hmul := mul_le_mul_of_nonneg_right hKL
        (by positivity : (0 : ℝ) ≤ 2 * chebC * Real.log (x5 : ℝ))
      linarith
    calc chebC * (2 : ℝ) ^ x3 * ((K : ℝ) * 2 * chebC / (Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ))) ^ 2)
        ≤ chebC * (2 : ℝ) ^ x3 * (100 * chebC / Real.log (x5 : ℝ)) :=
          mul_le_mul_of_nonneg_left hK2 (by positivity)
      _ = 100 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ) := by ring
  -- S2
  have hS2raw := pair_card_le hX x5 x3 K B hpos hA hAX hK hB hBX
  have hS2 : ((PairSet x5 x3).card : ℝ) ≤
      25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) / (Real.log (x5 : ℝ)) ^ 2 := by
    refine hS2raw.trans ?_
    have h1 : chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) ≤
        5 * chebC * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ) := by
      rw [hlogA]
      have : (0 : ℝ) < (1 / 5 : ℝ) * Real.log (x5 : ℝ) := by linarith
      rw [div_le_div_iff₀ this hL]
      nlinarith [hcheb]
    have h2 : chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ) ≤
        5 * chebC * (x5 : ℝ) ^ (4 / 5 : ℝ) / Real.log (x5 : ℝ) := by
      have hlogB : 0 < Real.log (B : ℝ) := by linarith
      rw [div_le_div_iff₀ hlogB hL]
      have hB2' : chebC * (B : ℝ) ^ 2 ≤ chebC * (x5 : ℝ) ^ (4 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hB2 hcheb
      have h3 := mul_le_mul_of_nonneg_right hB2'
        (by positivity : (0 : ℝ) ≤ Real.log (x5 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left hBlog
        (by positivity : (0 : ℝ) ≤ 5 * chebC * (x5 : ℝ) ^ (4 / 5 : ℝ))
      linarith
    calc chebC * (2 : ℝ) ^ x3 / Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) *
          (chebC * (B : ℝ) ^ 2 / Real.log (B : ℝ))
        ≤ (5 * chebC * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ)) *
            (5 * chebC * (x5 : ℝ) ^ (4 / 5 : ℝ) / Real.log (x5 : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
            (Real.log (x5 : ℝ)) ^ 2 := by ring
  -- error
  have herr : ((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4 ≤
      (x5 : ℝ) ^ (16 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 4 :=
    mul_le_mul hy16 hlogz (by positivity) (by positivity)
  -- log(y+1)
  have hlogy2 : (Real.log (x5 : ℝ)) ^ 2 / 16000000 ≤ (Real.log ((y : ℝ) + 1)) ^ 2 := by
    have hy1pos : 0 ≤ Real.log ((y : ℝ) + 1) := by
      have : (1 : ℝ) < (y : ℝ) + 1 := by exact_mod_cast (show (1 : ℕ) < y + 1 by omega)
      linarith [Real.log_pos this]
    calc (Real.log (x5 : ℝ)) ^ 2 / 16000000 =
        ((1 / 4000 : ℝ) * Real.log (x5 : ℝ)) ^ 2 := by ring
      _ ≤ (Real.log ((y : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hlogy 2
  -- card bound
  have hcardS := card_Sset_le x5 x6 x3 y hpos hx6 hy5 hyq
  have hsum := sifted_sum_le x5 x6 x3 y heven hpos hx6 hy hyq
  have hcard : ((Sset x5 x6 x3).card : ℝ) ≤ (y : ℝ) + 1 +
      4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
          2 * ((PairSet x5 x3).card : ℝ)) +
      ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) :=
    by
    have h5 := add_le_add_left hsum ((y : ℝ) + 1)
    linarith
  -- rewrite the denominator
  have hden : 4 * CentralSelberg.singular x5 / (Real.log ((y : ℝ) + 1)) ^ 2 ≤
      4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 := by
    rw [← hV]
    have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 := by positivity
    have hy2 : (0 : ℝ) < (Real.log ((y : ℝ) + 1)) ^ 2 := by
      have : (1 : ℝ) < (y : ℝ) + 1 := by exact_mod_cast (show (1 : ℕ) < y + 1 by omega)
      exact pow_pos (Real.log_pos this) 2
    rw [div_le_div_iff₀ hy2 hL2]
    have := mul_le_mul_of_nonneg_left hlogy2 (by linarith : (0 : ℝ) ≤ 4 * Vprod x5)
    linarith
  have hmain1 : ((Sset x5 x6 x3).card : ℝ) ≤ (y : ℝ) + 1 +
      4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
          2 * ((PairSet x5 x3).card : ℝ)) +
      ((PairSet x5 x3).card : ℝ) * (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) := by
    refine hcard.trans ?_
    have hnonneg : 0 ≤ (x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
        2 * ((PairSet x5 x3).card : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hden hnonneg
    linarith
  -- final algebra
  have hT1' : 6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ) ≤ x1 / 4 := by
    rw [div_le_iff₀ hL]
    linarith [hT1]
  have t1 : ((y : ℝ) + 1) * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := by
    have h1 : ((y : ℝ) + 1) * (Real.log (x5 : ℝ)) ^ 2 ≤
        2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hy1 (by positivity)
    have h2 : 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤
        2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) * (x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ) / 8) := by
      have := mul_le_mul_of_nonneg_left hT4
        (by positivity : (0 : ℝ) ≤ 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ))
      linarith
    have h3 : 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) * (x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ) / 8) =
        x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 := by
      have : (x5 : ℝ) ^ (1 / 2000 : ℝ) * (x5 : ℝ) ^ (8165 / 10000 : ℝ) =
          (x5 : ℝ) ^ (817 / 1000 : ℝ) := by
        rw [← Real.rpow_add hx5pos]
        congr 1 <;> norm_num
      calc 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) * (x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ) / 8)
          = x1 * ((x5 : ℝ) ^ (1 / 2000 : ℝ) * (x5 : ℝ) ^ (8165 / 10000 : ℝ)) / 4 := by ring
        _ = x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 := by rw [this]
    have h4 : x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := hbandV
    linarith
  have t2 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
      ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
      (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := by
    have h1 : (x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) ≤
        (x6 : ℝ) * (100 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ)) :=
      mul_le_mul_of_nonneg_left hS1 (Nat.cast_nonneg _)
    have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 := by positivity
    have h2 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
        (Real.log (x5 : ℝ)) ^ 2 ≤
        Vprod x5 * (x6 : ℝ) * (6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ)) := by
      have h3 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
          ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
          (Real.log (x5 : ℝ)) ^ 2 ≤
          4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
            ((x6 : ℝ) * (100 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ))) *
            (Real.log (x5 : ℝ)) ^ 2 := by
        have : 0 ≤ 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left h1 this
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc _ ≤ 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
            ((x6 : ℝ) * (100 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ))) *
            (Real.log (x5 : ℝ)) ^ 2 := h3
        _ = Vprod x5 * (x6 : ℝ) * (6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ)) := by
          field_simp <;> ring
    calc _ ≤ Vprod x5 * (x6 : ℝ) *
          (6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / Real.log (x5 : ℝ)) := h2
      _ ≤ Vprod x5 * (x6 : ℝ) * (x1 / 4) :=
          mul_le_mul_of_nonneg_left hT1' (by positivity)
      _ = x1 * Vprod x5 * (x6 : ℝ) / 4 := by ring
  have t3 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
      (2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 ≤
      x1 * Vprod x5 * (x6 : ℝ) / 4 := by
    have hT2' : 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / (Real.log (x5 : ℝ)) ^ 2 ≤
        x1 * (x5 : ℝ) ^ (17 / 1000 : ℝ) / 4 := by
      have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 := by positivity
      rw [div_le_iff₀ hL2]
      linarith [hT2]
    have h1 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        (2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 ≤
        Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) *
          (3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / (Real.log (x5 : ℝ)) ^ 2) := by
      have h2 : 2 * ((PairSet x5 x3).card : ℝ) ≤
          2 * (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
            (Real.log (x5 : ℝ)) ^ 2) := by linarith [hS2]
      have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 := by positivity
      have h3 : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
          (2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 ≤
          4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
            (2 * (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
              (Real.log (x5 : ℝ)) ^ 2)) * (Real.log (x5 : ℝ)) ^ 2 := by
        have : 0 ≤ 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left h2 this
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc _ ≤ 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
            (2 * (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
              (Real.log (x5 : ℝ)) ^ 2)) * (Real.log (x5 : ℝ)) ^ 2 := h3
        _ = Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) *
            (3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / (Real.log (x5 : ℝ)) ^ 2) := by
          field_simp <;> ring
    have h4 : Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) *
        (3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / (Real.log (x5 : ℝ)) ^ 2) ≤
        Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) * (x1 * (x5 : ℝ) ^ (17 / 1000 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hT2' (by positivity)
    have h5 : (x5 : ℝ) ^ (4 / 5 : ℝ) * (x5 : ℝ) ^ (17 / 1000 : ℝ) =
        (x5 : ℝ) ^ (817 / 1000 : ℝ) := by
      rw [← Real.rpow_add hx5pos]
      congr 1 <;> norm_num
    have h6 : Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) * (x1 * (x5 : ℝ) ^ (17 / 1000 : ℝ) / 4) ≤
        x1 * Vprod x5 * (x6 : ℝ) / 4 := by
      have : Vprod x5 * (x5 : ℝ) ^ (4 / 5 : ℝ) * (x1 * (x5 : ℝ) ^ (17 / 1000 : ℝ) / 4) =
          x1 * Vprod x5 * ((x5 : ℝ) ^ (4 / 5 : ℝ) * (x5 : ℝ) ^ (17 / 1000 : ℝ)) / 4 := by ring
      rw [this, h5]
      have := mul_le_mul_of_nonneg_left hband (by positivity : (0 : ℝ) ≤ x1 * Vprod x5 / 4)
      linarith
    linarith
  have t4 : ((PairSet x5 x3).card : ℝ) *
      (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) *
      (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := by
    have hT3' : 25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4 ≤
        x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) / 4 := by linarith [hT3]
    have h1 : ((PairSet x5 x3).card : ℝ) *
        (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) *
        (Real.log (x5 : ℝ)) ^ 2 ≤
        (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
          (Real.log (x5 : ℝ)) ^ 2) *
          ((x5 : ℝ) ^ (16 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 4) *
          (Real.log (x5 : ℝ)) ^ 2 :=
      mul_le_mul (mul_le_mul hS2 herr (by positivity) (by positivity)) le_rfl (by positivity)
        (by positivity)
    have h2 : (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
          (Real.log (x5 : ℝ)) ^ 2) *
          ((x5 : ℝ) ^ (16 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 4) *
          (Real.log (x5 : ℝ)) ^ 2 =
        (x5 : ℝ) ^ (4 / 5 : ℝ) * (x5 : ℝ) ^ (16 / 2000 : ℝ) *
          (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4) := by
      have hL2 : (0 : ℝ) < (Real.log (x5 : ℝ)) ^ 2 := by positivity
      field_simp <;> ring
    have h3 : (x5 : ℝ) ^ (4 / 5 : ℝ) * (x5 : ℝ) ^ (16 / 2000 : ℝ) =
        (x5 : ℝ) ^ (808 / 1000 : ℝ) := by
      rw [← Real.rpow_add hx5pos]
      congr 1 <;> norm_num
    have h4 : (x5 : ℝ) ^ (808 / 1000 : ℝ) *
        (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4) ≤
        (x5 : ℝ) ^ (808 / 1000 : ℝ) * (x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hT3' (by positivity)
    have h5 : (x5 : ℝ) ^ (808 / 1000 : ℝ) * (x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) / 4) =
        x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 := by
      have : (x5 : ℝ) ^ (808 / 1000 : ℝ) * (x5 : ℝ) ^ (9 / 1000 : ℝ) =
          (x5 : ℝ) ^ (817 / 1000 : ℝ) := by
        rw [← Real.rpow_add hx5pos]
        congr 1 <;> norm_num
      calc (x5 : ℝ) ^ (808 / 1000 : ℝ) * (x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) / 4)
          = x1 * ((x5 : ℝ) ^ (808 / 1000 : ℝ) * (x5 : ℝ) ^ (9 / 1000 : ℝ)) / 4 := by ring
        _ = x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 := by rw [this]
    calc ((PairSet x5 x3).card : ℝ) *
          (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) *
          (Real.log (x5 : ℝ)) ^ 2
        ≤ (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (x5 : ℝ) ^ (4 / 5 : ℝ) /
            (Real.log (x5 : ℝ)) ^ 2) *
            ((x5 : ℝ) ^ (16 / 2000 : ℝ) * (Real.log (x5 : ℝ)) ^ 4) *
            (Real.log (x5 : ℝ)) ^ 2 := h1
      _ = (x5 : ℝ) ^ (4 / 5 : ℝ) * (x5 : ℝ) ^ (16 / 2000 : ℝ) *
            (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4) := h2
      _ = (x5 : ℝ) ^ (808 / 1000 : ℝ) *
            (25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4) := by rw [h3]
      _ ≤ (x5 : ℝ) ^ (808 / 1000 : ℝ) * (x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) / 4) := h4
      _ = x1 * (x5 : ℝ) ^ (817 / 1000 : ℝ) / 4 := h5
      _ ≤ x1 * Vprod x5 * (x6 : ℝ) / 4 := hbandV
  have hfinal : ((Sset x5 x6 x3).card : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤
      ((y : ℝ) + 1) * (Real.log (x5 : ℝ)) ^ 2 +
      4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
          2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 +
      ((PairSet x5 x3).card : ℝ) *
        (((y : ℝ) ^ 8) ^ 2 * (1 + Real.log ((y : ℝ) ^ 8)) ^ 4) *
        (Real.log (x5 : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hmain1 (by positivity : (0 : ℝ) ≤ (Real.log (x5 : ℝ)) ^ 2)
    linarith
  have hsplit : 4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) +
          2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 =
      4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        ((x6 : ℝ) * ∑ q ∈ PairSet x5 x3, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
        (Real.log (x5 : ℝ)) ^ 2 +
      4 * Vprod x5 * 16000000 / (Real.log (x5 : ℝ)) ^ 2 *
        (2 * ((PairSet x5 x3).card : ℝ)) * (Real.log (x5 : ℝ)) ^ 2 := by ring
  linarith

end
end Conjectures.Cuts.Task7f84680458909585fc60a706_aux

open Conjectures.Cuts.Task7f84680458909585fc60a706_aux

set_option maxHeartbeats 2000000 in
private lemma main_of {X0 : ℕ}
    (hX : ∀ n : ℕ, X0 ≤ n → (Nat.primeCounting n : ℝ) ≤ chebC * (n : ℝ) / Real.log (n : ℝ))
    (x1 : ℝ) (hx1 : 0 < x1) (x3 : ℕ) :
    ∃ N : ℝ, ∀ x5 : ℕ, N ≤ (x5 : ℝ) → 2 ∣ x5 → ∀ x6 : ℕ, x6 ≤ x5 →
      (x5 : ℝ) ^ (817 / 1000 : ℝ) ≤ (x6 : ℝ) →
      ((Sset x5 x6 x3).card : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcheb : 0 < chebC := by
    unfold chebC
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  have hlog2lb : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨N3, hN3⟩ := eventually_log_pow_le_rpow 4 (δ := 9 / 2000)
    (C := x1 / (4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3)) (by norm_num) (by positivity)
  obtain ⟨N4, hN4⟩ := eventually_log_pow_le_rpow 2 (δ := 8165 / 20000)
    (C := x1 / 8) (by norm_num) (by positivity)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      1 ≤ x ∧ (X0 : ℝ) ≤ x ^ (1 / 5 : ℝ) ∧ (X0 : ℝ) + 1 ≤ x ^ (2 / 5 : ℝ) ∧
      2 ≤ x ^ (1 / 5 : ℝ) ∧ 3 ≤ x ^ (1 / 2000 : ℝ) ∧ 4 ≤ Real.log x ∧
      4 * 6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / x1 ≤ Real.log x ∧
      max 1 (4 * 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / x1) ≤ Real.log x ∧
      (Real.log x) ^ 4 ≤ x1 / (4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3) * x ^ (9 / 2000 : ℝ) ∧
      (Real.log x) ^ 2 ≤ x1 / 8 * x ^ (8165 / 20000 : ℝ) := by
    have e1 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
    have e2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (X0 : ℝ)
    have e3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).eventually_ge_atTop
      ((X0 : ℝ) + 1)
    have e4 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop 2
    have e5 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).eventually_ge_atTop 3
    have e6 := Real.tendsto_log_atTop.eventually_ge_atTop 4
    have e7 := Real.tendsto_log_atTop.eventually_ge_atTop
      (4 * 6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / x1)
    have e8 := Real.tendsto_log_atTop.eventually_ge_atTop
      (max 1 (4 * 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / x1))
    have e9 : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ 4 ≤ x1 / (4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3) * x ^ (9 / 2000 : ℝ) :=
      (Filter.eventually_ge_atTop N3).mono (fun x hx => hN3 x hx)
    have e10 : ∀ᶠ x : ℝ in Filter.atTop,
        (Real.log x) ^ 2 ≤ x1 / 8 * x ^ (8165 / 20000 : ℝ) :=
      (Filter.eventually_ge_atTop N4).mono (fun x hx => hN4 x hx)
    exact e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and e10))))))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun x5 hx5 heven x6 hx6 hband => ?_⟩
  obtain ⟨h1x, hX05, hX25, h2u, h3v, hL4, he7, he8, he9, he10⟩ := hN (x5 : ℝ) hx5
  have hx5ge1 : (1 : ℝ) ≤ (x5 : ℝ) := h1x
  have hx5pos : (0 : ℝ) < (x5 : ℝ) := by linarith
  have hpos : 0 < x5 := by exact_mod_cast hx5pos
  set y := ⌊(x5 : ℝ) ^ (1 / 2000 : ℝ)⌋₊ with hydef
  set K := ⌈Real.log (x5 : ℝ) / Real.log 2⌉₊ + 1 with hKdef
  set B := ⌊(x5 : ℝ) ^ (2 / 5 : ℝ)⌋₊ with hBdef
  have hy : 2 ≤ y := by
    rw [hydef]
    exact le_trans (by decide : (2 : ℕ) ≤ 3) (Nat.le_floor h3v)
  have hy5 : y ^ 5 ≤ x5 := by
    have h1 : (y : ℝ) ≤ (x5 : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [hydef]; exact Nat.floor_le (by positivity)
    have h2 : (y : ℝ) ^ 5 ≤ ((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) h1 5
    have h3 : ((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ 5 = (x5 : ℝ) ^ (1 / 400 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx5pos.le]
      congr 1 <;> norm_num
    have h4 : (x5 : ℝ) ^ (1 / 400 : ℝ) ≤ (x5 : ℝ) := by
      have h4a := Real.rpow_le_rpow_of_exponent_le hx5ge1 (by norm_num : (1 / 400 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at h4a
    have h5 : (y : ℝ) ^ 5 ≤ (x5 : ℝ) := by linarith
    exact_mod_cast h5
  have hyq : ∀ q ∈ PairSet x5 x3, y < q.1 := by
    intro q hq
    obtain ⟨_, _, _, _, _, hq5, _⟩ := Finset.mem_filter.mp hq
    have h1 : y ^ 5 < q.1 ^ 5 := lt_of_le_of_lt hy5 hq5
    by_contra hlt
    have h2 : q.1 ≤ y := le_of_not_gt hlt
    have h3 := Nat.pow_le_pow_left h2 5
    omega
  have hlogy : (1 / 4000 : ℝ) * Real.log (x5 : ℝ) ≤ Real.log ((y : ℝ) + 1) := by
    have h1 : (x5 : ℝ) ^ (1 / 2000 : ℝ) < (y : ℝ) + 1 := by
      rw [hydef]; exact Nat.lt_floor_add_one _
    have h2 : Real.log ((x5 : ℝ) ^ (1 / 2000 : ℝ)) ≤ Real.log ((y : ℝ) + 1) :=
      Real.log_le_log (Real.rpow_pos_of_pos hx5pos _) h1.le
    rw [Real.log_rpow hx5pos] at h2
    linarith
  have hy16 : ((y : ℝ) ^ 8) ^ 2 ≤ (x5 : ℝ) ^ (16 / 2000 : ℝ) := by
    have h1 : (y : ℝ) ≤ (x5 : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [hydef]; exact Nat.floor_le (by positivity)
    have h2 : ((y : ℝ) ^ 8) ^ 2 ≤ (((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ 8) ^ 2 := by
      have h2a := pow_le_pow_left₀ (by positivity) h1 8
      exact pow_le_pow_left₀ (by positivity) h2a 2
    have h3 : (((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ 8) ^ 2 =
        ((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ (16 : ℕ) := by ring
    have h4 : ((x5 : ℝ) ^ (1 / 2000 : ℝ)) ^ (16 : ℕ) = (x5 : ℝ) ^ (16 / 2000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx5pos.le]
      congr 1 <;> norm_num
    linarith
  have hlogz : (1 + Real.log ((y : ℝ) ^ 8)) ^ 4 ≤ (Real.log (x5 : ℝ)) ^ 4 := by
    have h1 : (y : ℝ) ≤ (x5 : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [hydef]; exact Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
    have h3 : Real.log ((y : ℝ) ^ 8) = 8 * Real.log (y : ℝ) := by
      rw [Real.log_pow]; push_cast; ring
    have h4 : Real.log (y : ℝ) ≤ Real.log ((x5 : ℝ) ^ (1 / 2000 : ℝ)) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_rpow hx5pos] at h4
    have h5 : 1 + Real.log ((y : ℝ) ^ 8) ≤ Real.log (x5 : ℝ) := by
      rw [h3]
      have hL : (2 : ℝ) ≤ Real.log (x5 : ℝ) := by linarith
      linarith
    have h6 : 0 ≤ 1 + Real.log ((y : ℝ) ^ 8) := by
      have hy8 : 1 ≤ y ^ 8 := by
        have hy8a := Nat.pow_le_pow_left hy 8
        omega
      have : 0 ≤ Real.log ((y : ℝ) ^ 8) :=
        Real.log_nonneg (by exact_mod_cast hy8)
      linarith
    exact pow_le_pow_left₀ h6 h5 4
  have hy1 : (y : ℝ) + 1 ≤ 2 * (x5 : ℝ) ^ (1 / 2000 : ℝ) := by
    have h0 : (y : ℝ) ≤ (x5 : ℝ) ^ (1 / 2000 : ℝ) := by
      rw [hydef]; exact Nat.floor_le (by positivity)
    have h2 : 1 ≤ (x5 : ℝ) ^ (1 / 2000 : ℝ) := Real.one_le_rpow hx5ge1 (by norm_num)
    linarith
  have hA : 1 < (x5 : ℝ) ^ (1 / 5 : ℝ) := by linarith
  have hAX : (X0 : ℝ) ≤ (x5 : ℝ) ^ (1 / 5 : ℝ) := hX05
  have hK : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (2 : ℝ) ^ K := by
    have h1 : (⌈Real.log (x5 : ℝ) / Real.log 2⌉₊ : ℝ) ≤ (K : ℝ) := by
      rw [hKdef]; exact_mod_cast Nat.le_succ _
    have h2 : Real.log (x5 : ℝ) / Real.log 2 ≤ (⌈Real.log (x5 : ℝ) / Real.log 2⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h3 : Real.log (x5 : ℝ) ≤ (K : ℝ) * Real.log 2 := by
      rw [div_le_iff₀ hlog2] at h2
      have h3a := mul_le_mul_of_nonneg_right h1 hlog2.le
      linarith
    have h4 : Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_rpow hx5pos, Real.log_pow]
      linarith
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx5pos _) (by positivity)).mp h4
  have hKL : (K : ℝ) ≤ 2 * Real.log (x5 : ℝ) := by
    have h1 : (⌈Real.log (x5 : ℝ) / Real.log 2⌉₊ : ℝ) ≤
        (⌊Real.log (x5 : ℝ) / Real.log 2⌋₊ : ℝ) + 1 := by
      have h1a : Real.log (x5 : ℝ) / Real.log 2 ≤
          ((⌊Real.log (x5 : ℝ) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) := by
        have h1b := Nat.lt_floor_add_one (Real.log (x5 : ℝ) / Real.log 2)
        push_cast
        linarith
      have h1c : ⌈Real.log (x5 : ℝ) / Real.log 2⌉₊ ≤
          ⌊Real.log (x5 : ℝ) / Real.log 2⌋₊ + 1 := Nat.ceil_le.mpr h1a
      exact_mod_cast h1c
    have h2 : (⌊Real.log (x5 : ℝ) / Real.log 2⌋₊ : ℝ) ≤ Real.log (x5 : ℝ) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg hx5ge1) hlog2.le)
    have h3 : Real.log (x5 : ℝ) / Real.log 2 ≤ 3 / 2 * Real.log (x5 : ℝ) := by
      rw [div_le_iff₀ hlog2]
      have h3a : (1 : ℝ) ≤ 3 / 2 * Real.log 2 := by linarith
      have h3b := mul_le_mul_of_nonneg_left h3a (by linarith : (0 : ℝ) ≤ Real.log (x5 : ℝ))
      linarith
    rw [hKdef]
    push_cast
    linarith
  have hB : ∀ q1 ∈ T1set x5 K, q1 ≤ B := by
    intro q1 hq1
    have h3 : (q1 : ℝ) ≤ (x5 : ℝ) ^ (2 / 5 : ℝ) := (Finset.mem_filter.mp hq1).2.2.2.2
    rw [hBdef]; exact Nat.le_floor h3
  have hBX : X0 ≤ B := by
    rw [hBdef]; exact Nat.le_floor (by linarith)
  have hB2 : (B : ℝ) ^ 2 ≤ (x5 : ℝ) ^ (4 / 5 : ℝ) := by
    have h1 : (B : ℝ) ≤ (x5 : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hBdef]; exact Nat.floor_le (by positivity)
    have h2 : (B : ℝ) ^ 2 ≤ ((x5 : ℝ) ^ (2 / 5 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((x5 : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (x5 : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx5pos.le]
      congr 1 <;> norm_num
    linarith
  have hBlog : (1 / 5 : ℝ) * Real.log (x5 : ℝ) ≤ Real.log (B : ℝ) := by
    have h1 : (x5 : ℝ) ^ (1 / 5 : ℝ) + 1 ≤ (x5 : ℝ) ^ (2 / 5 : ℝ) := by
      have hu : (x5 : ℝ) ^ (2 / 5 : ℝ) =
          (x5 : ℝ) ^ (1 / 5 : ℝ) * (x5 : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hx5pos]
        congr 1 <;> norm_num
      nlinarith
    have h2 : (x5 : ℝ) ^ (2 / 5 : ℝ) < (B : ℝ) + 1 := by
      rw [hBdef]; exact Nat.lt_floor_add_one _
    have h3 : (x5 : ℝ) ^ (1 / 5 : ℝ) ≤ (B : ℝ) := by linarith
    have h4 : Real.log ((x5 : ℝ) ^ (1 / 5 : ℝ)) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hx5pos _) h3
    rwa [Real.log_rpow hx5pos] at h4
  have hT1 : 4 * 6400000000 * chebC ^ 2 * (2 : ℝ) ^ x3 ≤ x1 * Real.log (x5 : ℝ) := by
    rw [div_le_iff₀ hx1] at he7
    linarith
  have hT2 : 4 * 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 ≤
      x1 * (Real.log (x5 : ℝ)) ^ 2 * (x5 : ℝ) ^ (17 / 1000 : ℝ) := by
    have hL1 : 1 ≤ Real.log (x5 : ℝ) := le_of_max_le_left he8
    have hL2 : 4 * 3200000000 * chebC ^ 2 * (2 : ℝ) ^ x3 / x1 ≤ Real.log (x5 : ℝ) :=
      le_of_max_le_right he8
    rw [div_le_iff₀ hx1] at hL2
    have h1 : Real.log (x5 : ℝ) ≤ (Real.log (x5 : ℝ)) ^ 2 := by nlinarith
    have h2 : 1 ≤ (x5 : ℝ) ^ (17 / 1000 : ℝ) := Real.one_le_rpow hx5ge1 (by norm_num)
    have h3 : x1 * Real.log (x5 : ℝ) ≤
        x1 * (Real.log (x5 : ℝ)) ^ 2 * (x5 : ℝ) ^ (17 / 1000 : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_left h1 hx1.le
      have h5 := mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ x1 * (Real.log (x5 : ℝ)) ^ 2)
      linarith
    linarith
  have hT3 : 4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4 ≤
      x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) := by
    have h1 : 4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 * (Real.log (x5 : ℝ)) ^ 4 ≤
        4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 *
          (x1 / (4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3) * (x5 : ℝ) ^ (9 / 2000 : ℝ)) :=
      mul_le_mul_of_nonneg_left he9 (by positivity)
    have h2 : 4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 *
        (x1 / (4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3) * (x5 : ℝ) ^ (9 / 2000 : ℝ)) =
        x1 * (x5 : ℝ) ^ (9 / 2000 : ℝ) := by
      have hne : 4 * 25 * chebC ^ 2 * (2 : ℝ) ^ x3 ≠ 0 := by positivity
      field_simp
    have h3 : (x5 : ℝ) ^ (9 / 2000 : ℝ) ≤ (x5 : ℝ) ^ (9 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx5ge1 (by norm_num)
    have h4 : x1 * (x5 : ℝ) ^ (9 / 2000 : ℝ) ≤ x1 * (x5 : ℝ) ^ (9 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 hx1.le
    linarith
  have hT4 : 8 * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ) := by
    have h1 : 8 * (Real.log (x5 : ℝ)) ^ 2 ≤ 8 * (x1 / 8 * (x5 : ℝ) ^ (8165 / 20000 : ℝ)) :=
      mul_le_mul_of_nonneg_left he10 (by norm_num)
    have h2 : 8 * (x1 / 8 * (x5 : ℝ) ^ (8165 / 20000 : ℝ)) =
        x1 * (x5 : ℝ) ^ (8165 / 20000 : ℝ) := by ring
    have h3 : (x5 : ℝ) ^ (8165 / 20000 : ℝ) ≤ (x5 : ℝ) ^ (8165 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx5ge1 (by norm_num)
    have h4 : x1 * (x5 : ℝ) ^ (8165 / 20000 : ℝ) ≤ x1 * (x5 : ℝ) ^ (8165 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left h3 hx1.le
    linarith
  exact main_bound hX x1 hx1 x3 x5 x6 y K B heven hpos hx6 hband hA hAX hK hKL hB hBX hB2
    hBlog hy hy5 hyq hlogy hy16 hlogz hy1 hT1 hT2 hT3 hT4

set_option maxHeartbeats 2000000 in
theorem Conjectures.Cuts.Task7f84680458909585fc60a706 :
∀ (x1 : ℝ),   (0 : ℝ) < x1 →     ∀ (x3 : ℕ),       ∃ (x4 : ℕ),         ∀ (x5 x6 : ℕ),           x4 ≤ x5 →             Even x5 →               x6 ≤ x5 →                 (↑x5 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   have x11 : Finset ℕ := {x11 ∈ Finset.Icc (0 : ℕ) ((0 : ℕ) + x6) | Nat.Prime x11 ∧ ∃ x12 ∈ Finset.range (x5 + (1 : ℕ)), ∃ x13 ∈ Finset.range (x5 + (1 : ℕ)), ∃ x14 ∈ Finset.range (x5 + (1 : ℕ)), Nat.Prime x12 ∧ Nat.Prime x13 ∧ Nat.Prime x14 ∧ x12 < x13 ∧ x13 ≤ (2 : ℕ) ^ x3 * x12 ∧ x5 - x11 = x12 * x13 * x14 ∧ x5 < x12 ^ (5 : ℕ) ∧ x5 < x14 ^ (5 : ℕ)};                   have x12 : ℝ := ∏ x12 ∈ x5.primeFactors with (2 : ℕ) < x12, ((↑x12 : ℝ) - (1 : ℝ)) / ((↑x12 : ℝ) - (2 : ℝ));                   (↑x11.card : ℝ) * Real.log (↑x5 : ℝ) ^ (2 : ℕ) ≤ x1 * x12 * (↑x6 : ℝ) := by
  intro x1 hx1 x3
  obtain ⟨X0, hX0, hX⟩ := cheb_exists_two
  obtain ⟨N, hN⟩ := main_of hX x1 hx1 x3
  refine ⟨⌈N⌉₊ + 1, fun x5 x6 hx4 heven hx6 hband => ?_⟩
  have h2 : N ≤ (x5 : ℝ) := by
    have h3 : (⌈N⌉₊ : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast (by omega : ⌈N⌉₊ ≤ x5)
    exact le_trans (Nat.le_ceil N) h3
  change ((Sset x5 x6 x3).card : ℝ) * (Real.log (x5 : ℝ)) ^ 2 ≤ x1 * Vprod x5 * (x6 : ℝ)
  exact hN x5 h2 (Even.two_dvd heven) x6 hx6 hband
