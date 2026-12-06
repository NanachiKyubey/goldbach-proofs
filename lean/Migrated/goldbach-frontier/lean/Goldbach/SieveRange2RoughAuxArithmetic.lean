import Goldbach.SieveRange2Defs

/-! Counting rough layers by a real upper endpoint and peeling off one prime. -/

namespace Goldbach.SieveRange2Rough

open Finset
open scoped Classical

noncomputable section

def Rough (z : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ ∀ q ∈ n.primeFactors, z ≤ (q : ℝ)

def layerSet (z T : ℝ) (j : ℕ) : Finset ℕ :=
  (Icc 1 ⌊T⌋₊).filter fun n => Rough z n ∧ n.primeFactorsList.length = j

def count (z T : ℝ) (j : ℕ) : ℝ := (layerSet z T j).card

def logWeight (z T : ℝ) (j : ℕ) : ℝ :=
  ∑ n ∈ layerSet z T j, Real.log n

def primeWindow (z T : ℝ) : Finset ℕ :=
  (Icc ⌈z⌉₊ ⌊T⌋₊).filter Nat.Prime

def thetaWindow (z T : ℝ) : ℝ := ∑ q ∈ primeWindow z T, Real.log q

def distinctWeight (z T : ℝ) (j : ℕ) : ℝ :=
  ∑ n ∈ layerSet z T j, ∑ q ∈ n.primeFactors, Real.log q

lemma mem_layerSet {z T : ℝ} {j n : ℕ} (hT : 0 ≤ T) :
    n ∈ layerSet z T j ↔ Rough z n ∧ (n : ℝ) ≤ T ∧ n.primeFactorsList.length = j := by
  rw [layerSet, mem_filter, mem_Icc, Nat.le_floor_iff hT, Rough]
  tauto

lemma mem_primeWindow {z T : ℝ} {q : ℕ} (hT : 0 ≤ T) :
    q ∈ primeWindow z T ↔ Nat.Prime q ∧ z ≤ (q : ℝ) ∧ (q : ℝ) ≤ T := by
  simp only [primeWindow, mem_filter, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hT]
  tauto

lemma pow_le_of_rough {z : ℝ} {n : ℕ} (hz : 0 ≤ z) (hn : Rough z n) :
    z ^ n.primeFactorsList.length ≤ (n : ℝ) := by
  have hcut : (⌈z⌉₊ : ℝ) ^ n.primeFactorsList.length ≤ (n : ℝ) := by
    exact_mod_cast (calc
      ⌈z⌉₊ ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
        n.primeFactorsList.pow_card_le_prod ⌈z⌉₊ fun q hq =>
          Nat.ceil_le.mpr (hn.2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq))
      _ = n := Nat.prod_primeFactorsList hn.1.ne')
  exact (pow_le_pow_left₀ hz (Nat.le_ceil _) _).trans hcut

lemma pow_le_of_mem {z T : ℝ} {j n : ℕ} (hz : 0 ≤ z) (hT : 0 ≤ T)
    (hn : n ∈ layerSet z T j) : z ^ j ≤ (n : ℝ) := by
  obtain ⟨hn, _, hj⟩ := (mem_layerSet hT).mp hn
  simpa only [hj] using pow_le_of_rough hz hn

lemma layerSet_eq_empty {z T : ℝ} {j : ℕ} (hz : 0 ≤ z) (hT : 0 ≤ T)
    (h : T < z ^ j) : layerSet z T j = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  exact h.not_ge ((pow_le_of_mem hz hT hn).trans ((mem_layerSet hT).mp hn).2.1)

private lemma prime_of_length_one {n : ℕ} (hn : 0 < n)
    (hj : n.primeFactorsList.length = 1) : n.Prime := by
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hj
  have hqn : q = n := by simpa [hq] using Nat.prod_primeFactorsList hn.ne'
  subst n
  exact Nat.prime_of_mem_primeFactorsList (n := q) (by rw [hq]; simp)

lemma logWeight_one {z T : ℝ} (hT : 0 ≤ T) :
    logWeight z T 1 = thetaWindow z T := by
  unfold logWeight thetaWindow
  congr 1
  ext n
  rw [mem_layerSet hT, mem_primeWindow hT]
  constructor
  · rintro ⟨hn, hTn, hj⟩
    have hp := prime_of_length_one hn.1 hj
    exact ⟨hp, hn.2 n (by simp [hp.primeFactors]), hTn⟩
  · rintro ⟨hp, hz, hTn⟩
    exact ⟨⟨hp.pos, by simpa [hp.primeFactors] using hz⟩, hTn,
      by simp [Nat.primeFactorsList_prime hp]⟩

private lemma rough_mul_prime {z : ℝ} {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    Rough z (q * m) ↔ z ≤ (q : ℝ) ∧ Rough z m := by
  simp [Rough, Nat.mul_pos hq.pos hm, hm, Nat.primeFactors_mul hq.ne_zero hm.ne',
    hq.primeFactors, Finset.singleton_union]

private lemma length_mul_prime {q m : ℕ} (hq : q.Prime) (hm : 0 < m) :
    (q * m).primeFactorsList.length = m.primeFactorsList.length + 1 := by
  have h := (Nat.perm_primeFactorsList_mul hq.ne_zero hm.ne').length_eq
  simpa [Nat.primeFactorsList_prime hq, Nat.add_comm] using h

/-- Each pair is indexed either by its product and a prime divisor, or by the
cofactor and the prime removed from it. The prime is counted once per product. -/
lemma distinctWeight_eq {z T : ℝ} (hz : 0 < z) (hT : 0 ≤ T) (j : ℕ) :
    distinctWeight z T (j + 1) =
      ∑ m ∈ layerSet z (T / z) j, thetaWindow z (T / m) := by
  unfold distinctWeight thetaWindow
  rw [sum_sigma', sum_sigma']
  have hTz : 0 ≤ T / z := div_nonneg hT hz.le
  have forward {n q : ℕ} (hn : n ∈ layerSet z T (j + 1)) (hq : q ∈ n.primeFactors) :
      ⟨n / q, q⟩ ∈ (layerSet z (T / z) j).sigma (fun m => primeWindow z (T / m)) := by
    obtain ⟨hrough, hnT, hj⟩ := (mem_layerSet hT).mp hn
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have he := Nat.mul_div_cancel' hd
    have hm : 0 < n / q := Nat.pos_of_ne_zero fun h => by
      rw [h, mul_zero] at he
      exact hrough.1.ne' he.symm
    have hmR : 0 < ((n / q : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have hqm : (q : ℝ) * ((n / q : ℕ) : ℝ) ≤ T := by
      rw [← Nat.cast_mul, he]
      exact hnT
    have hzq := hrough.2 q hq
    have hmr : Rough z (n / q) := by
      apply ((rough_mul_prime hp hm).mp ?_).2
      rwa [he]
    have hmj : (n / q).primeFactorsList.length = j := by
      have hl := length_mul_prime hp hm
      rw [he, hj] at hl
      omega
    exact mem_sigma.mpr ⟨(mem_layerSet hTz).mpr ⟨hmr, (le_div_iff₀ hz).mpr
      ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hzq hmR.le).trans hqm)), hmj⟩,
      (mem_primeWindow (div_nonneg hT hmR.le)).mpr ⟨hp, hzq, (le_div_iff₀ hmR).mpr hqm⟩⟩
  refine sum_bij' (fun p _ => ⟨p.1 / p.2, p.2⟩) (fun p _ => ⟨p.2 * p.1, p.2⟩)
    (fun p hp => forward (mem_sigma.mp hp).1 (mem_sigma.mp hp).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m, q⟩ hp
    obtain ⟨hm, hq⟩ := mem_sigma.mp hp
    obtain ⟨hmr, _, hmj⟩ := (mem_layerSet hTz).mp hm
    have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hmr.1
    obtain ⟨hqp, hzq, hqT⟩ := (mem_primeWindow (div_nonneg hT hmR.le)).mp hq
    refine mem_sigma.mpr ⟨(mem_layerSet hT).mpr ⟨(rough_mul_prime hqp hmr.1).mpr ⟨hzq, hmr⟩,
      ?_, by rw [length_mul_prime hqp hmr.1, hmj]⟩, ?_⟩
    · rw [Nat.cast_mul]
      exact (le_div_iff₀ hmR).mp hqT
    · exact Nat.mem_primeFactors.mpr ⟨hqp, dvd_mul_right q m, mul_ne_zero hqp.ne_zero hmr.1.ne'⟩
  · rintro ⟨n, q⟩ hp
    change (⟨q * (n / q), q⟩ : Σ _ : ℕ, ℕ) = ⟨n, q⟩
    rw [Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (mem_sigma.mp hp).2).2.1]
  · rintro ⟨m, q⟩ hp
    obtain ⟨hm, hq⟩ := mem_sigma.mp hp
    have hmR := Nat.cast_nonneg (α := ℝ) m
    have hqp := ((mem_primeWindow (div_nonneg hT hmR)).mp hq).1
    change (⟨q * m / q, q⟩ : Σ _ : ℕ, ℕ) = ⟨m, q⟩
    rw [Nat.mul_div_cancel_left m hqp.pos]

private lemma sum_distinct_log {n : ℕ} :
    (∑ q ∈ n.primeFactors, Real.log q) =
      Real.log ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun q hq => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hq).1.ne_zero

private lemma inverse_square_tail (a N : ℕ) (ha : 2 ≤ a) (hN : a ≤ N) :
    (∑ q ∈ Icc a N, ((q : ℝ) ^ 2)⁻¹) ≤ ((a : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹ := by
  have step (q : ℕ) (hq : 2 ≤ q) :
      ((q : ℝ) ^ 2)⁻¹ ≤ ((q : ℝ) - 1)⁻¹ - (q : ℝ)⁻¹ := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : 0 < (q : ℝ) := by linarith
    have hsub : 0 < (q : ℝ) - 1 := by linarith
    calc
      _ ≤ ((q : ℝ) * ((q : ℝ) - 1))⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith
      _ = _ := by field_simp; ring
  induction N, hN using Nat.le_induction with
  | base => simpa using step a ha
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : a ≤ n + 1)]
    have hs := step (n + 1) (by omega)
    push_cast at hs ⊢
    rw [add_sub_cancel_right] at hs
    linarith only [ih, hs]

private lemma repeated_card_le {z T : ℝ} (hz : 2 ≤ z) (hT : 0 ≤ T) (j : ℕ) :
    (((layerSet z T j).filter fun n => ¬ Squarefree n).card : ℝ) ≤ 2 * T / z := by
  let P := Icc ⌈z⌉₊ ⌊T⌋₊
  let B (q : ℕ) := (Icc 1 ⌊T⌋₊).filter fun n => q ^ 2 ∣ n
  have hsub : (layerSet z T j).filter (fun n => ¬ Squarefree n) ⊆ P.biUnion B := by
    intro n hn
    obtain ⟨hn, hnSq⟩ := mem_filter.mp hn
    obtain ⟨hr, hnT, _⟩ := (mem_layerSet hT).mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnSq
    push Not at hnSq
    obtain ⟨q, hq, hd⟩ := hnSq
    have hqn : q ∣ n := dvd_trans (dvd_mul_right q q) hd
    have hqz := hr.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hr.1.ne'⟩)
    have hqT := (Nat.cast_le.mpr (Nat.le_of_dvd hr.1 hqn)).trans hnT
    exact mem_biUnion.mpr ⟨q, mem_Icc.mpr ⟨Nat.ceil_le.mpr hqz, (Nat.le_floor_iff hT).mpr hqT⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.1, (Nat.le_floor_iff hT).mpr hnT⟩, by simpa [pow_two]⟩⟩
  have hceil : 2 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  have hsum : (∑ q ∈ P, ((q : ℝ) ^ 2)⁻¹) ≤ 2 / z := by
    by_cases h : ⌈z⌉₊ ≤ ⌊T⌋₊
    · have hinv := inverse_square_tail _ _ hceil h
      have hle : (((⌈z⌉₊ : ℕ) : ℝ) - 1)⁻¹ ≤ (z / 2)⁻¹ := by
        apply inv_anti₀ (by linarith)
        linarith only [Nat.le_ceil z, hz]
      have he : (z / 2)⁻¹ = 2 / z := by ring
      rw [← he]
      exact hinv.trans ((sub_le_self _ (by positivity)).trans hle)
    · rw [show P = ∅ from Icc_eq_empty_of_lt (lt_of_not_ge h), sum_empty]
      positivity
  calc
    _ ≤ ((∑ q ∈ P, (B q).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ q ∈ P, T * ((q : ℝ) ^ 2)⁻¹ := by
      push_cast
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < q := by have := (mem_Icc.mp hq).1; omega
      change (((Icc 1 ⌊T⌋₊).filter fun n => q ^ 2 ∣ n).card : ℝ) ≤ _
      rw [ModelMajor.card_filter_dvd_Icc _ _ (pow_pos hq0 _)]
      rw [← div_eq_mul_inv, ← Nat.cast_pow]
      exact (Nat.cast_div_le.trans
        (div_le_div_of_nonneg_right (Nat.floor_le hT) (by positivity)))
    _ ≤ 2 * T / z := by
      rw [← mul_sum]
      calc
        _ ≤ T * (2 / z) := mul_le_mul_of_nonneg_left hsum hT
        _ = _ := by ring

/-- Repeated primes account for at most the usual reciprocal-square tail. -/
lemma logWeight_sub_distinctWeight {z T : ℝ} (hz : 2 ≤ z) (hT : z ≤ T) (j : ℕ) :
    |logWeight z T j - distinctWeight z T j| ≤ Real.log T * (2 * T / z) := by
  have hT₀ : 0 ≤ T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hbounds (n : ℕ) (hn : n ∈ layerSet z T j) :
      0 ≤ Real.log n - ∑ q ∈ n.primeFactors, Real.log q ∧
      Real.log n - ∑ q ∈ n.primeFactors, Real.log q ≤
        if ¬ Squarefree n then Real.log T else 0 := by
    obtain ⟨hr, hnT, _⟩ := (mem_layerSet hT₀).mp hn
    have hnprod : 0 < ∏ q ∈ n.primeFactors, q :=
      prod_pos fun q hq => (Nat.mem_primeFactors.mp hq).1.pos
    constructor
    · rw [sum_distinct_log, sub_nonneg]
      exact Real.log_le_log (Nat.cast_pos.mpr hnprod)
        (Nat.cast_le.mpr (Nat.le_of_dvd hr.1 (Nat.prod_primeFactors_dvd n)))
    · by_cases hsq : Squarefree n
      · rw [sum_distinct_log, Nat.prod_primeFactors_of_squarefree hsq, sub_self, if_neg (not_not.mpr hsq)]
      · rw [if_pos hsq]
        have hsum : 0 ≤ ∑ q ∈ n.primeFactors, Real.log q :=
          sum_nonneg fun q hq => Real.log_nonneg (Nat.one_le_cast.mpr (Nat.mem_primeFactors.mp hq).1.pos)
        exact (sub_le_self _ hsum).trans (Real.log_le_log (Nat.cast_pos.mpr hr.1) hnT)
  rw [logWeight, distinctWeight, ← sum_sub_distrib, abs_of_nonneg (sum_nonneg fun n hn => (hbounds n hn).1)]
  calc
    _ ≤ ∑ n ∈ layerSet z T j, if ¬ Squarefree n then Real.log T else 0 :=
      sum_le_sum fun n hn => (hbounds n hn).2
    _ ≤ Real.log T * (2 * T / z) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (repeated_card_le hz hT₀ j) hlogT

end
end Goldbach.SieveRange2Rough
