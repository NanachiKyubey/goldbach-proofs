import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven
import Conjectures.Goldbach.PandingEndpointBound

namespace Conjectures.Cuts.Task0a5000bcd105806153d05244_aux

/-!
Adapted from `Conjectures.Goldbach.RoughFifthMass` (linear lower sieve, Bombieri-Vinogradov
packaging, central-prime mass) and `Conjectures.Goldbach.CentralPrimeAlmostPrimeSeven`
(Suzuki lower-sieve amplitude); the Mertens product input is
`Conjectures.Goldbach.PandingEndpointBound`.
-/



open Finset Filter
open GoldbachRoughFifth
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple

 
def sixthPrimes (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun q => q.Prime ∧ q ^ 6 ≤ N ∧ ¬q ∣ N

def primorial6 (N : ℕ) : ℕ := ∏ q ∈ sixthPrimes N, q

noncomputable def sieveDensity6 (N : ℕ) : ℝ :=
  ∏ q ∈ sixthPrimes N, (1 - 1 / ((q : ℝ) - 1))

def hits6 (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧
    N < (N - p).minFac ^ 6

lemma primorial6_squarefree (N : ℕ) : Squarefree (primorial6 N) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hpq)
  · intro p hp
    exact (mem_filter.mp hp).2.1.squarefree

lemma primorial6_coprime (N : ℕ) : (primorial6 N).Coprime N := by
  rw [primorial6, Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨_, _, _, hnd⟩ := mem_filter.mp hq
  exact (mem_filter.mp hq).2.1.coprime_iff_not_dvd.mpr hnd

lemma primorial6_factors (N : ℕ) : (primorial6 N).primeFactors = sixthPrimes N := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    obtain ⟨p, hmem, hdiv⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hmem).2.1).mp hdiv
    simpa [heq] using hmem
  · intro hq
    exact ⟨(mem_filter.mp hq).2.1, Finset.dvd_prod_of_mem _ hq,
      (primorial6_squarefree N).ne_zero⟩

lemma small_prime_not_dvd_target6 {N p q : ℕ} (hp : p ∈ centralPrimes N)
    (hq : q.Prime) (hsmall : q ^ 6 ≤ N) (hd : q ∣ N - p) : ¬q ∣ N := by
  obtain ⟨hpN, hpprime, hlo, _⟩ := mem_filter.mp hp
  have hle := (mem_range.mp hpN).le
  intro hqN
  have hpdiv : q ∣ p := by simpa [Nat.sub_sub_self hle] using Nat.dvd_sub hqN hd
  have heq := (Nat.prime_dvd_prime_iff_eq hq hpprime).mp hpdiv
  subst q
  have hp2 := hpprime.two_le
  have h5 : 3 ≤ p ^ 5 := by
    have h := Nat.pow_le_pow_left hp2 5
    norm_num at h
    omega
  have hcontra := Nat.mul_le_mul_right p h5
  rw [pow_succ] at hsmall
  omega

lemma hits6_eq_coprime (N : ℕ) (hN : 6 ≤ N) :
    hits6 N = (centralPrimes N).filter (fun p => (N - p).Coprime (primorial6 N)) := by
  classical
  ext p
  simp only [hits6, centralPrimes, mem_filter, mem_range]
  constructor
  · rintro ⟨hpN, hp, hlo, hhi, hgt, hrough⟩
    refine ⟨⟨hpN, hp, hlo, hhi⟩, ?_⟩
    rw [primorial6, Nat.coprime_prod_right_iff]
    intro q hq
    obtain ⟨_, hqprime, hsmall, _⟩ := mem_filter.mp hq
    rw [Nat.coprime_comm, hqprime.coprime_iff_not_dvd]
    intro hd
    exact (not_le.mpr hrough) ((Nat.pow_le_pow_left
      (Nat.minFac_le_of_dvd hqprime.two_le hd) 6).trans hsmall)
  · rintro ⟨⟨hpN, hp, hlo, hhi⟩, hc⟩
    have hgt : 1 < N - p := by omega
    refine ⟨hpN, hp, hlo, hhi, hgt, ?_⟩
    by_contra! hsmall
    let q := (N - p).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ N - p := Nat.minFac_dvd _
    have hpC : p ∈ centralPrimes N := mem_filter.mpr ⟨mem_range.mpr hpN, hp, hlo, hhi⟩
    have hqN : q ≤ N := (Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le ..)
    have hmem : q ∈ sixthPrimes N := mem_filter.mpr
      ⟨mem_range.mpr (by omega), hq, hsmall, small_prime_not_dvd_target6 hpC hq hsmall hd⟩
    rw [primorial6, Nat.coprime_prod_right_iff] at hc
    exact hq.coprime_iff_not_dvd.mp (hc q hmem).symm hd

private lemma reflect_injective6 (N : ℕ) :
    Set.InjOn (fun p => N - p) (centralPrimes N) := by
  intro p hp q hq heq
  have hp' := mem_range.mp (mem_filter.mp hp).1
  have hq' := mem_range.mp (mem_filter.mp hq).1
  change N - p = N - q at heq
  omega

noncomputable def sixthSieve (N : ℕ) (he : Even N) : BoundingSieve where
  support := (centralPrimes N).image (fun p => N - p)
  prodPrimes := primorial6 N
  prodPrimes_squarefree := primorial6_squarefree N
  weights m := Real.log ((N - m : ℕ) : ℝ)
  weights_nonneg m := Real.log_natCast_nonneg _
  totalMass := (((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)
  nu := progressionDensity
  nu_mult := progressionDensity_mult
  nu_pos_of_prime p hp _ := by
    rw [progressionDensity_prime hp]
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    positivity
  nu_lt_one_of_prime p hp hd := by
    have hm : p ∈ sixthPrimes N := by
      rw [← primorial6_factors]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, (primorial6_squarefree _).ne_zero⟩
    have hne : p ≠ 2 := fun e => (mem_filter.mp hm).2.2.2 (e ▸ even_iff_two_dvd.mp he)
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    rw [progressionDensity_prime hp]
    exact (div_lt_one (by linarith)).mpr (by linarith)

theorem sixthSieve_multSum (N d : ℕ) (he : Even N) :
    (sixthSieve N he).multSum d = mass (fun p => Real.log (p : ℝ)) (progression N d) := by
  change (∑ m ∈ (centralPrimes N).image (fun p => N - p),
    if d ∣ m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective6 N)]
  unfold mass progression
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN := (mem_range.mp (mem_filter.mp hp).1).le
  have hmod : p % d = N % d ↔ d ∣ N - p := Nat.modEq_iff_dvd' hpN
  simp only [Nat.sub_sub_self hpN, hmod]

theorem sixthSieve_siftedSum (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (sixthSieve N he).siftedSum = mass (fun p => Real.log (p : ℝ)) (hits6 N) := by
  change (∑ m ∈ (centralPrimes N).image (fun p => N - p),
    if (primorial6 N).Coprime m then Real.log ((N - m : ℕ) : ℝ) else 0) = _
  rw [Finset.sum_image (reflect_injective6 N), hits6_eq_coprime N hN]
  unfold mass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hpN := (mem_range.mp (mem_filter.mp hp).1).le
  rw [Nat.sub_sub_self hpN]
  exact ite_congr (propext Nat.coprime_comm) (fun _ => rfl) (fun _ => rfl)

theorem sixthSieve_rem_bv {N : ℕ} (hN : 6 ≤ N) (he : Even N) (d : ℕ) :
    (sixthSieve N he).rem d =
      bvAPMass bvPrimeWeight (N / 3) ((2 * N - 1) / 3) d N -
        ((((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)) / d.totient := by
  rw [BoundingSieve.rem, sixthSieve_multSum, ← bvAPMass_central_eq N d hN]
  congr 1
  · unfold mass progression centralPrimes bvPrimeWeight
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hprime : p.Prime <;> by_cases hl : N < 3 * p <;> by_cases hr : 3 * p < 2 * N <;>
      by_cases hmod : p % d = N % d <;> simp [hprime, hl, hr, hmod]
  · change ((d.totient : ℝ))⁻¹ * ((((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)) = _ / _
    rw [div_eq_mul_inv, mul_comm]

theorem short_interval_product_input6 :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ N : ℕ, ∀ he : Even N,
      HasDimensionOneLocalProductBound (sixthSieve N he) K := by
  obtain ⟨J, hJ, hbound⟩ := RoughFifthLocalProduct.exists_goldbach_inverse_interval_bound
  refine ⟨max 2 J, le_max_left .., ?_⟩
  intro N he a b ha hab
  let B := (primorial6 N).primeFactors.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b)
  have hprime (q) (hq : q ∈ B) : q.Prime ∧ 2 < q := by
    have hm := (mem_filter.mp hq).1
    rw [primorial6_factors] at hm
    obtain ⟨_, hp, _, hnd⟩ := mem_filter.mp hm
    have hne : q ≠ 2 := fun e => hnd (e ▸ even_iff_two_dvd.mp he)
    exact ⟨hp, by have := hp.two_le; omega⟩
  change (∏ p ∈ B, (1 - progressionDensity p)⁻¹) ≤ _
  calc
    _ = ∏ p ∈ B, (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
      apply prod_congr rfl
      intro p hp
      rw [progressionDensity_prime (hprime p hp).1]
    _ ≤ Real.log b / Real.log a * (1 + J / Real.log a) :=
      hbound B hprime a b ha hab (fun _ hq => (mem_filter.mp hq).2)
    _ ≤ _ := by
      have hla : 0 < Real.log a := Real.log_pos (by linarith)
      have hlb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
      gcongr
      exact le_max_right _ _

theorem local_sieve_table6 (N : ℕ) (he : Even N) (D z : ℕ)
    (hcut : ∀ p ∈ (primorial6 N).primeFactors, p < z) :
    suzukiVProduct (sixthSieve N he) (z : ℝ) = sieveDensity6 N ∧
    (sixthSieve N he).mainSum (lowerRosserWeight (primorial6 N) D) =
      lowerRosserSetDensitySum (sixthSieve N he).nu D
        (suzukiSupportedBelow (sixthSieve N he) z) := by
  constructor
  · change (∏ p ∈ (primorial6 N).primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
        (1 - progressionDensity p)) = _
    rw [Finset.filter_eq_self.mpr (fun p hp => by exact_mod_cast hcut p hp), primorial6_factors]
    exact prod_congr rfl (fun p hp => by rw [progressionDensity_prime (mem_filter.mp hp).2.1])
  · have hcar : suzukiSupportedBelow (sixthSieve N he) z = (primorial6 N).primeFactors :=
      Finset.filter_eq_self.mpr hcut
    rw [hcar]
    exact mainSum_lowerRosserWeight_eq_setDensitySum (sixthSieve N he) D

theorem finite_lower_for_central6 (N : ℕ) (hN : 6 ≤ N) (he : Even N) (D : ℕ)
    (hD : ∀ p ∈ (primorial6 N).primeFactors, p < D)
    {k : ℝ} (hmain : k * sieveDensity6 N ≤
        (sixthSieve N he).mainSum (lowerRosserWeight (primorial6 N) D)) :
    k * (sixthSieve N he).totalMass * sieveDensity6 N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial6 N), |(sixthSieve N he).rem d|) ≤
      (sixthSieve N he).siftedSum := by
  let S := sixthSieve N he
  let P := primorial6 N
  let w := lowerRosserWeight P D
  have hcert := lowerRosserWeight_certificate (primorial6_squarefree N)
    (primorial6_squarefree N).ne_zero hD
  have hfinite := mainSum_sub_lowerErrSum_le_siftedSum (S := S) D w hcert
    (lowerRosserWeight_hasLowerLevelSupport P D)
  have hsub : P.divisors.filter (fun d => d < D) ⊆ (Icc 1 D).filter (fun d => d ∣ P) := by
    intro d hd
    obtain ⟨hdv, hlt⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdv, hlt.le⟩,
      Nat.dvd_of_mem_divisors hdv⟩
  have herr : lowerErrSum S D w ≤
      ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P), |S.rem d| := by
    calc
      _ ≤ ∑ d ∈ P.divisors.filter (fun d => d < D), |S.rem d| :=
        sum_le_sum fun d _ => mul_le_of_le_one_left (abs_nonneg _) (abs_lowerRosserWeight_le_one P D d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  have hmass : 0 ≤ S.totalMass := by
    change 0 ≤ (((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast (show N / 3 ≤ (2 * N - 1) / 3 by omega))
  have hlow := mul_le_mul_of_nonneg_left hmain hmass
  exact (sub_le_sub (by simpa only [mul_left_comm k, mul_assoc] using hlow) herr).trans hfinite

theorem sixthSieve_siftedSum_le_count (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (sixthSieve N he).siftedSum ≤ ((hits6 N).card : ℝ) * Real.log N := by
  rw [sixthSieve_siftedSum N hN he]
  calc
    _ ≤ ∑ _p ∈ hits6 N, Real.log N := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr, hprime, _⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hprime.pos)
        (by exact_mod_cast (mem_range.mp hr).le)
    _ = _ := by simp

theorem totalMass_lower (N : ℕ) (hN : 6 ≤ N) (he : Even N) :
    (N : ℝ) / 3 - 1 ≤ (sixthSieve N he).totalMass := by
  change (N : ℝ) / 3 - 1 ≤ (((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)
  have h1 : 2 * N - 1 ≤ 3 * ((2 * N - 1) / 3) + 2 := by omega
  have h1' : ((2 * N - 1 : ℕ) : ℝ) ≤ 3 * (((2 * N - 1) / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
  have h2 : 3 * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by omega : 3 * (N / 3) ≤ N)
  have h3 : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast
    ring
  linarith



 
lemma eventually_cut_facts :
    ∀ᶠ N : ℕ in atTop,
      (∀ q ∈ (primorial6 N).primeFactors,
        q < ⌈(((⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊ : ℕ) : ℝ) ^
          (1 / (2993 / 1000 : ℝ)))⌉₊) ∧
      (∀ q ∈ (primorial6 N).primeFactors, q < ⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊) ∧
      2 ≤ ⌈(((⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊ : ℕ) : ℝ) ^
          (1 / (2993 / 1000 : ℝ)))⌉₊ := by
  have he : (0 : ℝ) < 499 / 1000 / (2993 / 1000) - 1 / 6 := by norm_num
  have he2 : (0 : ℝ) < 499 / 1000 - 1 / 6 := by norm_num
  have h1 : ∀ᶠ N : ℕ in atTop,
      (3 : ℝ) ≤ (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) - 1 / 6 : ℝ)) := by
    have hℝ : ∀ᶠ x : ℝ in atTop,
        (3 : ℝ) ≤ x ^ ((499 / 1000 / (2993 / 1000) - 1 / 6 : ℝ)) :=
      (tendsto_rpow_atTop he).eventually_ge_atTop 3
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hℝ
  have h2 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (N : ℝ) ^ ((499 / 1000 - 1 / 6 : ℝ)) := by
    have hℝ : ∀ᶠ x : ℝ in atTop, (4 : ℝ) ≤ x ^ ((499 / 1000 - 1 / 6 : ℝ)) :=
      (tendsto_rpow_atTop he2).eventually_ge_atTop 4
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hℝ
  filter_upwards [h1, h2, eventually_ge_atTop (64 : ℕ)] with N hA hB hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h16pos : (0 : ℝ) < (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have h16 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hsplit : (N : ℝ) ^ (499 / 1000 : ℝ) =
      (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ ((499 / 1000 - 1 / 6 : ℝ)) := by
    have h := Real.rpow_add hNpos (1 / 6 : ℝ) ((499 / 1000 - 1 / 6 : ℝ))
    rw [show (1 / 6 : ℝ) + (499 / 1000 - 1 / 6) = 499 / 1000 by ring] at h
    exact h
  have hsplit2 : (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) : ℝ)) =
      (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) - 1 / 6 : ℝ)) := by
    have h := Real.rpow_add hNpos (1 / 6 : ℝ) ((499 / 1000 / (2993 / 1000) - 1 / 6 : ℝ))
    rw [show (1 / 6 : ℝ) + (499 / 1000 / (2993 / 1000) - 1 / 6) =
      499 / 1000 / (2993 / 1000) by ring] at h
    exact h
  have hN499 : (4 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) := by
    rw [hsplit]
    calc (4 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) ^ (1 / 6 : ℝ) * 4 := by ring
      _ ≤ (N : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) ^ ((499 / 1000 - 1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_left hB h16pos.le
  set D : ℕ := ⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊
  have hDlo : (N : ℝ) ^ (499 / 1000 : ℝ) - 1 < (D : ℝ) := by
    have h := Nat.lt_floor_add_one ((N : ℝ) ^ (499 / 1000 : ℝ))
    have h' : (N : ℝ) ^ (499 / 1000 : ℝ) < (D : ℝ) + 1 := by exact_mod_cast h
    linarith
  have hDhalf : (N : ℝ) ^ (499 / 1000 : ℝ) / 2 ≤ (D : ℝ) := by
    have h2' : (2 : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) := by nlinarith
    linarith
  have hzlo : (N : ℝ) ^ (1 / 6 : ℝ) < (D : ℝ) ^ (1 / (2993 / 1000 : ℝ)) := by
    have hrw : ((N : ℝ) ^ (499 / 1000 : ℝ) / 2) ^ (1 / (2993 / 1000 : ℝ)) =
        (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) : ℝ)) *
          (2 : ℝ) ^ (-(1 / (2993 / 1000 : ℝ))) := by
      have hm := Real.rpow_mul hNpos.le (499 / 1000 : ℝ) (1 / (2993 / 1000 : ℝ))
      have hm' : (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) : ℝ)) =
          ((N : ℝ) ^ (499 / 1000 : ℝ)) ^ (1 / (2993 / 1000 : ℝ)) := by
        rw [← hm]
        norm_num
      rw [show (499 / 1000 : ℝ) * (1 / (2993 / 1000)) =
        499 / 1000 / (2993 / 1000) by ring] at hm
      rw [Real.div_rpow (by positivity) (by norm_num), hm', div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num)]
    have hpow : (N : ℝ) ^ (1 / 6 : ℝ) * 3 ≤
        (N : ℝ) ^ ((499 / 1000 / (2993 / 1000) : ℝ)) := by
      rw [hsplit2]; nlinarith
    have h2pow : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(1 / (2993 / 1000 : ℝ))) := by
      have hle : (-1 : ℝ) ≤ -(1 / (2993 / 1000 : ℝ)) := by norm_num
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle
      rw [Real.rpow_neg_one] at this
      simpa [one_div] using this
    have hmono := Real.rpow_le_rpow (by positivity) hDhalf
      (by norm_num : (0 : ℝ) ≤ 1 / (2993 / 1000))
    rw [hrw] at hmono
    nlinarith
  have hzD : (D : ℝ) ^ (1 / (2993 / 1000 : ℝ)) ≤
      ((⌈((D : ℝ) ^ (1 / (2993 / 1000 : ℝ)))⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hqle : ∀ q ∈ (primorial6 N).primeFactors, (q : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    intro q hq
    rw [primorial6_factors] at hq
    obtain ⟨_, _, hq6, _⟩ := mem_filter.mp hq
    have hqR : (q : ℝ) ^ 6 ≤ (N : ℝ) := by exact_mod_cast hq6
    have h1' : ((q : ℝ) ^ 6) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hqR (by norm_num)
    rwa [← Real.rpow_natCast (q : ℝ) 6, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h1'
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    have h := hqle q hq
    have : (q : ℝ) < ((⌈((D : ℝ) ^ (1 / (2993 / 1000 : ℝ)))⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  · intro q hq
    have h := hqle q hq
    have : (q : ℝ) < (D : ℝ) := by
      have h4 := hN499
      linarith
    exact_mod_cast this
  · have h2' : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
      have h64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
      have hp6 : (2 : ℝ) ^ 6 ≤ (N : ℝ) := by norm_num; linarith
      have hb := Real.rpow_le_rpow (by norm_num) hp6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rwa [← Real.rpow_natCast (2 : ℝ) 6, ← Real.rpow_mul (by norm_num),
        show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at hb
    have : (2 : ℝ) ≤ ((⌈((D : ℝ) ^ (1 / (2993 / 1000 : ℝ)))⌉₊ : ℕ) : ℝ) := by linarith
    exact_mod_cast this




open Filter
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers


theorem lower_density_at_s {K : ℝ} (hK : 2 ≤ K) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ S : BoundingSieve, HasDimensionOneLocalProductBound S K →
      2 ≤ ⌈(D : ℝ) ^ (1 / (2993 / 1000 : ℝ))⌉₊ →
      let z := ⌈(D : ℝ) ^ (1 / (2993 / 1000 : ℝ))⌉₊
      (suzukiContinuousLowerFactor (2993 / 1000 : ℝ) - ρ) *
          suzukiVProduct S (z : ℝ) ≤
        LinearSieve.lowerRosserSetDensitySum S.nu D (suzukiSupportedBelow S z) := by
  let s : ℝ := 2993 / 1000
  have hs : 0 < s := by norm_num [s]
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by
    constructor <;> norm_num
  obtain ⟨C₁, _, h⟩ :=
    exists_lowerRosserDensity_continuousLowerFactor_of_suzuki_literal_allDepth_uniform_in_S_of_source
      jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, C, _, _, hC, h⟩ := h C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  obtain ⟨DE, hE⟩ := eventually_atTop.1 (eventually_all_depth_suzuki_error_half
    (H := jr1965Section13HatLayers) (C := C) (K := K) (s := s)
    jr1965Section13HatSourceContract.toSection13HatContract (by linarith) hs ρ hρ)
  refine ⟨max 2 (max ⌈Dσ⌉₊ ⌈DE⌉₊), ?_⟩
  intro D hD S hlocal hz
  have hD₂ : 2 ≤ D := (le_max_left _ _).trans hD
  have hDσ : Dσ ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hD))
  have hDE : DE ≤ (D : ℝ) :=
    Nat.ceil_le.mp ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let depth := 2 * ((suzukiSupportedBelow S z).card + 1)
  have herror := (hE (D : ℝ) hDE depth).2
  have hmain := h S K hK hlocal D hD₂ s (by norm_num [s]) (hσ (D : ℝ) hDσ) hz
  have hprod := (suzukiVProduct_pos S (z : ℝ)).le
  change suzukiVProduct S (z : ℝ) * (suzukiContinuousLowerFactor s - _) ≤ _ at hmain
  change (suzukiContinuousLowerFactor s - ρ) * suzukiVProduct S (z : ℝ) ≤ _
  rw [mul_comm (suzukiContinuousLowerFactor s - ρ)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hprod) hmain
  dsimp only [depth, z] at herror
  linarith only [herror]

theorem lower_factor_at_s :
    suzukiContinuousLowerFactor (2993 / 1000 : ℝ) =
      2 * Real.exp Real.eulerMascheroniConstant *
        Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000 : ℝ) := by
  unfold suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num) (by norm_num),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num) (by norm_num),
    suzukiLowerSieveAmplitude_eq_two_mul_exp_eulerMascheroni_of_sourceContract
      jr1965Section13HatSourceContract]







 


open Finset Filter OAI.LargePrimeGaps GoldbachRoughFifth

private theorem roughBV_cutoff_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ N : ℕ, N ≤ 4*x →
      (N : ℝ)^(499/1000 : ℝ) ≤ (x : ℝ)^(4995/10000 : ℝ) := by
  have h := ((tendsto_rpow_atTop (show 0 < (1/2000 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop ((4 : ℝ)^(499/1000 : ℝ))
  filter_upwards [h, eventually_ge_atTop 1] with x hx hx1
  intro N hN
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  change (4 : ℝ)^((499:ℝ)/1000) ≤ (x : ℝ)^(1/2000 : ℝ) at hx
  calc
    (N : ℝ)^(499/1000 : ℝ) ≤ (4*(x : ℝ))^(499/1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
    _ = (4 : ℝ)^(499/1000 : ℝ) * (x : ℝ)^(499/1000 : ℝ) :=
      Real.mul_rpow (by norm_num) hxpos.le
    _ ≤ (x : ℝ)^(1/2000 : ℝ) * (x : ℝ)^(499/1000 : ℝ) := by gcongr
    _ = (x : ℝ)^(4995/10000 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num

private theorem roughBV_log_compare {x N : ℕ} (hx : 4 ≤ x) (hN : N ≤ 4*x) (hNgt : 1 < N)
    (A : ℝ) (hA : 0 < A) :
    (Real.log (x : ℝ))^(-A) ≤ 2^A * (Real.log N)^(-A) := by
  have hx4 : 4 ≤ (x : ℝ) := by exact_mod_cast hx
  have hNx : (N : ℝ) ≤ 4*(x : ℝ) := by exact_mod_cast hN
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hxpos : (1 : ℝ) < x := by linarith
  have hlogx := Real.log_pos hxpos
  have hlogN := Real.log_pos hNpos
  have hlogs : Real.log (N : ℝ) ≤ 2*Real.log x := by
    have : (N : ℝ) ≤ (x : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx4) (by linarith : (0:ℝ) ≤ x)]
    exact (Real.log_le_log (by positivity) this).trans_eq (by rw [Real.log_pow]; norm_num)
  rw [Real.rpow_neg hlogx.le, Real.rpow_neg hlogN.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlogN _)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hlogx A)]
  exact (Real.rpow_le_rpow hlogN.le hlogs hA.le).trans_eq (Real.mul_rpow (by norm_num) hlogx.le)

private theorem roughBV_prefix_bound {x N D P : ℕ} (hcop : N.Coprime P)
    (hD : (D : ℝ) ≤ (x : ℝ)^(4995/10000 : ℝ)) :
    (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ P),
      |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - ((x : ℝ)/d.totient)|) ≤
    ∑ d ∈ Icc 1 ⌊(x : ℝ)^(4995/10000 : ℝ)⌋₊, (endpointError x d : ℝ) := by
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  calc
    _ ≤ ∑ d ∈ G, (endpointError x d : ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hi, hdP⟩ := mem_filter.mp hd
      have hdpos : 0 < d := (mem_Icc.mp hi).1
      have hmod : (N % d).Coprime d := by
        have hc := hcop.coprime_dvd_right hdP
        unfold Nat.Coprime at *
        rwa [← Nat.gcd_rec, Nat.gcd_comm]
      exact endpointClassError_le x (Nat.mod_lt N hdpos) hmod
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact (filter_subset _ _).trans
          (Icc_subset_Icc_right ((Nat.le_floor_iff (by positivity)).mpr hD))
      · exact fun d _ _ => (endpointError x d).coe_nonneg

private theorem eventually_bvPrimePower_cost_high (A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : ℕ, (D : ℝ) ≤ (N : ℝ)^(499/1000 : ℝ) →
      (D : ℝ) * (Chebyshev.psi N - Chebyshev.theta N) ≤ ε * N / (Real.log N)^A := by
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (A + 1) (show 0 < (1/10000 : ℝ) by norm_num)).bound
      (show 0 < ε / 2 by positivity))
  filter_upwards [hg, eventually_ge_atTop 2] with N hN htwo
  intro D hD
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hgt : 1 < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog := Real.log_pos hgt
  have hLA := Real.rpow_pos_of_pos hlog A
  change ‖Real.log (N : ℝ) ^ (A+1)‖ ≤ ε/2 * ‖(N : ℝ) ^ (1/10000 : ℝ)‖ at hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hpos _)] at hN
  apply (le_div_iff₀ hLA).mpr
  have hsum : (499/1000 : ℝ) + 1/2 + 1/10000 ≤ 1 := by norm_num
  calc
    _ ≤ ((N : ℝ)^(499/1000 : ℝ)) * (2 * Real.sqrt N * Real.log N) * (Real.log N)^A := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hD (Chebyshev.psi_sub_theta_le hgt.le)
        (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Real.rpow_nonneg hpos.le _)) hLA.le
    _ = (2 * ((N : ℝ)^(499/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * (Real.log N)^(A+1) := by
      rw [Real.rpow_add hlog, Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    _ ≤ (2 * ((N : ℝ)^(499/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ))) * ((ε/2)*(N : ℝ)^(1/10000 : ℝ)) := by
      gcongr
    _ = ε * (((N : ℝ)^(499/1000 : ℝ) * (N : ℝ)^(1/2 : ℝ)) * (N : ℝ)^(1/10000 : ℝ)) := by ring
    _ = ε * (N : ℝ)^((499/1000 : ℝ) + 1/2 + 1/10000) := by
      rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    _ ≤ ε * (N : ℝ)^(1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hgt.le hsum) hε.le
    _ = ε * N := by rw [Real.rpow_one]

theorem central_prime_distribution_high (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ D P : ℕ,
      (D : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) → N.Coprime P →
      let u := (2*N-1)/3
      let l := N/3
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => d ∣ P),
        |bvAPMass bvPrimeWeight l u d N - ((u : ℝ) - l) / d.totient|) ≤
          C * N / (Real.log N) ^ A := by
  obtain ⟨M, hM, hBV⟩ := roughFifthBVSubHalf (4995/10000) A (by norm_num) hA
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hBV
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hev.and roughBV_cutoff_eventually)
  refine ⟨2*M*2^A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3*T + 20), eventually_bvPrimePower_cost_high A 1 zero_lt_one]
    with N hNL hcost
  intro D P hD hcop
  dsimp only
  let l := N/3
  let u := (2*N-1)/3
  let G := (Icc 1 D).filter (fun d => d ∣ P)
  let b := fun (x d : ℕ) => |bvAPMass ArithmeticFunction.vonMangoldt 0 x d N - (x:ℝ)/d.totient|
  have hlu : l ≤ u := by dsimp [l, u]; omega
  have huN : u ≤ N := by dsimp [u]; omega
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlNp := Real.log_pos hNpos
  have hend (x : ℕ) (hTx : T ≤ x) (h4x : 4 ≤ x) (hNx : N ≤ 4*x) (hxN : x ≤ N) :
      (∑ d ∈ G, b x d) ≤ M*(N:ℝ)*(2^A * (Real.log N)^(-A)) := by
    obtain ⟨hb, hc⟩ := hT x hTx
    apply (roughBV_prefix_bound hcop (hD.trans (hc N hNx))).trans
    apply hb.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hM.le)
      (roughBV_log_compare h4x hNx (by omega) A hA) (Real.rpow_nonneg
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) _) (by positivity)
  have hl := hend l (by dsimp [l]; omega) (by dsimp [l]; omega)
    (by dsimp [l]; omega) (hlu.trans huN)
  have hu := hend u (by dsimp [u]; omega) (by dsimp [u]; omega)
    (by dsimp [u]; omega) huN
  have hpp : ((G.card : ℝ) * (Chebyshev.psi N - Chebyshev.theta N)) ≤
      (1:ℝ)*N/(Real.log N)^A := by
    apply le_trans _ (hcost D hD)
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Chebyshev.theta_le_psi _))
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq
      (by simp [Nat.card_Icc] : (Icc 1 D).card = D) : G.card ≤ D)
  have hs := sum_le_sum (s := G) (fun d _ => bvAPMass_prime_error_from_prefix hlu huN d N
    (fun x => (x : ℝ)/d.totient))
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sub_div] at hs
  change (∑ d ∈ G, |bvAPMass bvPrimeWeight l u d N - ((u:ℝ)-l)/d.totient|) ≤ _
  refine hs.trans ((add_le_add (add_le_add hu hl) hpp).trans_eq ?_)
  rw [Real.rpow_neg hlNp.le]
  ring





open Real

private noncomputable def fConst : ℝ :=
  2 * Real.exp Real.eulerMascheroniConstant * Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000)

private noncomputable def cConst (C2 : ℝ) : ℝ :=
  12 * C2 * Real.exp (-Real.eulerMascheroniConstant)

private lemma ell_bounds :
    (0.6896 : ℝ) ≤ Real.log ((2993 / 1000 : ℝ) - 1) ∧
      Real.log ((2993 / 1000 : ℝ) - 1) ≤ 0.6932 := by
  have hsplit : ((2993 / 1000 : ℝ) - 1) = (1993 / 2000 : ℝ) * 2 := by norm_num
  have hpos : (0 : ℝ) < 1993 / 2000 := by norm_num
  have hlog : Real.log ((2993 / 1000 : ℝ) - 1) =
      Real.log (1993 / 2000 : ℝ) + Real.log 2 := by
    rw [hsplit, Real.log_mul hpos.ne' (by norm_num)]
  have hlo : (-(7 / 1993 : ℝ)) ≤ Real.log (1993 / 2000 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2000 / 1993)
    have hinv : Real.log (1993 / 2000 : ℝ) = -Real.log (2000 / 1993 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    have : (2000 / 1993 : ℝ) - 1 = 7 / 1993 := by norm_num
    linarith
  have hhi : Real.log (1993 / 2000 : ℝ) ≤ 0 := Real.log_nonpos hpos.le (by norm_num)
  constructor
  · rw [hlog]; linarith [Real.log_two_gt_d9]
  · rw [hlog]; linarith [Real.log_two_lt_d9]

private lemma exp_bounds :
    1 ≤ Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant ≤ 2 ∧
      (1 / 2 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by
  have hγlo : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := one_half_lt_eulerMascheroniConstant
  have hγhi : Real.eulerMascheroniConstant < 2 / 3 := eulerMascheroniConstant_lt_two_thirds
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hElo : 1 ≤ Real.exp Real.eulerMascheroniConstant := Real.one_le_exp (by linarith)
  have hEhi : Real.exp Real.eulerMascheroniConstant ≤ 2 := by
    calc Real.exp Real.eulerMascheroniConstant
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (hγhi.le.trans hlog2)
      _ = 2 := Real.exp_log (by norm_num)
  have hinv : Real.exp (-Real.eulerMascheroniConstant) =
      (Real.exp Real.eulerMascheroniConstant)⁻¹ := Real.exp_neg _
  have hEpos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  refine ⟨hElo, hEhi, ?_, ?_⟩
  · rw [hinv]
    have : (1 / 2 : ℝ) ≤ (Real.exp Real.eulerMascheroniConstant)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hEpos]; linarith
    exact this
  · rw [hinv]
    exact inv_le_one_of_one_le₀ hElo

theorem numeric_key {C2 : ℝ} (hC2 : (0.658 : ℝ) ≤ C2) (hC2le : C2 ≤ 1) :
    (6 / 5 : ℝ) + 1 / 200 ≤ (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) / 3 := by
  obtain ⟨hℓlo, hℓhi⟩ := ell_bounds
  obtain ⟨hElo, hEhi, hEinvlo, hEinvhi⟩ := exp_bounds
  have hEpos : 0 < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  have hC2pos : 0 ≤ C2 := by linarith
  have hEE : Real.exp Real.eulerMascheroniConstant *
      Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [Real.exp_neg]; exact mul_inv_cancel₀ hEpos.ne'
  have hmain : 2 * Real.exp Real.eulerMascheroniConstant *
      Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) *
      (12 * C2 * Real.exp (-Real.eulerMascheroniConstant)) =
      24 * C2 * Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) := by
    have h1 : 2 * Real.exp Real.eulerMascheroniConstant *
        Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) *
        (12 * C2 * Real.exp (-Real.eulerMascheroniConstant)) =
        24 * C2 * Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) *
          (Real.exp Real.eulerMascheroniConstant *
            Real.exp (-Real.eulerMascheroniConstant)) := by ring
    rw [h1, hEE, mul_one]
  have hexp : (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) =
      24 * C2 * Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) -
        12 * C2 * (1 / 10000) * Real.exp (-Real.eulerMascheroniConstant) -
        2 * (1 / 1000) * Real.exp Real.eulerMascheroniConstant *
          Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) +
        (1 / 10000) * (1 / 1000) := by
    have h2 : (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) =
        2 * Real.exp Real.eulerMascheroniConstant *
          Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) *
          (12 * C2 * Real.exp (-Real.eulerMascheroniConstant)) -
        12 * C2 * (1 / 10000) * Real.exp (-Real.eulerMascheroniConstant) -
        2 * (1 / 1000) * Real.exp Real.eulerMascheroniConstant *
          Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) +
        (1 / 10000) * (1 / 1000) := by
      unfold fConst cConst; ring
    rw [h2, hmain]
  have ht1 : (3.63 : ℝ) ≤ 24 * C2 * Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) := by
    have h : (0.658 : ℝ) * 0.6896 ≤ C2 * Real.log ((2993 / 1000 : ℝ) - 1) := by nlinarith
    have h' : (0.658 : ℝ) * 0.6896 * 24 ≤ C2 * Real.log ((2993 / 1000 : ℝ) - 1) * 24 := by
      nlinarith
    have := div_le_div_of_nonneg_right h' (by norm_num : (0 : ℝ) ≤ 2993 / 1000)
    linarith
  have ht2 : 12 * C2 * (1 / 10000) * Real.exp (-Real.eulerMascheroniConstant) ≤ 12 / 10000 := by
    have : C2 * Real.exp (-Real.eulerMascheroniConstant) ≤ 1 := by nlinarith
    nlinarith
  have ht3 : 2 * (1 / 1000) * Real.exp Real.eulerMascheroniConstant *
      Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) ≤ 1 / 1000 := by
    have h : Real.exp Real.eulerMascheroniConstant *
        Real.log ((2993 / 1000 : ℝ) - 1) ≤ 2 * 0.6932 := by nlinarith
    have h' : 2 * (1 / 1000) * Real.exp Real.eulerMascheroniConstant *
        Real.log ((2993 / 1000 : ℝ) - 1) ≤ 2 * (1 / 1000) * (2 * 0.6932) := by nlinarith
    have := div_le_div_of_nonneg_right h' (by norm_num : (0 : ℝ) ≤ 2993 / 1000)
    linarith
  rw [hexp]
  linarith

theorem fConst_pos : 0 ≤ fConst - 1 / 10000 := by
  obtain ⟨hℓlo, _⟩ := ell_bounds
  obtain ⟨hElo, _, _, _⟩ := exp_bounds
  unfold fConst
  have : (0.4 : ℝ) ≤ 2 * Real.exp Real.eulerMascheroniConstant *
      Real.log ((2993 / 1000 : ℝ) - 1) / (2993 / 1000) := by
    have h : (0.4 : ℝ) * (2993 / 1000) ≤ 2 * Real.exp Real.eulerMascheroniConstant *
        Real.log ((2993 / 1000 : ℝ) - 1) := by nlinarith
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2993 / 1000)).mpr h
    linarith
  linarith

theorem cConst_pos {C2 : ℝ} (hC2 : (0.658 : ℝ) ≤ C2) : 0 ≤ cConst C2 - 1 / 1000 := by
  obtain ⟨_, _, hEinvlo, _⟩ := exp_bounds
  unfold cConst
  nlinarith



open Finset Filter
open GoldbachRoughFifth
open MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.SwitchingPrinciple

theorem main_lower {C2 : ℝ} (hC2 : (0.658 : ℝ) ≤ C2) (hC2le : C2 ≤ 1)
    (hMertens : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (cConst C2 - ε) / Real.log (N : ℝ) ≤ sieveDensity6 N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (6 / 5 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((hits6 N).card : ℝ) := by
  obtain ⟨K, hK, hlocal⟩ := short_interval_product_input6
  obtain ⟨D₀, hdensity⟩ := lower_density_at_s hK (1 / 10000) (by norm_num)
  obtain ⟨C, hC, hdist⟩ := central_prime_distribution_high 3 (by norm_num)
  have hnum := numeric_key hC2 hC2le
  have hfpos := fConst_pos
  have hcpos := cConst_pos hC2
  have hcut := eventually_cut_facts
  have hM := hMertens (1 / 1000) (by norm_num)
  have hD₀ : ∀ᶠ N : ℕ in atTop, D₀ ≤ ⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊ := by
    have h := (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 1000)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))))
    exact h.eventually_ge_atTop D₀
  have hlog : ∀ᶠ N : ℕ in atTop, 400 * C ≤ (Real.log (N : ℝ)) ^ 2 := by
    have h := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (Real.sqrt (400 * C) + 1)
    filter_upwards [h] with N hN
    have hN' : Real.sqrt (400 * C) + 1 ≤ Real.log (N : ℝ) := hN
    have hC0 : 0 ≤ 400 * C := by linarith
    have hsq : Real.sqrt (400 * C) ≤ Real.log (N : ℝ) := by linarith
    have hsq2 : (Real.sqrt (400 * C)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (400 * C)]
    rwa [Real.sq_sqrt hC0] at hsq2
  filter_upwards [hcut, hM, hdist, hlog, hD₀, eventually_ge_atTop (2000 : ℕ)]
    with N hcutN hM' hdistN hlogN hD₀N hN
  intro he
  have hMN := hM' he
  have h6 : 6 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set D : ℕ := ⌊(N : ℝ) ^ (499 / 1000 : ℝ)⌋₊ with hDdef
  set z : ℕ := ⌈((D : ℝ) ^ (1 / (2993 / 1000 : ℝ)))⌉₊ with hzdef
  have hcut1 : ∀ q ∈ (primorial6 N).primeFactors, q < z := by
    rw [hzdef, hDdef]; exact hcutN.1
  have hcut2 : ∀ q ∈ (primorial6 N).primeFactors, q < D := by
    rw [hDdef]; exact hcutN.2.1
  have hz2 : 2 ≤ z := by rw [hzdef, hDdef]; exact hcutN.2.2
  have hD₀' : D₀ ≤ D := by rw [hDdef]; exact hD₀N
  have htab := local_sieve_table6 N he D z hcut1
  have hmain : (suzukiContinuousLowerFactor (2993 / 1000 : ℝ) - 1 / 10000) * sieveDensity6 N ≤
      (sixthSieve N he).mainSum (lowerRosserWeight (primorial6 N) D) := by
    rw [htab.2, ← htab.1]
    exact hdensity D hD₀' (sixthSieve N he) (hlocal N he) hz2
  have hlow := finite_lower_for_central6 N h6 he D hcut2 hmain
  have hDle : (D : ℝ) ≤ (N : ℝ) ^ (499 / 1000 : ℝ) := by
    rw [hDdef]; exact Nat.floor_le (by positivity)
  have herr : (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial6 N),
      |(sixthSieve N he).rem d|) ≤ C * N / (Real.log N) ^ 3 := by
    have hsum : (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial6 N),
        |(sixthSieve N he).rem d|) =
        ∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial6 N),
          |bvAPMass bvPrimeWeight (N / 3) ((2 * N - 1) / 3) d N -
            ((((2 * N - 1) / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)) / d.totient| := by
      refine sum_congr rfl fun d hd => ?_
      rw [sixthSieve_rem_bv h6 he d]
    have hexp : (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [hsum, hexp]
    have h := hdistN D (primorial6 N) hDle (primorial6_coprime N).symm
    dsimp only at h
    exact h
  have hcount := sixthSieve_siftedSum_le_count N h6 he
  have hmass := totalMass_lower N h6 he
  have hN2000 : (2000 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (0 : ℝ) ≤ (N : ℝ) / 3 - 1 := by linarith
  have hmass0 : (0 : ℝ) ≤ (sixthSieve N he).totalMass := by linarith
  have hXV : ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) / Real.log (N : ℝ) ≤
      (sixthSieve N he).totalMass * sieveDensity6 N := by
    have h1 : (N : ℝ) / 3 - 1 ≤ (sixthSieve N he).totalMass := hmass
    have h2 : (cConst C2 - 1 / 1000) / Real.log (N : ℝ) ≤ sieveDensity6 N := hMN
    have h3 : (0 : ℝ) ≤ (cConst C2 - 1 / 1000) / Real.log (N : ℝ) :=
      div_nonneg hcpos hlogpos.le
    calc ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) / Real.log (N : ℝ)
        = ((N : ℝ) / 3 - 1) * ((cConst C2 - 1 / 1000) / Real.log (N : ℝ)) := by ring
      _ ≤ (sixthSieve N he).totalMass * sieveDensity6 N := mul_le_mul h1 h2 h3 hmass0
  have hmain'' : (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) /
      Real.log (N : ℝ) ≤ (fConst - 1 / 10000) *
        (sixthSieve N he).totalMass * sieveDensity6 N := by
    calc (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) /
          Real.log (N : ℝ)
        = (fConst - 1 / 10000) *
            (((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) / Real.log (N : ℝ)) := by ring
      _ ≤ (fConst - 1 / 10000) * ((sixthSieve N he).totalMass * sieveDensity6 N) :=
          mul_le_mul_of_nonneg_left hXV hfpos
      _ = (fConst - 1 / 10000) * (sixthSieve N he).totalMass * sieveDensity6 N := by ring
  have hlow' : (fConst - 1 / 10000) * (sixthSieve N he).totalMass * sieveDensity6 N -
      (∑ d ∈ (Icc 1 D).filter (fun d => d ∣ primorial6 N), |(sixthSieve N he).rem d|) ≤
      (sixthSieve N he).siftedSum := by
    have h := hlow
    rw [lower_factor_at_s] at h
    exact h
  have hchain : (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) /
      Real.log (N : ℝ) - C * N / (Real.log N) ^ 3 ≤
      ((hits6 N).card : ℝ) * Real.log (N : ℝ) := by
    linarith [hlow', herr, hcount, hmain'']
  have hmul : (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) -
      C * N / (Real.log N) ^ 2 ≤ ((hits6 N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hchain hlogpos.le
    have h1 : (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) /
        Real.log (N : ℝ) * Real.log (N : ℝ) =
        (fConst - 1 / 10000) * ((N : ℝ) / 3 - 1) * (cConst C2 - 1 / 1000) := by
      field_simp
    have h2 : C * N / (Real.log N) ^ 3 * Real.log (N : ℝ) = C * N / (Real.log N) ^ 2 := by
      have : (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) := by ring
      rw [this]
      field_simp
    linarith
  have hkey : (6 / 5 : ℝ) + 1 / 200 ≤
      (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) / 3 := hnum
  have hCsmall : C * N / (Real.log N) ^ 2 ≤ (N : ℝ) / 400 := by
    have : 400 * C ≤ (Real.log (N : ℝ)) ^ 2 := hlogN
    have hpos2 : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 := by positivity
    have : C / (Real.log (N : ℝ)) ^ 2 ≤ 1 / 400 := by
      rw [div_le_iff₀ hpos2]; linarith
    have hthis := mul_le_mul_of_nonneg_right this hNpos.le
    have hshape : C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        C / (Real.log (N : ℝ)) ^ 2 * (N : ℝ) := by ring
    linarith
  have hfinal : (6 / 5 : ℝ) * (N : ℝ) ≤ ((hits6 N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hA : (0 : ℝ) ≤ (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) :=
      mul_nonneg hfpos hcpos
    have hB : (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) * ((N : ℝ) / 3 - 1) ≥
        ((6 / 5 : ℝ) + 1 / 200) * 3 * ((N : ℝ) / 3 - 1) := by
      have : (fConst - 1 / 10000) * (cConst C2 - 1 / 1000) ≥ ((6 / 5 : ℝ) + 1 / 200) * 3 := by
        linarith
      have h4 : (0 : ℝ) ≤ (N : ℝ) / 3 - 1 := by linarith
      nlinarith
    linarith
  have hlogsq : (0 : ℝ) < (Real.log (N : ℝ)) ^ 2 := by positivity
  rw [div_le_iff₀ hlogsq]
  linarith





open Finset Filter

noncomputable def y6 (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (1 / 6 : ℝ)⌋₊

lemma factor_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : 1 / ((q : ℝ) - 1) ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

lemma factor_le_one {q : ℕ} (hq : 2 ≤ q) : 1 - 1 / ((q : ℝ) - 1) ≤ 1 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have : 0 ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  linarith

private lemma prod_le_one_aux {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q ∈ s, 0 ≤ f q)
    (h : ∀ q ∈ s, f q ≤ 1) : ∏ q ∈ s, f q ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    have hfa0 : 0 ≤ f a := hf a (mem_insert_self a s)
    have hfa1 : f a ≤ 1 := h a (mem_insert_self a s)
    have hfs0 : 0 ≤ ∏ q ∈ s, f q := prod_nonneg fun q hq => hf q (mem_insert_of_mem hq)
    have hfs1 : ∏ q ∈ s, f q ≤ 1 :=
      ih (fun q hq => hf q (mem_insert_of_mem hq)) (fun q hq => h q (mem_insert_of_mem hq))
    nlinarith

lemma sixthPrimes_subset {N : ℕ} (he : Even N) :
    sixthPrimes N ⊆ (Ico 3 (y6 N + 1)).filter Nat.Prime := by
  intro q hq
  obtain ⟨_, hqprime, hq6, _⟩ := mem_filter.mp hq
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    exact (mem_filter.mp hq).2.2.2 he.two_dvd
  have hq3 : 3 ≤ q := by
    have := hqprime.two_le
    omega
  have hqle : (q : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have hqR : (q : ℝ) ^ 6 ≤ (N : ℝ) := by exact_mod_cast hq6
    have h1 : ((q : ℝ) ^ 6) ^ (1 / 6 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hqR (by norm_num)
    rwa [← Real.rpow_natCast (q : ℝ) 6, ← Real.rpow_mul (by positivity),
      show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at h1
  have hyq : q ≤ y6 N := Nat.le_floor hqle
  simp only [mem_filter, mem_Ico]
  exact ⟨⟨hq3, by omega⟩, hqprime⟩

lemma pan_V_full_succ (y : ℕ) (hy : 3 ≤ y) :
    pan_V_full (y + 1) = pan_V_full y *
      (if y.Prime then 1 - 1 / ((y : ℝ) - 1) else 1) := by
  unfold pan_V_full
  by_cases hp : y.Prime
  · have hP : (Ico 3 (y + 1)).filter Nat.Prime = insert y ((Ico 3 y).filter Nat.Prime) := by
      ext q
      simp only [mem_filter, mem_Ico, mem_insert]
      constructor
      · rintro ⟨⟨h3, hq⟩, hpr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | rfl
        · exact Or.inr ⟨⟨h3, h⟩, hpr⟩
        · exact Or.inl rfl
      · rintro (heq | ⟨⟨h3, h⟩, hpr⟩)
        · rw [heq]; exact ⟨⟨hy, Nat.lt_succ_self y⟩, hp⟩
        · exact ⟨⟨h3, Nat.lt_succ_of_lt h⟩, hpr⟩
    have hnot : y ∉ (Ico 3 y).filter Nat.Prime := by simp [mem_Ico]
    rw [hP, prod_insert hnot, if_pos hp, mul_comm]
  · have hP : (Ico 3 (y + 1)).filter Nat.Prime = (Ico 3 y).filter Nat.Prime := by
      ext q
      simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨⟨h3, hq⟩, hpr⟩
        refine ⟨⟨h3, ?_⟩, hpr⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | heq
        · exact h
        · rw [heq] at hpr; exact absurd hpr hp
      · rintro ⟨⟨h3, hq⟩, hpr⟩
        exact ⟨⟨h3, Nat.lt_succ_of_lt hq⟩, hpr⟩
    rw [hP, if_neg hp, mul_one]

lemma pan_V_full_succ_lower (y : ℕ) (hy : 3 ≤ y) :
    pan_V_full y * (1 - 1 / ((y : ℝ) - 1)) ≤ pan_V_full (y + 1) := by
  rw [pan_V_full_succ y hy]
  split_ifs
  · rfl
  · have hy3 : (3 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    have hpos : 0 ≤ pan_V_full y := (pan_V_full_pos y).le
    have hle : 1 - 1 / ((y : ℝ) - 1) ≤ 1 := by
      have : 0 ≤ 1 / ((y : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      linarith
    nlinarith

lemma sieveDensity6_lower {N : ℕ} (he : Even N) (hy : 3 ≤ y6 N) :
    pan_V_full (y6 N) * (1 - 1 / ((y6 N : ℝ) - 1)) ≤ sieveDensity6 N := by
  have hsub := sixthPrimes_subset he
  have hfac_nonneg : ∀ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime,
      0 ≤ 1 - 1 / ((q : ℝ) - 1) := fun q hq =>
    factor_nonneg (by have := (mem_Ico.mp (mem_filter.mp hq).1).1; omega)
  have hfac_le : ∀ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime,
      1 - 1 / ((q : ℝ) - 1) ≤ 1 := fun q hq =>
    factor_le_one (by have := (mem_Ico.mp (mem_filter.mp hq).1).1; omega)
  have hsplit : ∏ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime, (1 - 1 / ((q : ℝ) - 1)) =
      (∏ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime ∩ sixthPrimes N,
        (1 - 1 / ((q : ℝ) - 1))) *
      (∏ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime \ sixthPrimes N,
        (1 - 1 / ((q : ℝ) - 1))) :=
    (prod_inter_mul_prod_sdiff _ _ _).symm
  have hinter : (Ico 3 (y6 N + 1)).filter Nat.Prime ∩ sixthPrimes N = sixthPrimes N := by
    ext q
    constructor
    · exact fun hq => (mem_inter.mp hq).2
    · exact fun hq => mem_inter.mpr ⟨hsub hq, hq⟩
  have hle1 : (∏ q ∈ (Ico 3 (y6 N + 1)).filter Nat.Prime \ sixthPrimes N,
      (1 - 1 / ((q : ℝ) - 1))) ≤ 1 :=
    prod_le_one_aux (fun q hq => hfac_nonneg q (mem_sdiff.mp hq).1)
      (fun q hq => hfac_le q (mem_sdiff.mp hq).1)
  have hpos : 0 ≤ ∏ q ∈ sixthPrimes N, (1 - 1 / ((q : ℝ) - 1)) :=
    prod_nonneg fun q hq => factor_nonneg (mem_filter.mp hq).2.1.two_le
  have hmain : pan_V_full (y6 N + 1) ≤ sieveDensity6 N := by
    unfold pan_V_full sieveDensity6
    rw [hsplit, hinter]
    nlinarith
  exact (pan_V_full_succ_lower (y6 N) hy).trans hmain

lemma density_nonneg (N : ℕ) : 0 ≤ sieveDensity6 N :=
  prod_nonneg fun q hq => factor_nonneg (mem_filter.mp hq).2.1.two_le

lemma tendsto_y6 : Tendsto y6 atTop atTop := by
  have h : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 6 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_nat_floor_atTop.comp h

private lemma mul_lower (L δ δ' ε : ℝ) (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hδL : δ ≤ L) (h : 6 * δ + 6 * δ' * L ≤ ε) :
    6 * L - ε ≤ 6 * (L - δ) * (1 - δ') := by nlinarith

theorem mertens_hyp (hC2 : (0.658 : ℝ) ≤ pan_C2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (cConst pan_C2 - ε) / Real.log (N : ℝ) ≤ sieveDensity6 N := by
  intro ε hε
  have hC2pos : 0 ≤ pan_C2 := by linarith
  have hL0 : 0 ≤ 2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) := by positivity
  by_cases hεc : ε ≤ cConst pan_C2
  · set L := 2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) with hLdef
    have hLc : cConst pan_C2 = 6 * L := by unfold cConst; rw [hLdef]; ring
    have hδ : 0 ≤ ε / 12 := by linarith
    have hδL : ε / 12 ≤ L := by
      have : ε ≤ 6 * L := by linarith [hLc]
      linarith
    have hδ'0 : 0 ≤ ε / (12 * (L + 1)) := by positivity
    have hδ'eq : (ε / (12 * (L + 1))) * (L + 1) = ε / 12 := by
      have : 0 < L + 1 := by linarith
      field_simp
    have hδ'L : 6 * (ε / (12 * (L + 1))) * L ≤ ε / 2 := by
      have h1 : (ε / (12 * (L + 1))) * L ≤ (ε / (12 * (L + 1))) * (L + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ'0
      linarith
    have hnum := mul_lower L (ε / 12) (ε / (12 * (L + 1))) ε hL0 hδ hδ'0 hδL (by linarith)
    have hlim := pan_V_full_mul_log_tendsto.comp tendsto_y6
    have h1 : ∀ᶠ N : ℕ in atTop,
        L - ε / 12 ≤ pan_V_full (y6 N) * Real.log (y6 N : ℝ) := by
      have hlt : L - ε / 12 < 2 * pan_C2 * Real.exp (-Real.eulerMascheroniConstant) := by
        rw [hLdef]; linarith
      have := hlim.eventually (Ioi_mem_nhds hlt)
      filter_upwards [this] with N hN
      exact hN.le
    have h2 : ∀ᶠ N : ℕ in atTop,
        1 / ((y6 N : ℝ) - 1) ≤ ε / (12 * (L + 1)) := by
      have hK := tendsto_y6.eventually_ge_atTop (⌈1 + 12 * (L + 1) / ε⌉₊ + 1)
      filter_upwards [hK] with N hN
      have hpos : 0 < 12 * (L + 1) / ε := by positivity
      have hceil : ((⌈1 + 12 * (L + 1) / ε⌉₊ : ℕ) : ℝ) + 1 ≤ (y6 N : ℝ) := by exact_mod_cast hN
      have hle : (1 : ℝ) + 12 * (L + 1) / ε ≤
          ((⌈1 + 12 * (L + 1) / ε⌉₊ : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_ceil (1 + 12 * (L + 1) / ε)
      have hN1 : 12 * (L + 1) / ε ≤ (y6 N : ℝ) - 1 := by linarith
      have : 1 / ((y6 N : ℝ) - 1) ≤ 1 / (12 * (L + 1) / ε) :=
        one_div_le_one_div_of_le hpos hN1
      rwa [one_div_div] at this
    filter_upwards [h1, h2, eventually_ge_atTop (3 : ℕ), eventually_ge_atTop (1000 : ℕ)]
      with N h1N h2N hN3 hN1000 he
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hy : 3 ≤ y6 N := by
      have h1000 : (1000 : ℝ) ≤ N := by exact_mod_cast hN1000
      have hp6 : (3 : ℝ) ^ 6 ≤ (N : ℝ) := by norm_num; linarith
      have hb := Real.rpow_le_rpow (by norm_num) hp6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have h3 : (3 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
        rwa [← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num),
          show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, Real.rpow_one] at hb
      exact Nat.le_floor h3
    have hypos : 0 < Real.log (y6 N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < y6 N))
    have hlogle : 6 * Real.log (y6 N : ℝ) ≤ Real.log (N : ℝ) := by
      have hle : (y6 N : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_rpow hNpos] at h
      linarith
    have hfac : 0 ≤ 1 - 1 / ((y6 N : ℝ) - 1) := factor_nonneg (by omega)
    have hpanpos : 0 ≤ pan_V_full (y6 N) := (pan_V_full_pos _).le
    have hlow := sieveDensity6_lower he hy
    rw [div_le_iff₀ hlogpos]
    have hchain : pan_V_full (y6 N) * (1 - 1 / ((y6 N : ℝ) - 1)) * (6 * Real.log (y6 N : ℝ)) ≤
        sieveDensity6 N * Real.log (N : ℝ) :=
      mul_le_mul hlow hlogle (by positivity) (density_nonneg N)
    have hkey : 6 * L - ε ≤
        6 * (pan_V_full (y6 N) * Real.log (y6 N : ℝ)) * (1 - 1 / ((y6 N : ℝ) - 1)) := by
      have hmul : (L - ε / 12) * (1 - 1 / ((y6 N : ℝ) - 1)) ≤
          (pan_V_full (y6 N) * Real.log (y6 N : ℝ)) * (1 - 1 / ((y6 N : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right h1N hfac
      have hstep1 : 6 * (L - ε / 12) * (1 - ε / (12 * (L + 1))) ≤
          6 * (L - ε / 12) * (1 - 1 / ((y6 N : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      have hstep2 : 6 * (L - ε / 12) * (1 - 1 / ((y6 N : ℝ) - 1)) ≤
          6 * (pan_V_full (y6 N) * Real.log (y6 N : ℝ)) * (1 - 1 / ((y6 N : ℝ) - 1)) := by
        have := mul_le_mul_of_nonneg_left hmul (by linarith : (0 : ℝ) ≤ 6)
        linarith
      linarith
    have hshape : pan_V_full (y6 N) * (1 - 1 / ((y6 N : ℝ) - 1)) * (6 * Real.log (y6 N : ℝ)) =
        6 * (pan_V_full (y6 N) * Real.log (y6 N : ℝ)) * (1 - 1 / ((y6 N : ℝ) - 1)) := by ring
    rw [hLc]
    linarith
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3 he
    have hlogpos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have : cConst pan_C2 - ε ≤ 0 := by linarith
    rw [div_le_iff₀ hlogpos]
    have := mul_nonneg (density_nonneg N) hlogpos.le
    linarith
















 


open Finset

 

noncomputable def fac (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def a (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0

private lemma fac_eq (p : ℕ) : fac p = 1 - a p := by
  simp only [fac, a]
  by_cases h : Nat.Prime p ∧ 2 < p <;> simp [h]

private lemma a_nonneg (p : ℕ) : 0 ≤ a p := by
  simp only [a]
  by_cases h : Nat.Prime p ∧ 2 < p
  · simp [h]; positivity
  · simp [h]

private lemma fac_pos (p : ℕ) : 0 < fac p := by
  rw [fac_eq]
  by_cases h : Nat.Prime p ∧ 2 < p
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp : 3 ≤ p := by have := h.2; omega
      exact_mod_cast hp
    have hbig : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hlt : 1 / ((p : ℝ) - 1) ^ 2 < 1 := by
      rw [div_lt_one (by nlinarith)]
      exact hbig
    have ha : a p = 1 / ((p : ℝ) - 1) ^ 2 := by simp [a, h]
    rw [ha]; linarith
  · have ha : a p = 0 := by simp [a, h]
    rw [ha]; norm_num

private lemma fac_le_one (p : ℕ) : fac p ≤ 1 := by
  rw [fac_eq]
  linarith [a_nonneg p]

private lemma a_le (p : ℕ) : a p ≤ 4 / (p : ℝ) ^ 2 := by
  unfold a
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have hp : 3 ≤ p := by have := h.2; omega
      exact_mod_cast hp
    have hden1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hden2 : (0 : ℝ) < ((p : ℝ) ^ 2) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  · positivity

private lemma summable_a : Summable a := by
  have hg : Summable (fun p : ℕ => 4 / ((p : ℝ) ^ 2)) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : (1 : ℕ) < 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h.mul_left 4
  exact Summable.of_nonneg_of_le a_nonneg a_le hg

private lemma summable_log_fac : Summable (fun p : ℕ => Real.log (fac p)) := by
  have hneg : Summable (fun p : ℕ => -a p) := summable_a.neg
  have h := Real.summable_log_one_add_of_summable hneg
  simpa [sub_eq_add_neg, fac_eq] using h

private lemma tprod_eq_exp :
    (∏' p : ℕ, fac p) = Real.exp (∑' p : ℕ, Real.log (fac p)) :=
  (Real.rexp_tsum_eq_tprod (f := fac) fac_pos summable_log_fac).symm

 

private def S : Finset ℕ := (Finset.range 400).filter (fun p => Nat.Prime p ∧ 2 < p)

private def numY : ℕ := ∏ p ∈ S, p * (p - 2)
private def denY : ℕ := ∏ p ∈ S, (p - 1) ^ 2

private lemma mem_S {p : ℕ} (h : p ∈ S) : Nat.Prime p ∧ 2 < p := (Finset.mem_filter.mp h).2

set_option maxRecDepth 400000 in
set_option maxHeartbeats 4000000 in
private lemma cert : 658 * (denY * 63361600) ≤ 1000 * (numY * 63202399) := by decide

private lemma prod_range_fac :
    (∏ p ∈ Finset.range 400, fac p) = (numY : ℝ) / (denY : ℝ) := by
  have h1 : (∏ p ∈ Finset.range 400, fac p) = ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    unfold fac
    rw [← Finset.prod_filter]
    rfl
  rw [h1]
  have h2 : ∀ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
      ((p : ℝ) * ((p : ℝ) - 2)) / ((p : ℝ) - 1) ^ 2 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by have := (mem_S hp).2; omega
      exact_mod_cast this
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_div_distrib, numY, denY, Nat.cast_prod, Nat.cast_prod]
  refine congrArg₂ (· / ·) ?_ ?_
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (mem_S hp).1.two_le
    push_cast
    rw [Nat.cast_sub hp2]
    ring
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (mem_S hp).1.pos
    push_cast
    rw [Nat.cast_sub hp1]
    ring

private lemma sum_log_range_fac :
    (∑ p ∈ Finset.range 400, Real.log (fac p)) = Real.log ((numY : ℝ) / (denY : ℝ)) := by
  rw [← Real.log_prod (fun p _ => (fac_pos p).ne'), prod_range_fac]

 

private lemma log_fac_tail_lower (q : ℕ) (hq : 400 ≤ q) :
    -(159201 / 159200 : ℝ) * (1 / ((q : ℝ) - 1) ^ 2) ≤ Real.log (fac q) := by
  have hq400 : (400 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  by_cases h : Nat.Prime q ∧ 2 < q
  · have hfac : fac q = 1 - 1 / ((q : ℝ) - 1) ^ 2 := by simp [fac, h]
    rw [hfac]
    set x : ℝ := 1 / ((q : ℝ) - 1) ^ 2
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hxpos : 0 < x := div_pos one_pos (by positivity)
    have hxs : x ≤ 1 / (399 : ℝ) ^ 2 := by
      have hsq : (399 : ℝ) ^ 2 ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hsq
    have h399 : (399 : ℝ) ^ 2 = (159201 : ℝ) := by norm_num
    have hxs' : (159201 : ℝ) * x ≤ 1 := by
      have h1 : x ≤ 1 / (159201 : ℝ) := by linarith
      rw [le_div_iff₀ (by norm_num)] at h1
      linarith
    have h1x : 0 < 1 - x := by
      have : x ≤ 1 / (159201 : ℝ) := by linarith
      linarith
    have hlog : Real.log (1 - x) = -Real.log ((1 - x)⁻¹) := by
      rw [Real.log_inv]; ring
    have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
    have hstep : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp
      ring
    have hsq : (159201 : ℝ) * x * x ≤ x := by
      calc (159201 : ℝ) * x * x = (159201 * x) * x := by ring
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right hxs' hxpos.le
        _ = x := one_mul x
    have hbound : (1 - x)⁻¹ - 1 ≤ (159201 / 159200 : ℝ) * x := by
      rw [hstep, div_le_iff₀ h1x]
      calc (159201 / 159200 : ℝ) * x * (1 - x)
          = (159201 * x - 159201 * x * x) / 159200 := by ring
        _ ≥ (159201 * x - x) / 159200 := by gcongr
        _ = x := by ring
    linarith
  · have hfac : fac q = 1 := by simp [fac, h]
    rw [hfac, Real.log_one]
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have : (0 : ℝ) < 1 / ((q : ℝ) - 1) ^ 2 := by positivity
    nlinarith

private lemma summable_shift_sq (M : ℕ) :
    Summable (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + M) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : (1 : ℕ) < 2)
  simpa [Function.comp_def, Nat.cast_add, add_comm] using
    h.comp_injective (add_right_injective M)

private lemma summable_log_fac_shift (Y : ℕ) :
    Summable (fun p : ℕ => Real.log (fac (p + Y))) := by
  simpa [Function.comp_def, add_comm] using
    summable_log_fac.comp_injective (add_right_injective Y)

private lemma tail_tsum_le :
    (∑' p : ℕ, (1 : ℝ) / ((p : ℝ) + 399) ^ 2) ≤ 1 / 398 := by
  have hnonneg : ∀ p : ℕ, (0 : ℝ) ≤ 1 / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399) := by
    intro p
    have h1 : (0 : ℝ) < (p : ℝ) + 398 := by positivity
    have h3 : (p : ℝ) + 398 ≤ (p : ℝ) + 399 := by linarith
    exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h3)
  have hsum : ∀ N : ℕ, (∑ p ∈ Finset.range N,
      ((1 : ℝ) / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399))) = 1 / 398 - 1 / ((N : ℝ) + 398) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hc1 : (((N + 1 : ℕ) : ℝ) + 398) = (N : ℝ) + 399 := by push_cast; ring
      rw [hc1]
      ring
  have hN : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 398)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htend : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 398)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hN
  have htend' : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / 398 - 1 / ((N : ℝ) + 398))
      Filter.atTop (nhds (1 / 398)) := by
    simpa using tendsto_const_nhds.sub htend
  have hg : HasSum (fun p : ℕ => (1 : ℝ) / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399)) (1 / 398) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr ?_
    simpa only [hsum] using htend'
  have hpt : ∀ p : ℕ, (1 : ℝ) / ((p : ℝ) + 399) ^ 2 ≤
      1 / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399) := by
    intro p
    have h1 : (0 : ℝ) < (p : ℝ) + 398 := by positivity
    have h2 : (0 : ℝ) < (p : ℝ) + 399 := by positivity
    have h3 : (0 : ℝ) < ((p : ℝ) + 398) * ((p : ℝ) + 399) := mul_pos h1 h2
    have h4 : (1 : ℝ) / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399) =
        1 / (((p : ℝ) + 398) * ((p : ℝ) + 399)) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [h4]
    exact one_div_le_one_div_of_le h3 (by nlinarith)
  calc (∑' p : ℕ, (1 : ℝ) / ((p : ℝ) + 399) ^ 2)
      ≤ ∑' p : ℕ, ((1 : ℝ) / ((p : ℝ) + 398) - 1 / ((p : ℝ) + 399)) :=
        Summable.tsum_le_tsum hpt (summable_shift_sq 399) hg.summable
    _ = 1 / 398 := hg.tsum_eq

private lemma tail_log_tsum_lower :
    -(159201 / 159200 : ℝ) * (1 / 398) ≤ ∑' p : ℕ, Real.log (fac (p + 400)) := by
  have hpt : ∀ p : ℕ, -(159201 / 159200 : ℝ) * (1 / ((p : ℝ) + 399) ^ 2) ≤
      Real.log (fac (p + 400)) := by
    intro p
    have h := log_fac_tail_lower (p + 400) (by omega)
    have hcast : (((p + 400 : ℕ) : ℝ) - 1) = (p : ℝ) + 399 := by push_cast; ring
    rw [hcast] at h
    exact h
  have hsum := Summable.tsum_le_tsum hpt
    (by simpa [mul_comm] using (summable_shift_sq 399).mul_left (-(159201 / 159200 : ℝ)))
    (summable_log_fac_shift 400)
  have hrew : (∑' p : ℕ, -(159201 / 159200 : ℝ) * (1 / ((p : ℝ) + 399) ^ 2)) =
      -(159201 / 159200 : ℝ) * (∑' p : ℕ, (1 : ℝ) / ((p : ℝ) + 399) ^ 2) := by
    rw [tsum_mul_left]
  rw [hrew] at hsum
  have hK : (-(159201 / 159200 : ℝ)) ≤ 0 := by norm_num
  have hmul : -(159201 / 159200 : ℝ) * (1 / 398) ≤
      -(159201 / 159200 : ℝ) * (∑' p : ℕ, (1 : ℝ) / ((p : ℝ) + 399) ^ 2) :=
    mul_le_mul_of_nonpos_left tail_tsum_le hK
  exact hmul.trans hsum

 

private lemma c2_lower_fac : (0.658 : ℝ) ≤ ∏' p : ℕ, fac p := by
  rw [tprod_eq_exp]
  have hsplit : (∑' p : ℕ, Real.log (fac p)) =
      (∑ p ∈ Finset.range 400, Real.log (fac p)) + ∑' p : ℕ, Real.log (fac (p + 400)) :=
    (summable_log_fac.sum_add_tsum_nat_add 400).symm
  rw [sum_log_range_fac] at hsplit
  have hsum : Real.log ((numY : ℝ) / (denY : ℝ)) - (159201 / 159200 : ℝ) * (1 / 398) ≤
      ∑' p : ℕ, Real.log (fac p) := by
    linarith [hsplit, tail_log_tsum_lower]
  have hnumY : (0 : ℝ) < (numY : ℝ) := by
    have h : 0 < numY := by
      unfold numY
      exact Finset.prod_pos fun p hp => Nat.mul_pos (by have := (mem_S hp).2; omega)
        (by have := (mem_S hp).2; omega)
    exact Nat.cast_pos.mpr h
  have hdenY : (0 : ℝ) < (denY : ℝ) := by
    have h : 0 < denY := by
      unfold denY
      exact Finset.prod_pos fun p hp =>
        pow_pos (by have := (mem_S hp).1.two_le; omega : 0 < p - 1) 2
    exact Nat.cast_pos.mpr h
  have hnum : (0 : ℝ) < (numY : ℝ) / (denY : ℝ) := div_pos hnumY hdenY
  have hexp : (numY : ℝ) / (denY : ℝ) * (1 - (159201 / 159200 : ℝ) * (1 / 398)) ≤
      Real.exp (∑' p : ℕ, Real.log (fac p)) := by
    have h1 := Real.exp_le_exp.mpr hsum
    refine le_trans ?_ h1
    have h3 : Real.exp (Real.log ((numY : ℝ) / (denY : ℝ)) -
        (159201 / 159200 : ℝ) * (1 / 398)) =
        (numY : ℝ) / (denY : ℝ) * Real.exp (-((159201 / 159200 : ℝ) * (1 / 398))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hnum]
    rw [h3]
    have h2 : (1 : ℝ) - (159201 / 159200 : ℝ) * (1 / 398) ≤
        Real.exp (-((159201 / 159200 : ℝ) * (1 / 398))) := by
      have := Real.add_one_le_exp (-((159201 / 159200 : ℝ) * (1 / 398)))
      linarith
    exact mul_le_mul_of_nonneg_left h2 hnum.le
  refine le_trans ?_ hexp
  have hT : (1 : ℝ) - (159201 / 159200 : ℝ) * (1 / 398) = 63202399 / 63361600 := by norm_num
  have h658 : (0.658 : ℝ) = 658 / 1000 := by norm_num
  have hcert : (658 : ℝ) * ((denY : ℝ) * 63361600) ≤ 1000 * ((numY : ℝ) * 63202399) := by
    exact_mod_cast cert
  rw [h658, hT, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith [hcert]

 
theorem c2_lower :
    (0.658 : ℝ) ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  have hfac : (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      ∏' p : ℕ, fac p := rfl
  rw [hfac]
  exact c2_lower_fac


 
theorem c2_lower_range (y : ℕ) :
    (0.658 : ℝ) ≤ ∏ p ∈ Finset.range y,
      if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  have hfac : (∏ p ∈ Finset.range y,
      if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) =
      ∏ p ∈ Finset.range y, fac p := rfl
  rw [hfac]
  refine le_trans c2_lower_fac ?_
  have hsplit : (∑' p : ℕ, Real.log (fac p)) =
      (∑ p ∈ Finset.range y, Real.log (fac p)) + ∑' p : ℕ, Real.log (fac (p + y)) :=
    (summable_log_fac.sum_add_tsum_nat_add y).symm
  have h1 : ∀ p : ℕ, Real.log (fac (p + y)) ≤ 0 :=
    fun p => Real.log_nonpos (fac_pos (p + y)).le (fac_le_one (p + y))
  have htail : (∑' p : ℕ, Real.log (fac (p + y))) ≤ 0 := by
    have h := Summable.tsum_le_tsum h1 (summable_log_fac_shift y) (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    simpa using h
  have hle : (∑' p : ℕ, Real.log (fac p)) ≤ ∑ p ∈ Finset.range y, Real.log (fac p) := by
    linarith
  rw [tprod_eq_exp]
  refine le_trans (Real.exp_le_exp.mpr hle) ?_
  rw [Real.exp_sum]
  exact le_of_eq (Finset.prod_congr rfl fun p _ => Real.exp_log (fac_pos p))

 
theorem c2_lower_le (Y : ℕ) :
    (0.658 : ℝ) ≤ ∏ p ∈ Finset.range (Y + 1),
      if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 :=
  c2_lower_range (Y + 1)


 
theorem c2_lower_ico (y : ℕ) :
    (0.658 : ℝ) ≤ ∏ p ∈ (Finset.Ico 3 y).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hset : (Finset.Ico 3 y).filter Nat.Prime =
      (Finset.range y).filter (fun p => Nat.Prime p ∧ 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨h2, hp, by omega⟩
    · rintro ⟨h2, hp, h3⟩; exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hset, Finset.prod_filter]
  exact c2_lower_range y


lemma c2_lower_pan : (0.658 : ℝ) ≤ pan_C2 := by
  exact ge_of_tendsto pan_C2_tendsto (Eventually.of_forall fun y => c2_lower_ico y)


lemma pan_C2_le_one : pan_C2 ≤ 1 := by
  refine le_of_tendsto pan_C2_tendsto ?_
  refine Eventually.of_forall fun y => ?_
  refine prod_le_one_aux (fun p hp => ?_) (fun p hp => ?_)
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
    have hsq : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
    have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith

lemma target_eq_hits6 {N : ℕ} (hN : 6 ≤ N) (h3 : ¬ 3 ∣ N) :
    ((range (N + 1)).filter (fun p => N ≤ 3 * p ∧ 3 * p ≤ 2 * N)).filter
      (fun p => Nat.Prime p ∧ N < (N - p).minFac ^ 6) = hits6 N := by
  ext p
  simp only [mem_filter, mem_range, hits6]
  constructor
  · rintro ⟨⟨hp1, hlo, hhi⟩, hpprime, hmin⟩
    have hne : N ≠ 3 * p := fun h => h3 (by rw [h]; exact dvd_mul_right 3 p)
    have hne2 : 3 * p ≠ 2 * N := by
      intro h
      apply h3
      have hd : 3 ∣ 2 * N := by rw [← h]; exact dvd_mul_right 3 p
      rcases Nat.prime_three.dvd_mul.mp hd with h2 | hN'
      · exact absurd h2 (by decide)
      · exact hN'
    have hsub : 1 < N - p := by
      by_contra hle
      have hle' : N - p ≤ 1 := Nat.le_of_not_lt hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle' with h0 | h1
      · have : p = N := by omega
        omega
      · rw [h1] at hmin
        simp only [Nat.minFac_one, one_pow] at hmin
        omega
    exact ⟨by omega, hpprime, by omega, by omega, hsub, hmin⟩
  · rintro ⟨hpN, hpprime, hlo, hhi, hsub, hmin⟩
    exact ⟨⟨by omega, by omega, by omega⟩, hpprime, hmin⟩

end Conjectures.Cuts.Task0a5000bcd105806153d05244_aux

open Conjectures.Cuts.Task0a5000bcd105806153d05244_aux

theorem Conjectures.Cuts.Task0a5000bcd105806153d05244 :
    ∃ (x1 : ℕ),   ∀ (x2 : ℕ),     x1 ≤ x2 →       have x4 : ℕ := (2 : ℕ) ^ x2;       have x5 : Finset ℕ := {x5 ∈ Finset.range (x4 + (1 : ℕ)) | x4 ≤ (3 : ℕ) * x5 ∧ (3 : ℕ) * x5 ≤ (2 : ℕ) * x4};       have x6 : Finset ℕ := {x6 ∈ x5 | Nat.Prime x6 ∧ x4 < (x4 - x6).minFac ^ (6 : ℕ)};       (6 / 5 : ℝ) * ↑x4 / Real.log ↑x4 ^ (2 : ℕ) ≤ ↑x6.card := by
  have hmain : ∀ᶠ N : ℕ in Filter.atTop, Even N →
      (6 / 5 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ((hits6 N).card : ℝ) :=
    main_lower (C2 := pan_C2) c2_lower_pan pan_C2_le_one (mertens_hyp c2_lower_pan)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hmain
  refine ⟨max N₀ 3, fun x2 hx2 => ?_⟩
  have hx2 : N₀ ≤ x2 := by omega
  have hx3 : 3 ≤ x2 := by omega
  dsimp only
  set N : ℕ := (2 : ℕ) ^ x2
  have hN6 : 6 ≤ N := by
    have : (2 : ℕ) ^ 3 ≤ 2 ^ x2 := Nat.pow_le_pow_right (by norm_num) hx3
    omega
  have hNge : N₀ ≤ N := by
    have hlt : x2 < (2 : ℕ) ^ x2 := Nat.lt_two_pow_self
    exact le_trans hx2 (le_of_lt hlt)
  have h3 : ¬ 3 ∣ N := by
    intro h
    have h' := Nat.prime_three.dvd_of_dvd_pow h
    exact absurd h' (by decide)
  have he : Even N := by
    have hx : x2 = (x2 - 1) + 1 := by omega
    have hNeq : N = 2 ^ (x2 - 1) * 2 := by
      change (2 : ℕ) ^ x2 = 2 ^ (x2 - 1) * 2
      conv_lhs => rw [hx]
      exact (Nat.pow_succ (2 : ℕ) (x2 - 1)).symm
    rw [hNeq]
    exact even_two.mul_left _
  rw [target_eq_hits6 hN6 h3]
  exact hN₀ N hNge he
