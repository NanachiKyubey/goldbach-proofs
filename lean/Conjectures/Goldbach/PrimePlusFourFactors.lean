import Mathlib
import Conjectures.Goldbach.RoughFifthMass
import Conjectures.Goldbach.RoughFifthSquareError

/-!
# Every large even number is a prime plus a squarefree number with at most four
# prime factors

The verified sieve input `Conjectures.Goldbach.RoughFifthMass` produces, for every
sufficiently large even `N`, at least `c N / (log N)^2` primes `p` in the open central
third `(N/3, 2N/3)` whose complement `N − p` has no prime factor below `N^(1/5)`.
Such a complement has at most four prime factors counted with multiplicity.  The
verified input `Conjectures.Goldbach.RoughFifthSquareError` bounds the number of
candidates whose complement carries a prime square by `N / z` for every `z` with
`z^5 ≤ N`; choosing `z = ⌊N^(1/5)⌋` removes them, so the complement can be taken
squarefree as well.

The first theorem is the unconditional `1 + 4` statement, the second adds the
squarefree refinement.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace PrimePlusFourFactors

open Finset ArithmeticFunction Filter
open scoped Topology

/-- The least prime factor raised to the number of prime factors (with multiplicity)
does not exceed the number. -/
lemma minFac_pow_cardFactors_le : ∀ m : ℕ, 1 < m → (m.minFac) ^ (cardFactors m) ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm0 : 0 < m := by omega
    have hne : m ≠ 1 := by omega
    have hp : Nat.Prime (m.minFac) := Nat.minFac_prime hne
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    obtain ⟨q, hmq⟩ : ∃ q, m = m.minFac * q := hdvd
    have hq0 : q ≠ 0 := by
      intro hq
      rw [hq, mul_zero] at hmq
      omega
    have hqlt : q < m := by
      rw [hmq]
      calc q = 1 * q := (one_mul q).symm
        _ < m.minFac * q :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (by norm_num) hp.two_le) (by omega)
    have hΩ : cardFactors m = cardFactors q + 1 := by
      rw [hmq, cardFactors_mul hp.ne_zero hq0, cardFactors_apply_prime hp]
      omega
    rcases Nat.lt_or_ge q 2 with hq1 | hq2
    · have hq1' : q = 1 := by omega
      have hΩm : cardFactors m = 1 := by rw [hΩ, hq1', cardFactors_one]
      rw [hΩm, pow_one]
      exact Nat.le_of_dvd hm0 (Nat.minFac_dvd m)
    · have hmin : m.minFac ≤ q.minFac := by
        have hqprime : Nat.Prime q.minFac := Nat.minFac_prime (by omega)
        have hdvd' : q.minFac ∣ m := by
          rw [hmq]
          exact dvd_trans (Nat.minFac_dvd q) (dvd_mul_left q m.minFac)
        exact Nat.minFac_le_of_dvd hqprime.two_le hdvd'
      have hIH := ih q hqlt hq2
      have hqm : q * m.minFac = m := (Nat.mul_comm q m.minFac).trans hmq.symm
      calc m.minFac ^ cardFactors m = m.minFac ^ (cardFactors q + 1) := by rw [hΩ]
        _ = m.minFac ^ cardFactors q * m.minFac := Nat.pow_succ _ _
        _ ≤ q.minFac ^ cardFactors q * m.minFac :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmin _)
        _ ≤ q * m.minFac := Nat.mul_le_mul_right _ hIH
        _ = m := hqm

/-- Unconditional `1 + 4`: every sufficiently large even number is a sum of a prime
in the central third and a number with at most four prime factors, all of them
exceeding the fifth root of the target. -/
theorem prime_plus_four_factors :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧
        N < (N - p).minFac ^ 5 ∧ cardFactors (N - p) ≤ 4 := by
  obtain ⟨c, hc, N₀, hN₀⟩ := RoughFifthMass
  refine ⟨max N₀ 3, ?_⟩
  intro N hN heven
  have hN3 : 3 ≤ N := by omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hcard : 0 < (((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧
      1 < N - p ∧ N < (N - p).minFac ^ 5)).card : ℝ) := by
    have h := hN₀ N (by omega) heven
    have hpos : 0 < c * (N : ℝ) := mul_pos hc (by positivity)
    nlinarith [h, hlog]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by exact_mod_cast hcard)
  have hp' := Finset.mem_filter.mp hp
  rcases hp'.2 with ⟨hprime, h1, h2, h3, h4⟩
  refine ⟨p, hprime, h1, h2, h3, h4, ?_⟩
  by_contra hgt
  have h5 : 5 ≤ cardFactors (N - p) := by omega
  have hbase : 0 < (N - p).minFac := (Nat.minFac_prime (by omega)).pos
  have hpow : (N - p).minFac ^ 5 ≤ (N - p).minFac ^ cardFactors (N - p) :=
    Nat.pow_le_pow_right hbase h5
  have hle := minFac_pow_cardFactors_le (N - p) h3
  have hsub : N - p ≤ N := Nat.sub_le _ _
  omega

/-- Unconditional `1 + 4` with a squarefree complement: every sufficiently large even
number is a sum of a prime in the central third and a squarefree number with at most
four prime factors, all of them exceeding the fifth root of the target. -/
theorem prime_plus_four_factors_squarefree :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p : ℕ, Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧ 1 < N - p ∧
        Squarefree (N - p) ∧ N < (N - p).minFac ^ 5 ∧ cardFactors (N - p) ≤ 4 := by
  obtain ⟨c, hc, N₀, hN₀⟩ := RoughFifthMass
  let C : ℕ → Finset ℕ := fun N => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3 * p ∧
    3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)
  have hC : ∀ N : ℕ, N₀ ≤ N → Even N →
      c * (N : ℝ) ≤ ((C N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro N hN heven
    exact hN₀ N hN heven
  have hε : 0 < Real.sqrt c / 2 := by positivity
  have ht1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht2 : Tendsto (fun N : ℝ => Real.log (N ^ (1 / 10 : ℝ)) / N ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
    ht1.comp (tendsto_rpow_atTop (by norm_num))
  have ht3 : Tendsto (fun N : ℝ => Real.log N / N ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun N : ℝ => 10 * (Real.log (N ^ (1 / 10 : ℝ)) / N ^ (1 / 10 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ht2.const_mul 10
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [Real.log_rpow (by linarith : (0 : ℝ) < N)]
    ring
  have hev1 : ∀ᶠ N : ℝ in atTop, Real.log N / N ^ (1 / 10 : ℝ) < Real.sqrt c / 2 :=
    ht3.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ N : ℝ in atTop, 2 ≤ N ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev2)
  refine ⟨max (max N₀ N₁) (max N₂ 3), ?_⟩
  intro N hN heven
  have hN0 : N₀ ≤ N := (Nat.le_max_left N₀ N₁).trans ((Nat.le_max_left _ _).trans hN)
  have hN1 : N₁ ≤ N := (Nat.le_max_right N₀ N₁).trans ((Nat.le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (Nat.le_max_left N₂ 3).trans ((Nat.le_max_right _ _).trans hN)
  have hN3 : 3 ≤ N := (Nat.le_max_right N₂ 3).trans ((Nat.le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1' : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 10 : ℝ) < Real.sqrt c / 2 := hN₁ N hN1
  have hN2' : 2 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hN₂ N hN2
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogle : Real.log (N : ℝ) ≤ (Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ))).mp hN1'
    linarith
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ ((Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlogle 2
  have hrpow5 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    have hcsq : (Real.sqrt c / 2) ^ 2 = c / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hexp : ((Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 2
        = (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [mul_pow, hcsq, hrpow5]
    linarith
  set z := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hzlt : (N : ℝ) ^ (1 / 5 : ℝ) < (z : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ))
    exact_mod_cast this
  have hz1 : 1 ≤ z := by
    have hz2 : (1 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast hz2
  have hzhalf : (N : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * (z : ℝ) := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    linarith
  have hlogz : (Real.log (N : ℝ)) ^ 2 ≤ (c / 2) * (z : ℝ) := by
    have : (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (c / 4) * (2 * (z : ℝ)) :=
      mul_le_mul_of_nonneg_left hzhalf (by positivity)
    linarith
  have hz5 : z ^ 5 ≤ N := by
    have h1 : ((z : ℝ)) ^ 5 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 5
      exact Nat.floor_le (by positivity)
    have h2 : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : ((z : ℝ)) ^ 5 ≤ (N : ℝ) := by linarith
    exact_mod_cast h3
  have hcardC : c * (N : ℝ) ≤ ((C N).card : ℝ) * ((c / 2) * (z : ℝ)) :=
    (hC N hN0 heven).trans (mul_le_mul_of_nonneg_left hlogz (by positivity))
  have hNle : (N : ℝ) ≤ ((C N).card : ℝ) * (z : ℝ) / 2 := by
    have : c * (N : ℝ) ≤ c * (((C N).card : ℝ) * (z : ℝ) / 2) := by linarith
    exact le_of_mul_le_mul_left this hc
  have hnsf : z * ((C N).filter (fun p => ¬ Squarefree (N - p))).card ≤ N :=
    RoughFifthSquareError N z hz1 hz5
  have hnsf' : (((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℝ) * (z : ℝ) ≤ (N : ℝ) := by
    have : ((z * ((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnsf
    push_cast at this
    linarith
  have hlt : ((C N).filter (fun p => ¬ Squarefree (N - p))).card < (C N).card := by
    have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
    have hcardpos : (0 : ℝ) < ((C N).card : ℝ) := by
      have := hcardC
      nlinarith
    have : (((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℝ) < ((C N).card : ℝ) := by
      nlinarith
    exact_mod_cast this
  have hne : (C N).filter (fun p => ¬ Squarefree (N - p)) ≠ C N := by
    intro hEq
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ p, p ∈ C N ∧ p ∉ (C N).filter (fun p => ¬ Squarefree (N - p)) := by
    by_contra hcon
    apply hne
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro x hx
    by_contra hx'
    exact hcon ⟨x, hx, hx'⟩
  obtain ⟨p, hpC, hpsf⟩ := hex
  have hp' := Finset.mem_filter.mp hpC
  rcases hp'.2 with ⟨hprime, h1, h2, h3, h4⟩
  have hsf : Squarefree (N - p) := by
    by_contra hns
    exact hpsf (Finset.mem_filter.mpr ⟨hpC, hns⟩)
  refine ⟨p, hprime, h1, h2, h3, hsf, h4, ?_⟩
  by_contra hgt
  have h5' : 5 ≤ cardFactors (N - p) := by omega
  have hbase : 0 < (N - p).minFac := (Nat.minFac_prime (by omega)).pos
  have hpow : (N - p).minFac ^ 5 ≤ (N - p).minFac ^ cardFactors (N - p) :=
    Nat.pow_le_pow_right hbase h5'
  have hle := minFac_pow_cardFactors_le (N - p) h3
  have hsub : N - p ≤ N := Nat.sub_le _ _
  omega

/-- Quantitative form: there are `c > 0` and `N₀` such that for every even `N ≥ N₀` the
number of primes `p ∈ (N/3, 2N/3)` whose complement `N − p` is squarefree and has no
prime factor below `N^(1/5)` is at least `c N / (log N)^2`.  Every such complement has
at most four prime factors. -/
theorem prime_plus_four_factors_count :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      c * (N : ℝ) ≤ (((Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧
        1 < N - p ∧ N < (N - p).minFac ^ 5 ∧ Squarefree (N - p))).card : ℝ) *
        (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨c, hc, N₀, hN₀⟩ := RoughFifthMass
  let C : ℕ → Finset ℕ := fun N => (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3 * p ∧
    3 * p < 2 * N ∧ 1 < N - p ∧ N < (N - p).minFac ^ 5)
  have hC : ∀ N : ℕ, N₀ ≤ N → Even N →
      c * (N : ℝ) ≤ ((C N).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro N hN heven
    exact hN₀ N hN heven
  have hε : 0 < Real.sqrt c / 2 := by positivity
  have ht1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht2 : Tendsto (fun N : ℝ => Real.log (N ^ (1 / 10 : ℝ)) / N ^ (1 / 10 : ℝ)) atTop (𝓝 0) :=
    ht1.comp (tendsto_rpow_atTop (by norm_num))
  have ht3 : Tendsto (fun N : ℝ => Real.log N / N ^ (1 / 10 : ℝ)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun N : ℝ => 10 * (Real.log (N ^ (1 / 10 : ℝ)) / N ^ (1 / 10 : ℝ)))
        atTop (𝓝 0) := by
      simpa using ht2.const_mul 10
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [Real.log_rpow (by linarith : (0 : ℝ) < N)]
    ring
  have hev1 : ∀ᶠ N : ℝ in atTop, Real.log N / N ^ (1 / 10 : ℝ) < Real.sqrt c / 2 :=
    ht3.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ N : ℝ in atTop, 2 ≤ N ^ (1 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop 2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev2)
  refine ⟨c / 2, by positivity, max (max N₀ N₁) (max N₂ 3), ?_⟩
  intro N hN heven
  have hN0 : N₀ ≤ N := (Nat.le_max_left N₀ N₁).trans ((Nat.le_max_left _ _).trans hN)
  have hN1 : N₁ ≤ N := (Nat.le_max_right N₀ N₁).trans ((Nat.le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (Nat.le_max_left N₂ 3).trans ((Nat.le_max_right _ _).trans hN)
  have hN3 : 3 ≤ N := (Nat.le_max_right N₂ 3).trans ((Nat.le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1' : Real.log (N : ℝ) / (N : ℝ) ^ (1 / 10 : ℝ) < Real.sqrt c / 2 := hN₁ N hN1
  have hN2' : 2 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := hN₂ N hN2
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogle : Real.log (N : ℝ) ≤ (Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ))).mp hN1'
    linarith
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ ((Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog0 hlogle 2
  have hrpow5 : ((N : ℝ) ^ (1 / 10 : ℝ)) ^ 2 = (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    have hcsq : (Real.sqrt c / 2) ^ 2 = c / 4 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    have hexp : ((Real.sqrt c / 2) * (N : ℝ) ^ (1 / 10 : ℝ)) ^ 2
        = (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [mul_pow, hcsq, hrpow5]
    linarith
  set z := ⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊
  have hzlt : (N : ℝ) ^ (1 / 5 : ℝ) < (z : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 5 : ℝ))
    exact_mod_cast this
  have hz1 : 1 ≤ z := by
    have hz2 : (1 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast hz2
  have hzhalf : (N : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * (z : ℝ) := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    linarith
  have hlogz : (Real.log (N : ℝ)) ^ 2 ≤ (c / 2) * (z : ℝ) := by
    have : (c / 4) * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (c / 4) * (2 * (z : ℝ)) :=
      mul_le_mul_of_nonneg_left hzhalf (by positivity)
    linarith
  have hz5 : z ^ 5 ≤ N := by
    have h1 : ((z : ℝ)) ^ 5 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 5
      exact Nat.floor_le (by positivity)
    have h2 : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : ((z : ℝ)) ^ 5 ≤ (N : ℝ) := by linarith
    exact_mod_cast h3
  have hnsf : z * ((C N).filter (fun p => ¬ Squarefree (N - p))).card ≤ N :=
    RoughFifthSquareError N z hz1 hz5
  have hnsf' : (((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℝ) * (z : ℝ) ≤ (N : ℝ) := by
    have : ((z * ((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnsf
    push_cast at this
    linarith
  have hcardC : c * (N : ℝ) ≤ ((C N).card : ℝ) * ((c / 2) * (z : ℝ)) :=
    (hC N hN0 heven).trans (mul_le_mul_of_nonneg_left hlogz (by positivity))
  have hNle : (N : ℝ) ≤ ((C N).card : ℝ) * (z : ℝ) / 2 := by
    have : c * (N : ℝ) ≤ c * (((C N).card : ℝ) * (z : ℝ) / 2) := by linarith
    exact le_of_mul_le_mul_left this hc
  have hhalf : (((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℝ) ≤
      ((C N).card : ℝ) / 2 := by
    have hzpos : (0 : ℝ) < (z : ℝ) := by positivity
    nlinarith
  have hpart : ((C N).filter (fun p => Squarefree (N - p))).card +
      ((C N).filter (fun p => ¬ Squarefree (N - p))).card = (C N).card :=
    Finset.card_filter_add_card_filter_not (fun p => Squarefree (N - p)) (s := C N)
  have hG : (((C N).filter (fun p => Squarefree (N - p))).card : ℝ) ≥ ((C N).card : ℝ) / 2 := by
    have : (((C N).filter (fun p => Squarefree (N - p))).card : ℝ) +
        (((C N).filter (fun p => ¬ Squarefree (N - p))).card : ℝ) = ((C N).card : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hset : (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3 * p ∧ 3 * p < 2 * N ∧
      1 < N - p ∧ N < (N - p).minFac ^ 5 ∧ Squarefree (N - p)) =
      (C N).filter (fun p => Squarefree (N - p)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ => ?_
    tauto
  rw [hset]
  have hlogsq : 0 ≤ (Real.log (N : ℝ)) ^ 2 := by positivity
  have hG' : ((C N).card : ℝ) / 2 * (Real.log (N : ℝ)) ^ 2 ≤
      (((C N).filter (fun p => Squarefree (N - p))).card : ℝ) * (Real.log (N : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_right hG hlogsq
  have hC' : (c / 2) * (N : ℝ) ≤ ((C N).card : ℝ) / 2 * (Real.log (N : ℝ)) ^ 2 := by
    have := hC N hN0 heven
    linarith
  linarith

end PrimePlusFourFactors
end Conjectures.Goldbach
