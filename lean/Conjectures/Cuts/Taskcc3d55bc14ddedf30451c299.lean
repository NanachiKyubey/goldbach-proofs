import Mathlib
import Conjectures.Goldbach.FareyCubeSqrtDensityRatio
import Conjectures.Goldbach.MertensSmallRangeCert

/-!
# Cut L-goldbach-cut-cc3d55bc14ddedf30451c299

Deterministic drift bound, route farey-inverse-sieve, program correlation.

With the Farey volume V(n,z) = x2 n z, the summand of the statement equals
m_p * max(0, e^gamma * C_p * log p / log A_p - 1), where m_p = V(n,p-1) - V(n,p) >= 0 and
A_p = floor(2n/3p) - floor((n+1)/3p) + 1 >= n/(12p).

Method.  Split the primes of A3 n at n^u0 and n^u1, with u0 = 355/1000 and u1 = 39/100.
For p at most n^u0 the factor is at most 0, so those terms vanish.  On each of the two remaining
blocks the factor is bounded by Gf u (log n), from e^gamma <= 1782/1000, C_p <= 1 + 5 n^(-1/3)
and log A_p >= (1-u) log n - log 12.  The block sums of m_p telescope and are bounded with the
second Mertens theorem (ErdosStraus.PrimeEstimates.Mertens.mertensSecond), which gives
Lwf u (log n) * V(n, sqrt n) <= V(n, floor n^u) <= Uf u (log n) * V(n, sqrt n).  The resulting
majorant Phif tends to Tval < 9/50, so the bound holds for every large n, and x5 is the maximum
of 64 and that threshold.

The lemmas on the Farey volume, the prime products and the explicit Mertens bounds are adapted
from the accepted modules Conjectures.Goldbach.FareyCubeSqrtDensityRatio and
Conjectures.Goldbach.MertensSmallRangeCert.
-/



open Finset Real
open scoped BigOperators

namespace Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299_aux

open ErdosStraus.PrimeEstimates.Mertens (primesUpTo mem_primesUpTo primeReciprocalSum mertensSecond mertensSecondConstant)

/-! ### The four local functions of the statement -/

noncomputable def A1 (n : ℕ) : Finset ℕ :=
  Finset.Icc ((n + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * n / (3 : ℕ))

noncomputable def A2 (n z : ℕ) : ℝ :=
  (↑(A1 n).card : ℝ) * (↑n.totient : ℝ) / (↑n : ℝ) *
    ∏ x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) z) with ¬x4 ∣ n,
      ((1 : ℝ) - (2 : ℝ) / (↑x4 : ℝ))

noncomputable def A3 (n : ℕ) : Finset ℕ :=
  {x4 ∈ {x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) n.sqrt) | ⌊(↑n : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4} |
    x4 ≤ ⌊(↑n : ℝ) ^ (5 / 12 : ℝ)⌋₊}

noncomputable def A4 (n p : ℕ) : ℝ :=
  (Real.exp Real.eulerMascheroniConstant /
      (Real.log (↑((2 : ℕ) * n / ((3 : ℕ) * p) - (n + (2 : ℕ) + (3 : ℕ) * p - (1 : ℕ)) / ((3 : ℕ) * p) + (1 : ℕ)) : ℝ) /
        Real.log (↑p : ℝ)) *
    ∏ x6 ∈ Finset.Icc (2 : ℕ) n with Nat.Prime x6 ∧ x6 ∣ n ∧ p ≤ x6,
      ((1 : ℝ) - (1 : ℝ) / ((↑x6 : ℝ) - (1 : ℝ)))⁻¹) *
    (A2 n (p - (1 : ℕ)) - A2 n p) / (2 : ℝ)

/-! ### Pieces of `A4` -/

noncomputable def Af (n p : ℕ) : ℕ :=
  (2 : ℕ) * n / ((3 : ℕ) * p) - (n + (2 : ℕ) + (3 : ℕ) * p - (1 : ℕ)) / ((3 : ℕ) * p) + (1 : ℕ)

noncomputable def Cf (n p : ℕ) : ℝ :=
  ∏ x6 ∈ Finset.Icc (2 : ℕ) n with Nat.Prime x6 ∧ x6 ∣ n ∧ p ≤ x6,
    ((1 : ℝ) - (1 : ℝ) / ((↑x6 : ℝ) - (1 : ℝ)))⁻¹

/-- The Mertens constant of `mertensSecond`. -/
noncomputable def mC : ℝ := Classical.choose mertensSecond

lemma mC_spec : 0 < mC ∧ ∀ x : ℝ, 2 ≤ x →
    |primeReciprocalSum ⌊x⌋₊ - (Real.log (Real.log x) + mertensSecondConstant)| ≤ mC / Real.log x := by
  have h : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |ErdosStraus.PrimeEstimates.Mertens.primeReciprocalSum ⌊x⌋₊ -
        (Real.log (Real.log x) + ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant)| ≤ C / Real.log x :=
    ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  exact Classical.choose_spec h

/-- The product of `(1 - 2/p)^{-1}` over the primes `a < p ≤ b`. -/
noncomputable def Up (a b : ℝ) : ℝ :=
  ∏ p ∈ (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊), ((1 : ℝ) - (2 : ℝ) / (↑p : ℝ))⁻¹

/-! ### Constants and the error functions (in `x = log n`) -/

noncomputable def u0 : ℝ := 355 / 1000
noncomputable def u1 : ℝ := 39 / 100
noncomputable def E : ℝ := 1782 / 1000

noncomputable def rA (u x : ℝ) : ℝ := 2 * Real.exp (-(u * x))

noncomputable def kf (u x : ℝ) : ℝ :=
  4 * mC / (u * x - rA u x) + 16 / (Real.exp (u * x) - 1)

noncomputable def Gf (u x : ℝ) : ℝ :=
  E * (1 + 5 * Real.exp (-(1 / 3) * x)) * (u / (1 - u)) / (1 - Real.log 12 / ((1 - u) * x)) - 1

noncomputable def Uf (u x : ℝ) : ℝ :=
  ((1 / 2 : ℝ) / u) ^ 2 * ((1 - rA u x / (u * x)) ^ 2)⁻¹ * Real.exp (kf u x)

noncomputable def Lwf (u x : ℝ) : ℝ :=
  ((1 / 2 : ℝ) / u) ^ 2 * (1 - 4 * Real.exp (-((1 / 2 : ℝ) * x)) / x) ^ 2 *
    Real.exp (-(kf u x)) * (1 - 4 * Real.exp (-(u * x)))

noncomputable def Phif (x : ℝ) : ℝ :=
  Gf (5 / 12) x * (Uf u1 x - Lwf (5 / 12) x) + Gf u1 x * (Uf u0 x - Lwf u1 x)

noncomputable def Tval : ℝ :=
  (E * ((5 / 12 : ℝ) / (1 - 5 / 12)) - 1) * (((1 / 2 : ℝ) / u1) ^ 2 - ((1 / 2 : ℝ) / (5 / 12)) ^ 2) +
    (E * (u1 / (1 - u1)) - 1) * (((1 / 2 : ℝ) / u0) ^ 2 - ((1 / 2 : ℝ) / u1) ^ 2)

end Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299_aux

namespace Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299_aux

open ErdosStraus.PrimeEstimates.Mertens (primesUpTo mem_primesUpTo primeReciprocalSum mertensSecond mertensSecondConstant)

open Filter
open scoped Topology

theorem Tval_lt : Tval < 9 / 50 := by
  norm_num [Tval, u0, u1, E]

lemma Up_bounds (a b : ℝ) (ha : 3 ≤ a) (hab : a ≤ b) :
    (Real.log b / Real.log a) ^ 2 * Real.exp (-(4 * mC / Real.log a)) ≤ Up a b ∧
      Up a b ≤ (Real.log b / Real.log a) ^ 2 * Real.exp (4 * mC / Real.log a + 16 / a) := by
  have ha2 : 2 ≤ a := by linarith
  have hb2 : 2 ≤ b := by linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have hlogapos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogbpos : 0 < Real.log b := Real.log_pos (by linarith)
  have hlogle : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hMle : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hMa3 : 3 ≤ ⌊a⌋₊ := Nat.le_floor ha
  set S : Finset ℕ := primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊
  have hmem : ∀ p ∈ S, p.Prime ∧ ⌊a⌋₊ < p ∧ p ≤ ⌊b⌋₊ := by
    intro p hp
    have hp' := hp
    rw [show S = primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊ from rfl, Finset.mem_sdiff] at hp'
    have h1 : p.Prime ∧ p ≤ ⌊b⌋₊ := mem_primesUpTo.mp hp'.1
    have h2 : ¬ (p.Prime ∧ p ≤ ⌊a⌋₊) := fun h => hp'.2 (mem_primesUpTo.mpr h)
    exact ⟨h1.1, Nat.lt_of_not_le (fun h => h2 ⟨h1.1, h⟩), h1.2⟩
  have hpR : ∀ p ∈ S, a < (p : ℝ) := by
    intro p hp
    have hlt : ⌊a⌋₊ + 1 ≤ p := (hmem p hp).2.1
    have h1 : (⌊a⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hlt
    have h2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    linarith
  have hp4 : ∀ p ∈ S, 4 ≤ p := by
    intro p hp
    have h : 3 < p := by exact_mod_cast (show (3 : ℝ) < (p : ℝ) by linarith [hpR p hp])
    omega
  have hsum1 : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) =
      primeReciprocalSum ⌊b⌋₊ - primeReciprocalSum ⌊a⌋₊ := by
    have hsub : primesUpTo ⌊a⌋₊ ⊆ primesUpTo ⌊b⌋₊ := by
      intro p hp
      have h := mem_primesUpTo.mp hp
      exact mem_primesUpTo.mpr ⟨h.1, h.2.trans hMle⟩
    have h := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
    unfold primeReciprocalSum
    rw [show S = primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊ from rfl]
    linarith
  have hlogdiv : Real.log (Real.log b) - Real.log (Real.log a) =
      Real.log (Real.log b / Real.log a) := by
    rw [Real.log_div hlogbpos.ne' hlogapos.ne']
  have hMb := mC_spec.2 b hb2
  have hMa := mC_spec.2 a ha2
  have hmCpos : 0 < mC := mC_spec.1
  have h2m : (2 : ℝ) * mC / Real.log a = 2 * (mC / Real.log a) := by ring
  have h4m : (4 : ℝ) * mC / Real.log a = 4 * (mC / Real.log a) := by ring
  have hdivle : mC / Real.log b ≤ mC / Real.log a :=
    div_le_div_of_nonneg_left hmCpos.le hlogapos hlogle
  have hS : |(∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log b / Real.log a)| ≤
      2 * mC / Real.log a := by
    rw [hsum1, ← hlogdiv]
    have hXY : (primeReciprocalSum ⌊b⌋₊ - primeReciprocalSum ⌊a⌋₊) -
        (Real.log (Real.log b) - Real.log (Real.log a)) =
        (primeReciprocalSum ⌊b⌋₊ - (Real.log (Real.log b) + mertensSecondConstant)) -
        (primeReciprocalSum ⌊a⌋₊ - (Real.log (Real.log a) + mertensSecondConstant)) := by ring
    rw [hXY]
    calc |_ - _| ≤ |primeReciprocalSum ⌊b⌋₊ - (Real.log (Real.log b) + mertensSecondConstant)| +
          |primeReciprocalSum ⌊a⌋₊ - (Real.log (Real.log a) + mertensSecondConstant)| := abs_sub _ _
      _ ≤ mC / Real.log b + mC / Real.log a := add_le_add hMb hMa
      _ ≤ 2 * mC / Real.log a := by linarith
  have hUp : Real.log (Up a b) = ∑ p ∈ S, -(Real.log (1 - 2 / (p : ℝ))) := by
    unfold Up
    rw [show S = primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊ from rfl]
    rw [Real.log_prod (fun p hp => by
      have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4 p hp
      have hlt : (2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
      exact inv_ne_zero hpos.ne')]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Real.log_inv]
  have hterm : ∀ p ∈ S, (2 : ℝ) / (p : ℝ) ≤ -(Real.log (1 - 2 / (p : ℝ))) ∧
      -(Real.log (1 - 2 / (p : ℝ))) ≤ 2 / (p : ℝ) + 8 / (p : ℝ) ^ 2 := by
    intro p hp
    have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4 p hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have ht0 : 0 < (2 : ℝ) / (p : ℝ) := by positivity
    have ht1 : (2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hp0]; linarith
    have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
    constructor
    · have h := Real.log_le_sub_one_of_pos hpos
      linarith
    · have h := ErdosStraus.PrimeEstimates.Mertens.abs_log_one_sub_add_le ht0 ht1
      rw [abs_le] at h
      have heq : (2 : ℝ) / (p : ℝ) + 2 * ((2 : ℝ) / (p : ℝ)) ^ 2 =
          2 / (p : ℝ) + 8 / (p : ℝ) ^ 2 := by ring
      linarith [h.1, heq]
  have hlb : 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ≤ Real.log (Up a b) := by
    rw [hUp]
    calc 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) = ∑ p ∈ S, (2 : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ S, -(Real.log (1 - 2 / (p : ℝ))) :=
          Finset.sum_le_sum fun p hp => (hterm p hp).1
  have hub : Real.log (Up a b) ≤ 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) +
      8 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) := by
    rw [hUp]
    calc ∑ p ∈ S, -(Real.log (1 - 2 / (p : ℝ))) ≤
          ∑ p ∈ S, ((2 : ℝ) / (p : ℝ) + 8 / (p : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p hp => (hterm p hp).2
      _ = 2 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) + 8 * (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun p _ => by ring
          · exact Finset.sum_congr rfl fun p _ => by ring
  have hsq : (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 / a := by
    have hsub : S ⊆ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      intro p hp
      rw [Finset.mem_Ioc]
      exact ⟨(hmem p hp).2.1, (hmem p hp).2.2⟩
    have hIoc : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) = (Finset.Ico ⌊a⌋₊ ⌊b⌋₊).image Nat.succ := by
      ext p
      simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨p - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    calc (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ≤
          ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
      _ ≤ ∑ k ∈ Finset.Ico ⌊a⌋₊ ⌊b⌋₊, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          rw [hIoc, Finset.sum_image (fun x _ y _ h => Nat.succ.inj h)]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk1 : 1 ≤ k := by omega
          have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hk1R : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          have hA : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            apply div_le_div_of_nonneg_left one_pos.le (by positivity)
            nlinarith
          have hB : (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            field_simp
            ring
          have hC : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hC]
          linarith
      _ = 1 / ((⌊a⌋₊ : ℝ)) - 1 / ((⌊b⌋₊ : ℝ)) := by
          have h := ErdosStraus.PrimeEstimates.sum_Ico_weight_differences
            (fun k : ℕ => (1 : ℝ) / (k : ℝ)) hMle
          simpa only [Nat.cast_add, Nat.cast_one] using h
      _ ≤ 1 / ((⌊a⌋₊ : ℝ)) := by
          have : (0 : ℝ) ≤ 1 / ((⌊b⌋₊ : ℝ)) := by positivity
          linarith
      _ ≤ 2 / a := by
          have hM2 : a / 2 ≤ (⌊a⌋₊ : ℝ) := by
            have h2 : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
            linarith
          have hMpos : (0 : ℝ) < (⌊a⌋₊ : ℝ) := by
            have : (3 : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hMa3
            linarith
          rw [div_le_div_iff₀ hMpos ha0]
          linarith
  have hloglb : 2 * Real.log (Real.log b / Real.log a) - 4 * mC / Real.log a ≤
      Real.log (Up a b) := by
    have h := abs_le.mp hS
    linarith [hlb, h2m, h4m]
  have hlogub : Real.log (Up a b) ≤
      2 * Real.log (Real.log b / Real.log a) + 4 * mC / Real.log a + 16 / a := by
    have h := abs_le.mp hS
    have h8 : (8 : ℝ) * (2 / a) = 16 / a := by ring
    linarith [hub, hsq, h8, h2m, h4m]
  have hUppos : 0 < Up a b := by
    unfold Up
    refine Finset.prod_pos fun p hp => ?_
    have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4 p hp
    have hlt : (2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hpos : (0 : ℝ) < 1 - 2 / (p : ℝ) := by linarith
    positivity
  have hRpos : 0 < Real.log b / Real.log a := div_pos hlogbpos hlogapos
  constructor
  · have hexp : Real.exp (2 * Real.log (Real.log b / Real.log a) + -(4 * mC / Real.log a)) ≤
        Up a b := by
      rw [← Real.exp_log hUppos]
      exact Real.exp_le_exp.mpr (by linarith [hloglb])
    rw [Real.exp_add, show (2 : ℝ) * Real.log (Real.log b / Real.log a) =
        Real.log (Real.log b / Real.log a) + Real.log (Real.log b / Real.log a) by ring,
      Real.exp_add, Real.exp_log hRpos] at hexp
    simpa only [sq] using hexp
  · have hexp : Up a b ≤
        Real.exp (2 * Real.log (Real.log b / Real.log a) + (4 * mC / Real.log a + 16 / a)) := by
      rw [← Real.exp_log hUppos]
      exact Real.exp_le_exp.mpr (by linarith [hlogub])
    rw [Real.exp_add, show (2 : ℝ) * Real.log (Real.log b / Real.log a) =
        Real.log (Real.log b / Real.log a) + Real.log (Real.log b / Real.log a) by ring,
      Real.exp_add, Real.exp_log hRpos] at hexp
    simpa only [sq] using hexp

/-! ### Limits -/

lemma tendsto_ux {u : ℝ} (hu : 0 < u) : Tendsto (fun x : ℝ => u * x) atTop atTop :=
  (tendsto_const_mul_atTop_of_pos hu).mpr tendsto_id

lemma tendsto_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => Real.exp (-(u * x))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_ux hu)

lemma tendsto_rA {u : ℝ} (hu : 0 < u) : Tendsto (fun x : ℝ => rA u x) atTop (𝓝 0) := by
  have h := (tendsto_exp_neg_mul hu).const_mul 2
  simpa [rA] using h

lemma tendsto_rA_div {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => rA u x / (u * x)) atTop (𝓝 0) := by
  have h := (tendsto_rA hu).mul (tendsto_inv_atTop_zero.comp (tendsto_ux hu))
  simpa [div_eq_mul_inv] using h

lemma tendsto_kf {u : ℝ} (hu : 0 < u) : Tendsto (fun x : ℝ => kf u x) atTop (𝓝 0) := by
  have hux := tendsto_ux hu
  have hrA1 : ∀ᶠ x in atTop, rA u x < 1 :=
    (tendsto_order.mp (tendsto_rA hu)).2 1 (by norm_num)
  have hsub : Tendsto (fun x : ℝ => u * x - rA u x) atTop atTop := by
    have hhalf : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (u * x)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (by norm_num)).mpr hux
    refine tendsto_atTop_mono' atTop ?_ hhalf
    filter_upwards [hrA1, hux.eventually_ge_atTop 2] with x h1 h2
    linarith
  have hA0 : Tendsto (fun x : ℝ => (u * x - rA u x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  have hA : Tendsto (fun x : ℝ => 4 * mC * (u * x - rA u x)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (4 * mC : ℝ))).mul hA0
  have hexp0 : Tendsto (fun x : ℝ => Real.exp (u * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hux
  have hinv2 : Tendsto (fun x : ℝ => (Real.exp (u * x))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp0
  have hneg := tendsto_exp_neg_mul hu
  have h2 : Tendsto (fun x : ℝ => (1 - Real.exp (-(u * x)))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hneg).inv₀ (by norm_num)
    simpa using h
  have hB : Tendsto (fun x : ℝ => 16 * (Real.exp (u * x))⁻¹ * (1 - Real.exp (-(u * x)))⁻¹)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (16 : ℝ)).mul hinv2).mul h2
    simpa using h
  have hAB : Tendsto (fun x : ℝ => 4 * mC * (u * x - rA u x)⁻¹ +
      16 * (Real.exp (u * x))⁻¹ * (1 - Real.exp (-(u * x)))⁻¹) atTop (𝓝 0) := by
    simpa using hA.add hB
  refine hAB.congr' ?_
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  unfold kf
  have hid2 : Real.exp (u * x) - 1 = Real.exp (u * x) * (1 - Real.exp (-(u * x))) := by
    have h : Real.exp (u * x) * Real.exp (-(u * x)) = 1 := by
      rw [← Real.exp_add, show u * x + -(u * x) = 0 by ring, Real.exp_zero]
    linarith
  rw [div_eq_mul_inv, div_eq_mul_inv, hid2, mul_inv]
  ring

lemma tendsto_Uf {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => Uf u x) atTop (𝓝 (((1 / 2 : ℝ) / u) ^ 2)) := by
  unfold Uf
  have hq := tendsto_rA_div hu
  have h1 : Tendsto (fun x : ℝ => ((1 - rA u x / (u * x)) ^ 2)⁻¹) atTop (𝓝 1) := by
    have hb := (tendsto_const_nhds (x := (1 : ℝ)).sub hq).pow 2
    have h := hb.inv₀ (by norm_num)
    simpa using h
  have h2 : Tendsto (fun x : ℝ => Real.exp (kf u x)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp (tendsto_kf hu)
    rwa [Real.exp_zero] at h
  have h := (tendsto_const_nhds (x := ((1 / 2 : ℝ) / u) ^ 2)).mul h1 |>.mul h2
  simpa using h

lemma tendsto_Lwf {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => Lwf u x) atTop (𝓝 (((1 / 2 : ℝ) / u) ^ 2)) := by
  unfold Lwf
  have hhalf : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).mpr tendsto_id
  have he1 : Tendsto (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hhalf
  have hdiv : Tendsto (fun x : ℝ => 4 * Real.exp (-((1 / 2 : ℝ) * x)) / x) atTop (𝓝 0) := by
    have h := (he1.const_mul 4).mul (tendsto_inv_atTop_zero.comp tendsto_id)
    simpa [div_eq_mul_inv] using h
  have hA : Tendsto (fun x : ℝ => (1 - 4 * Real.exp (-((1 / 2 : ℝ) * x)) / x) ^ 2)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hdiv).pow 2
  have hB : Tendsto (fun x : ℝ => Real.exp (-(kf u x))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto (-(0 : ℝ))).comp ((tendsto_kf hu).neg)
    rw [neg_zero, Real.exp_zero] at h
    exact h
  have hneg := tendsto_exp_neg_mul hu
  have hC : Tendsto (fun x : ℝ => 1 - 4 * Real.exp (-(u * x))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (hneg.const_mul 4)
  have h := (((tendsto_const_nhds (x := ((1 / 2 : ℝ) / u) ^ 2)).mul hA).mul hB).mul hC
  simpa using h

lemma tendsto_Gf {u : ℝ} (hu1 : u < 1) :
    Tendsto (fun x : ℝ => Gf u x) atTop (𝓝 (E * (u / (1 - u)) - 1)) := by
  unfold Gf
  have hthird : Tendsto (fun x : ℝ => (1 / 3 : ℝ) * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num)).mpr tendsto_id
  have h1 : Tendsto (fun x : ℝ => Real.exp (-((1 / 3 : ℝ) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hthird
  have hA : Tendsto (fun x : ℝ => 1 + 5 * Real.exp (-((1 / 3 : ℝ) * x)))
      atTop (𝓝 (1 + 5 * 0)) :=
    tendsto_const_nhds (x := (1 : ℝ)).add (h1.const_mul 5)
  have hux : Tendsto (fun x : ℝ => (1 - u) * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by linarith)).mpr tendsto_id
  have hB : Tendsto (fun x : ℝ => Real.log 12 / ((1 - u) * x)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.log 12)).mul (tendsto_inv_atTop_zero.comp hux)
    simpa [div_eq_mul_inv] using h
  have hC : Tendsto (fun x : ℝ => (1 - Real.log 12 / ((1 - u) * x))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)).sub hB).inv₀ (by norm_num)
    simpa using h
  have hnum : Tendsto (fun x : ℝ => E * (1 + 5 * Real.exp (-((1 / 3 : ℝ) * x))) * (u / (1 - u)))
      atTop (𝓝 (E * (1 + 5 * 0) * (u / (1 - u)))) :=
    (tendsto_const_nhds (x := E).mul hA).mul (tendsto_const_nhds (x := u / (1 - u)))
  have htot := (hnum.mul hC).sub (tendsto_const_nhds (x := (1 : ℝ)))
  simpa [div_eq_mul_inv] using htot

theorem Phif_tendsto : Tendsto Phif atTop (𝓝 Tval) := by
  have h1 := tendsto_Gf (u := (5 / 12 : ℝ)) (by norm_num)
  have h2 := tendsto_Uf (u := u1) (by norm_num [u1])
  have h3 := tendsto_Lwf (u := (5 / 12 : ℝ)) (by norm_num)
  have h4 := tendsto_Gf (u := u1) (by norm_num [u1])
  have h5 := tendsto_Uf (u := u0) (by norm_num [u0])
  have h6 := tendsto_Lwf (u := u1) (by norm_num [u1])
  have h := (h1.mul (h2.sub h3)).add (h4.mul (h5.sub h6))
  have hPh : Phif = fun x => Gf (5 / 12) x * (Uf u1 x - Lwf (5 / 12) x) +
      Gf u1 x * (Uf u0 x - Lwf u1 x) := rfl
  rw [hPh]
  exact h

theorem eventually_bundle :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      1000 ≤ x ∧ Gf u0 x ≤ 0 ∧ 0 ≤ Gf u1 x ∧ 0 ≤ Gf (5 / 12) x ∧ Phif x ≤ 9 / 50 := by
  have hPh : ∀ᶠ x in atTop, Phif x < 9 / 50 :=
    (tendsto_order.mp Phif_tendsto).2 (9 / 50) Tval_lt
  have hG0 : ∀ᶠ x in atTop, Gf u0 x < 0 := by
    have h := tendsto_Gf (u := u0) (by norm_num [u0])
    exact (tendsto_order.mp h).2 0 (by norm_num [u0, E])
  have hG1 : ∀ᶠ x in atTop, 0 < Gf u1 x := by
    have h := tendsto_Gf (u := u1) (by norm_num [u1])
    exact (tendsto_order.mp h).1 0 (by norm_num [u1, E])
  have hG2 : ∀ᶠ x in atTop, 0 < Gf (5 / 12) x := by
    have h := tendsto_Gf (u := (5 / 12 : ℝ)) (by norm_num)
    exact (tendsto_order.mp h).1 0 (by norm_num [E])
  have hall : ∀ᶠ x : ℝ in atTop,
      1000 ≤ x ∧ Gf u0 x ≤ 0 ∧ 0 ≤ Gf u1 x ∧ 0 ≤ Gf (5 / 12) x ∧ Phif x ≤ 9 / 50 := by
    filter_upwards [eventually_ge_atTop (1000 : ℝ), hG0, hG1, hG2, hPh] with
      x hx1 hx2 hx3 hx4 hx5
    exact ⟨hx1, le_of_lt hx2, le_of_lt hx3, le_of_lt hx4, le_of_lt hx5⟩
  exact Filter.eventually_atTop.mp hall



open ErdosStraus.PrimeEstimates.Mertens (primesUpTo mem_primesUpTo primeReciprocalSum mertensSecond mertensSecondConstant)

lemma filter_Icc_two (z : ℕ) : (Finset.Icc 2 z).filter Nat.Prime =
    ErdosStraus.PrimeEstimates.Mertens.primesUpTo z := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_primesUpTo]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hp, hle⟩
  · rintro ⟨hp, hle⟩
    exact ⟨⟨Nat.Prime.two_le hp, hle⟩, hp⟩

lemma A2_eq_vol (n z : ℕ) : A2 n z = GoldbachLateDensity.vol n z := by
  unfold A2 A1 GoldbachLateDensity.vol GoldbachLateDensity.factors
  rw [filter_Icc_two]

lemma mem_A3 {n p : ℕ} :
    p ∈ A3 n ↔ p.Prime ∧ ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p ∧ p ≤ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊ := by
  unfold A3
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, hp⟩, hlo⟩, hhi⟩
    exact ⟨hp, hlo, hhi⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hfl : 2 ≤ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊ := le_trans hp.two_le hhi
    have hn1 : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      norm_num [Real.zero_rpow] at hfl
    have hn1' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
    have hle12 : (n:ℝ)^(5/12 : ℝ) ≤ (n:ℝ)^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1' (by norm_num)
    have hs : ⌊(n:ℝ)^(1/2 : ℝ)⌋₊ = n.sqrt := by
      rw [← Real.sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]
    have hsqrt : p ≤ n.sqrt := by
      rw [← hs]
      exact le_trans hhi (Nat.floor_mono hle12)
    exact ⟨⟨⟨⟨hp.two_le, hsqrt⟩, hp⟩, hlo⟩, hhi⟩


lemma primesUpTo_succ_of_prime {p : ℕ} (hp : p.Prime) :
    primesUpTo p = insert p (primesUpTo (p - 1)) := by
  ext q
  simp only [mem_primesUpTo, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hqle⟩
    rcases eq_or_ne q p with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr ⟨hq, by omega⟩
  · rintro (rfl | ⟨hq, hqle⟩)
    · exact ⟨hp, le_rfl⟩
    · exact ⟨hq, by omega⟩

lemma factors_succ_of_prime (n p : ℕ) (hp : p.Prime) :
    GoldbachLateDensity.factors n p =
      if p ∣ n then GoldbachLateDensity.factors n (p - 1)
      else insert p (GoldbachLateDensity.factors n (p - 1)) := by
  have hpp := primesUpTo_succ_of_prime hp
  split_ifs with h
  · ext q
    simp only [GoldbachLateDensity.factors, Finset.mem_filter, hpp, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hnd⟩
      refine ⟨?_, hnd⟩
      rcases hq with rfl | hq
      · exact absurd h hnd
      · exact hq
    · rintro ⟨hq, hnd⟩
      exact ⟨Or.inr hq, hnd⟩
  · ext q
    simp only [GoldbachLateDensity.factors, Finset.mem_filter, hpp, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hnd⟩
      rcases hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hnd⟩
    · rintro (rfl | ⟨hq, hnd⟩)
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr hq, hnd⟩

lemma vol_succ_of_prime (n p : ℕ) (hp : p.Prime) :
    GoldbachLateDensity.vol n p = GoldbachLateDensity.vol n (p-1) *
      (if p ∣ n then 1 else (1 - 2/(p:ℝ))) := by
  have hfac := factors_succ_of_prime n p hp
  have hmem : p ∉ GoldbachLateDensity.factors n (p - 1) := by
    simp only [GoldbachLateDensity.factors, Finset.mem_filter, mem_primesUpTo, not_and, not_not]
    intro hle
    have := hp.two_le
    omega
  unfold GoldbachLateDensity.vol
  rw [hfac]
  split_ifs with h
  · ring
  · rw [Finset.prod_insert hmem]
    ring

lemma vol_eq_of_not_prime_succ (n k : ℕ) (hk : ¬ (k + 1).Prime) :
    GoldbachLateDensity.vol n k = GoldbachLateDensity.vol n (k + 1) := by
  have hpp : primesUpTo (k + 1) = primesUpTo k := by
    ext q
    simp only [mem_primesUpTo]
    constructor
    · rintro ⟨hq, hqle⟩
      refine ⟨hq, ?_⟩
      have hne : q ≠ k + 1 := fun hh => hk (hh ▸ hq)
      omega
    · rintro ⟨hq, hqle⟩
      exact ⟨hq, by omega⟩
  unfold GoldbachLateDensity.vol GoldbachLateDensity.factors
  rw [hpp]

lemma telescope (n a b : ℕ) (hab : a ≤ b) :
    GoldbachLateDensity.vol n a - GoldbachLateDensity.vol n b =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (GoldbachLateDensity.vol n (p-1) - GoldbachLateDensity.vol n p) := by
  have hmap : (Finset.Ico a b).map ⟨Nat.succ, Nat.succ_injective⟩ = Finset.Ioc a b := by
    ext p
    simp only [Finset.mem_map, Finset.mem_Ico, Finset.mem_Ioc]
    constructor
    · rintro ⟨k, ⟨hak, hkb⟩, hk⟩
      dsimp at hk
      omega
    · rintro ⟨hap, hpb⟩
      refine ⟨p - 1, ⟨by omega, by omega⟩, ?_⟩
      dsimp
      omega
  calc GoldbachLateDensity.vol n a - GoldbachLateDensity.vol n b
      = ∑ k ∈ Finset.Ico a b,
          (GoldbachLateDensity.vol n k - GoldbachLateDensity.vol n (k + 1)) :=
        (ErdosStraus.PrimeEstimates.sum_Ico_weight_differences
          (fun k => GoldbachLateDensity.vol n k) hab).symm
    _ = ∑ k ∈ Finset.Ico a b,
          (if (k + 1).Prime then
            (GoldbachLateDensity.vol n k - GoldbachLateDensity.vol n (k + 1)) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · rfl
        · exact sub_eq_zero.mpr (vol_eq_of_not_prime_succ n k hk)
    _ = ∑ p ∈ (Finset.Ico a b).map ⟨Nat.succ, Nat.succ_injective⟩,
          (if p.Prime then
            (GoldbachLateDensity.vol n (p - 1) - GoldbachLateDensity.vol n p) else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp
    _ = ∑ p ∈ Finset.Ioc a b,
          (if p.Prime then
            (GoldbachLateDensity.vol n (p - 1) - GoldbachLateDensity.vol n p) else 0) := by
        rw [hmap]
    _ = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
          (GoldbachLateDensity.vol n (p - 1) - GoldbachLateDensity.vol n p) :=
        (Finset.sum_filter _ _).symm

lemma m_nonneg (n p : ℕ) (hn : 64 ≤ n) (he : Even n) (hp : p.Prime) :
    0 ≤ GoldbachLateDensity.vol n (p-1) - GoldbachLateDensity.vol n p := by
  rw [vol_succ_of_prime n p hp]
  split_ifs with h
  · simp
  · have hv : 0 ≤ GoldbachLateDensity.vol n (p - 1) :=
      le_of_lt (GoldbachLateDensity.vol_pos n (p - 1) hn he)
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      by_contra hlt
      have hpe : p = 2 := by omega
      subst hpe
      exact h (even_iff_two_dvd.mp he)
    have hkey : GoldbachLateDensity.vol n (p - 1) -
        GoldbachLateDensity.vol n (p - 1) * (1 - 2 / (p : ℝ)) =
        GoldbachLateDensity.vol n (p - 1) * (2 / (p : ℝ)) := by ring
    rw [hkey]
    exact mul_nonneg hv (div_nonneg (by norm_num) (Nat.cast_nonneg p))


private lemma prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h1a : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1s : ∀ i ∈ s, f i ≤ g i := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih h0s h1s
    have hP0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
    have hQ0 : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg fun i hi =>
      le_trans (h0s i hi) (h1s i hi)
    exact mul_le_mul h1a ih' hP0 (le_trans h0a h1a)

private lemma prod_le_one_of_nonneg {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_of_nonneg h0 h1

private lemma mem_sdiff_primesUpTo {a b : ℝ} {p : ℕ}
    (hp : p ∈ primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊) : p.Prime ∧ ⌊a⌋₊ < p := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
  have hpr := (mem_primesUpTo.mp h1).1
  refine ⟨hpr, ?_⟩
  by_contra hle
  exact h2 (mem_primesUpTo.mpr ⟨hpr, Nat.le_of_not_lt hle⟩)

private lemma one_sub_two_div_nonneg {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ (1:ℝ) - 2 / (p:ℝ) := by
  have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have h : (2:ℝ) / (p:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp0]
    linarith
  linarith

lemma ratio_eq (n : ℕ) (a b : ℝ) (ha : 3 ≤ a) (hab : a ≤ b) :
    GoldbachLateDensity.vol n ⌊a⌋₊ = Up a b *
      (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊b⌋₊ \
          ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
        ((1:ℝ) - 2/(p:ℝ))) * GoldbachLateDensity.vol n ⌊b⌋₊ := by
  set S := primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊
  have hfa : 3 ≤ ⌊a⌋₊ := by
    have h := Nat.floor_mono ha
    norm_num at h
    exact h
  have hS : ∀ p ∈ S, 4 ≤ p := by
    intro p hp
    have h := (mem_sdiff_primesUpTo hp).2
    omega
  have hne : ∀ p ∈ S, ((1:ℝ) - 2 / (p:ℝ)) ≠ 0 := by
    intro p hp
    have hp4 := hS p hp
    have hpR : (4:ℝ) ≤ p := by exact_mod_cast hp4
    have hp0 : (0:ℝ) < p := by linarith
    have h : (2:ℝ) / (p:ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hp0]
      linarith
    linarith
  have hP : Up a b * ∏ p ∈ S, ((1:ℝ) - 2 / (p:ℝ)) = 1 := by
    have hUp : Up a b = (∏ p ∈ S, ((1:ℝ) - 2 / (p:ℝ)))⁻¹ := by
      unfold Up
      exact Finset.prod_inv_distrib _
    rw [hUp, inv_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.mpr hne
  have hsub : GoldbachLateDensity.factors n ⌊a⌋₊ ⊆ GoldbachLateDensity.factors n ⌊b⌋₊ := by
    intro p hp
    obtain ⟨hh, hnd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mem_primesUpTo.mpr ⟨(mem_primesUpTo.mp hh).1,
      (mem_primesUpTo.mp hh).2.trans (Nat.floor_mono hab)⟩, hnd⟩
  have hset : GoldbachLateDensity.factors n ⌊b⌋₊ \ GoldbachLateDensity.factors n ⌊a⌋₊ =
      S.filter (fun p => ¬ p ∣ n) := by
    ext p
    simp only [GoldbachLateDensity.factors, Finset.mem_sdiff, Finset.mem_filter, mem_primesUpTo, S]
    constructor
    · rintro ⟨⟨hh, hnd⟩, hl⟩
      exact ⟨⟨hh, fun h => hl ⟨h, hnd⟩⟩, hnd⟩
    · rintro ⟨⟨hh, hl⟩, hnd⟩
      exact ⟨⟨hh, hnd⟩, fun h => hl h.1⟩
  have hvol : GoldbachLateDensity.vol n ⌊b⌋₊ = GoldbachLateDensity.vol n ⌊a⌋₊ *
      ∏ p ∈ S.filter (fun p => ¬ p ∣ n), ((1:ℝ) - 2 / (p:ℝ)) := by
    have hprod := Finset.prod_sdiff (f := fun p : ℕ => (1:ℝ) - 2 / (p:ℝ)) hsub
    rw [hset] at hprod
    unfold GoldbachLateDensity.vol
    rw [← hprod]
    ring
  have hsplit : ∏ p ∈ S, ((1:ℝ) - 2 / (p:ℝ)) =
      (∏ p ∈ S.filter (fun p => p ∣ n), ((1:ℝ) - 2 / (p:ℝ))) *
      (∏ p ∈ S.filter (fun p => ¬ p ∣ n), ((1:ℝ) - 2 / (p:ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => p ∣ n) _).symm
  calc GoldbachLateDensity.vol n ⌊a⌋₊
      = 1 * GoldbachLateDensity.vol n ⌊a⌋₊ := by ring
    _ = (Up a b * ∏ p ∈ S, ((1:ℝ) - 2 / (p:ℝ))) *
        GoldbachLateDensity.vol n ⌊a⌋₊ := by rw [hP]
    _ = Up a b * (∏ p ∈ S.filter (fun p => p ∣ n), ((1:ℝ) - 2 / (p:ℝ))) *
        (GoldbachLateDensity.vol n ⌊a⌋₊ *
          ∏ p ∈ S.filter (fun p => ¬ p ∣ n), ((1:ℝ) - 2 / (p:ℝ))) := by
        rw [hsplit]; ring
    _ = Up a b * (∏ p ∈ S.filter (fun p => p ∣ n), ((1:ℝ) - 2 / (p:ℝ))) *
        GoldbachLateDensity.vol n ⌊b⌋₊ := by rw [hvol]

lemma corr_le_one (n : ℕ) (a b : ℝ) (ha : 3 ≤ a) :
    ∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊b⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
      ((1:ℝ) - 2/(p:ℝ)) ≤ 1 := by
  have hfa : 3 ≤ ⌊a⌋₊ := by
    have h := Nat.floor_mono ha
    norm_num at h
    exact h
  have key0 : ∀ p ∈ (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
      (0:ℝ) ≤ 1 - 2 / (p:ℝ) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have h := (mem_sdiff_primesUpTo hpS).2
    have hfa' := hfa
    have hp3 : 3 ≤ p := by omega
    exact one_sub_two_div_nonneg hp3
  have key : ∀ p ∈ (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
      ((1:ℝ) - 2 / (p:ℝ)) ≤ 1 := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have h := (mem_sdiff_primesUpTo hpS).2
    have : (0:ℝ) ≤ 2 / (p:ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg p)
    linarith
  calc ∏ p ∈ (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
        ((1:ℝ) - 2 / (p:ℝ))
      ≤ ∏ _p ∈ (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n), (1:ℝ) :=
        prod_le_prod_of_nonneg key0 key
    _ = 1 := by simp


private lemma card_le_two_of_big (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ)
    (hT : ∀ q ∈ T, q.Prime ∧ q ∣ n) (hbig : ∀ q ∈ T, (n:ℝ)^(1/3 : ℝ) < (q:ℝ)) :
    T.card ≤ 2 := by
  by_contra hgt
  have h3 : 2 < T.card := by omega
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp h3
  have hsub : ({q1, q2, q3} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    have hq' : q = q1 ∨ q = q2 ∨ q = q3 := by simpa using hq
    rcases hq' with h | h | h
    · rw [h]
      exact Nat.mem_primeFactors.mpr ⟨(hT q1 hq1).1, (hT q1 hq1).2, hn⟩
    · rw [h]
      exact Nat.mem_primeFactors.mpr ⟨(hT q2 hq2).1, (hT q2 hq2).2, hn⟩
    · rw [h]
      exact Nat.mem_primeFactors.mpr ⟨(hT q3 hq3).1, (hT q3 hq3).2, hn⟩
  have hn1 : q1 ∉ ({q2, q3} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  have hn2 : q2 ∉ ({q3} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact h23
  have hdvd : q1 * (q2 * q3) ∣ n := by
    have h := Finset.prod_dvd_prod_of_subset ({q1, q2, q3} : Finset ℕ) n.primeFactors
      (fun q => q) hsub
    rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_singleton] at h
    exact h.trans (Nat.prod_primeFactors_dvd n)
  have hle : q1 * (q2 * q3) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have hleR : (q1:ℝ) * ((q2:ℝ) * (q3:ℝ)) ≤ (n:ℝ) := by exact_mod_cast hle
  have hb1 := hbig q1 hq1
  have hb2 := hbig q2 hq2
  have hb3 := hbig q3 hq3
  have hnR : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : 0 < (n:ℝ)^(1/3 : ℝ) := Real.rpow_pos_of_pos hnR _
  have hcube : ((n:ℝ)^(1/3 : ℝ))^3 = (n:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have s1 : ((n:ℝ)^(1/3 : ℝ)) * ((n:ℝ)^(1/3 : ℝ)) < (q1:ℝ) * (q2:ℝ) :=
    mul_lt_mul hb1 (le_of_lt hb2) hc (Nat.cast_nonneg q1)
  have s2 : (((n:ℝ)^(1/3 : ℝ)) * ((n:ℝ)^(1/3 : ℝ))) * ((n:ℝ)^(1/3 : ℝ)) <
      ((q1:ℝ) * (q2:ℝ)) * (q3:ℝ) :=
    mul_lt_mul s1 (le_of_lt hb3) (by positivity) (by positivity)
  linarith

private lemma one_sub_prod_le_sum :
    ∀ (T : Finset ℕ), (∀ p ∈ T, 0 ≤ (1:ℝ) - 2 / (p:ℝ)) →
      1 - ∏ p ∈ T, ((1:ℝ) - 2 / (p:ℝ)) ≤ ∑ p ∈ T, 2 / (p:ℝ) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp
  | insert a s ha ih =>
    intro h0
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h0a : 0 ≤ (1:ℝ) - 2 / (a:ℝ) := h0 a (Finset.mem_insert_self a s)
    have h0s : ∀ p ∈ s, 0 ≤ (1:ℝ) - 2 / (p:ℝ) := fun p hp => h0 p (Finset.mem_insert_of_mem hp)
    have ih' := ih h0s
    have hP0 : 0 ≤ ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ)) := Finset.prod_nonneg h0s
    have hP1 : ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ)) ≤ 1 :=
      prod_le_one_of_nonneg h0s fun p hp => by
        have h1 := h0s p hp
        have h2 : (0:ℝ) ≤ 2 / (p:ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg p)
        linarith
    have hga : (0:ℝ) ≤ 2 / (a:ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg a)
    have hmul : (2 / (a:ℝ)) * ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ)) ≤ 2 / (a:ℝ) := by
      rw [mul_comm]
      exact mul_le_of_le_one_left hga hP1
    have key : 1 - ((1:ℝ) - 2 / (a:ℝ)) * ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ)) =
        (1 - ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ))) +
          (2 / (a:ℝ)) * ∏ p ∈ s, ((1:ℝ) - 2 / (p:ℝ)) := by ring
    rw [key]
    linarith

lemma corr_ge (n : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (h1 : (n:ℝ)^(1/3 : ℝ) ≤ a)
    (hn : n ≠ 0) :
    1 - 4 / a ≤ ∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊b⌋₊ \
        ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n),
      ((1:ℝ) - 2/(p:ℝ)) := by
  set T := (primesUpTo ⌊b⌋₊ \ primesUpTo ⌊a⌋₊).filter (fun p => p ∣ n)
  have ha0 : (0:ℝ) < a := by linarith
  have hfa : 2 ≤ ⌊a⌋₊ := by
    have h := Nat.floor_mono ha
    norm_num at h
    exact h
  have hmem : ∀ p ∈ T, p.Prime ∧ p ∣ n ∧ ⌊a⌋₊ < p := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hdn := (Finset.mem_filter.mp hp).2
    have h := mem_sdiff_primesUpTo hpS
    exact ⟨h.1, hdn, h.2⟩
  have hbig : ∀ p ∈ T, (n:ℝ)^(1/3 : ℝ) < (p:ℝ) := by
    intro p hp
    have h := (hmem p hp).2.2
    have h1' : ((⌊a⌋₊ : ℕ) : ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast h
    have h2 := Nat.lt_floor_add_one a
    linarith
  have halt : ∀ p ∈ T, a < (p:ℝ) := by
    intro p hp
    have h := (hmem p hp).2.2
    have h1' : ((⌊a⌋₊ : ℕ) : ℝ) + 1 ≤ (p:ℝ) := by exact_mod_cast h
    have h2 := Nat.lt_floor_add_one a
    linarith
  have hcard : T.card ≤ 2 :=
    card_le_two_of_big n hn T (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1⟩) hbig
  have h0 : ∀ p ∈ T, (0:ℝ) ≤ 1 - 2 / (p:ℝ) := by
    intro p hp
    have h := (hmem p hp).2.2
    have hp3 : 3 ≤ p := by omega
    exact one_sub_two_div_nonneg hp3
  have hstep1 : 1 - ∏ p ∈ T, ((1:ℝ) - 2 / (p:ℝ)) ≤ ∑ p ∈ T, 2 / (p:ℝ) :=
    one_sub_prod_le_sum T h0
  have hstep2 : ∑ p ∈ T, 2 / (p:ℝ) ≤ (T.card : ℝ) * (2 / a) := by
    calc ∑ p ∈ T, 2 / (p:ℝ) ≤ ∑ _p ∈ T, (2:ℝ) / a := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hb := halt p hp
          have hp0 : (0:ℝ) < p := by linarith
          rw [div_le_div_iff₀ hp0 ha0]
          linarith
      _ = (T.card : ℝ) * (2 / a) := by simp
  have hcardR : (T.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have h2a : (0:ℝ) ≤ 2 / a := div_nonneg (by norm_num) (le_of_lt ha0)
  have h3 : (T.card : ℝ) * (2 / a) ≤ 2 * (2 / a) := mul_le_mul_of_nonneg_right hcardR h2a
  have h4 : (2:ℝ) * (2 / a) = 4 / a := by ring
  linarith


private lemma factor_eq (q : ℕ) (hq : (4:ℝ) < (q:ℝ)) :
    ((1:ℝ) - 1 / ((q:ℝ) - 1))⁻¹ = 1 + 1 / ((q:ℝ) - 2) := by
  have h1 : (0:ℝ) < (q:ℝ) - 1 := by linarith
  have h2 : (0:ℝ) < (q:ℝ) - 2 := by linarith
  have e1 : (1:ℝ) - 1 / ((q:ℝ) - 1) = ((q:ℝ) - 2) / ((q:ℝ) - 1) := by
    field_simp [ne_of_gt h1]
    ring
  rw [e1, inv_div]
  field_simp [ne_of_gt h2]
  ring

lemma Cf_le (n p : ℕ) (hn : 64 ≤ n) (hlo : ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p) :
    Cf n p ≤ 1 + 5 / (n:ℝ)^(1/3 : ℝ) := by
  set c := (n:ℝ)^(1/3 : ℝ)
  have hnR : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc0 : 0 < c := Real.rpow_pos_of_pos hn0 _
  have hcube : c ^ 3 = (n:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hc4 : 4 ≤ c := by
    by_contra hlt
    have h1 : c < 4 := lt_of_not_ge hlt
    have e1 : c * c < 4 * 4 := mul_lt_mul h1 (le_of_lt h1) hc0 (by norm_num)
    have e2 : c * c * c < (4 * 4) * 4 := mul_lt_mul e1 (le_of_lt h1) hc0 (by positivity)
    have e3 : c ^ 3 < 4 ^ 3 := by
      have g1 : c ^ 3 = c * c * c := by ring
      have g2 : (4:ℝ) ^ 3 = (4 * 4) * 4 := by ring
      linarith
    linarith
  have hpc : c < (p:ℝ) := (Nat.floor_lt (le_of_lt hc0)).mp hlo
  set T := (Finset.Icc (2 : ℕ) n).filter (fun q => Nat.Prime q ∧ q ∣ n ∧ p ≤ q)
  have hmem : ∀ q ∈ T, q.Prime ∧ q ∣ n ∧ p ≤ q := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have hbig : ∀ q ∈ T, c < (q:ℝ) := by
    intro q hq
    have h := (hmem q hq).2.2
    have h1 : (p:ℝ) ≤ (q:ℝ) := by exact_mod_cast h
    linarith
  have hcard : T.card ≤ 2 :=
    card_le_two_of_big n (by omega) T (fun q hq => ⟨(hmem q hq).1, (hmem q hq).2.1⟩) hbig
  have hfeq : ∀ q ∈ T, ((1:ℝ) - 1 / ((q:ℝ) - 1))⁻¹ = 1 + 1 / ((q:ℝ) - 2) := by
    intro q hq
    exact factor_eq q (by linarith [hbig q hq])
  have h0 : ∀ q ∈ T, (0:ℝ) ≤ ((1:ℝ) - 1 / ((q:ℝ) - 1))⁻¹ := by
    intro q hq
    rw [hfeq q hq]
    have : (0:ℝ) < (q:ℝ) - 2 := by linarith [hbig q hq]
    have : (0:ℝ) ≤ 1 / ((q:ℝ) - 2) := div_nonneg (by norm_num) (le_of_lt this)
    linarith
  have hle : ∀ q ∈ T, ((1:ℝ) - 1 / ((q:ℝ) - 1))⁻¹ ≤ 1 + 2 / c := by
    intro q hq
    rw [hfeq q hq]
    have hq2 : (0:ℝ) < (q:ℝ) - 2 := by linarith [hbig q hq]
    have hq2' : c / 2 ≤ (q:ℝ) - 2 := by linarith [hbig q hq]
    have h1 : 1 / ((q:ℝ) - 2) ≤ 2 / c := by
      rw [div_le_div_iff₀ hq2 hc0]
      linarith
    linarith
  have hsq : (1 + 2 / c) ^ 2 ≤ 1 + 5 / c := by
    have hc2 : 0 < c ^ 2 := by positivity
    have h : (1 + 2 / c) ^ 2 = (c + 2) ^ 2 / c ^ 2 := by
      field_simp [ne_of_gt hc0]
    rw [h, div_le_iff₀ hc2]
    have h2 : (1 + 5 / c) * c ^ 2 = c ^ 2 + 5 * c := by
      field_simp [ne_of_gt hc0]
    rw [h2]
    nlinarith
  have hbase : (1:ℝ) ≤ 1 + 2 / c := by
    have : (0:ℝ) ≤ 2 / c := div_nonneg (by norm_num) (le_of_lt hc0)
    linarith
  unfold Cf
  calc ∏ x6 ∈ (Finset.Icc (2 : ℕ) n).filter (fun q => Nat.Prime q ∧ q ∣ n ∧ p ≤ q),
        ((1 : ℝ) - (1 : ℝ) / ((↑x6 : ℝ) - (1 : ℝ)))⁻¹
      ≤ ∏ _q ∈ T, (1 + 2 / c) := prod_le_prod_of_nonneg h0 hle
    _ = (1 + 2 / c) ^ T.card := by simp
    _ ≤ (1 + 2 / c) ^ 2 := pow_le_pow_right₀ hbase hcard
    _ ≤ 1 + 5 / c := hsq


private lemma cast_div_ge (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / (b:ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have hbR : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have hmodR : ((a % b : ℕ) : ℝ) ≤ (b:ℝ) := by
    exact_mod_cast (le_of_lt (Nat.mod_lt a hb))
  have hq : (a:ℝ) = ((a / b : ℕ) : ℝ) * (b:ℝ) + ((a % b : ℕ) : ℝ) := by
    have h := Nat.div_add_mod a b
    have h' : (b:ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) = (a:ℝ) := by exact_mod_cast h
    linarith
  have h2 : (a:ℝ) ≤ (((a / b : ℕ) : ℝ) + 1) * (b:ℝ) := by linarith
  have h3 : (a:ℝ) / (b:ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := (div_le_iff₀ hbR).mpr h2
  linarith

lemma Af_ge (n p : ℕ) (hn : 64 ≤ n) (hp : p ≤ n.sqrt) :
    (n:ℝ) / (12 * (p:ℝ)) ≤ (Af n p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hpp0
  · simp [Af]
  · have hpp : p * p ≤ n := Nat.le_sqrt.mp hp
    have hnR : (64:ℝ) ≤ n := by exact_mod_cast hn
    have hppR : (p:ℝ) * (p:ℝ) ≤ (n:ℝ) := by exact_mod_cast hpp
    have h3pR : 3 * (p:ℝ) + 1 ≤ (n:ℝ) := by
      rcases le_or_gt 4 p with h4 | h4
      · have h4R : (4:ℝ) ≤ p := by exact_mod_cast h4
        nlinarith
      · have h4R : (p:ℝ) ≤ 3 := by exact_mod_cast (by omega : p ≤ 3)
        linarith
    have h3p : 3 * p + 1 ≤ n := by exact_mod_cast h3pR
    have h1 : n + 2 + 3 * p - 1 = n + 1 + 3 * p := by omega
    have hdiv : (n + 1) / (3 * p) + 1 ≤ 2 * n / (3 * p) := by
      have hle : (n + 1) + 3 * p ≤ 2 * n := by omega
      have h := Nat.div_le_div_right (c := 3 * p) hle
      rwa [Nat.add_div_right (n + 1) (by omega : 0 < 3 * p)] at h
    have hle' : (n + 1) / (3 * p) ≤ 2 * n / (3 * p) := by omega
    have hAf : Af n p = 2 * n / (3 * p) - (n + 1) / (3 * p) := by
      unfold Af
      rw [h1, Nat.add_div_right (n + 1) (by omega : 0 < 3 * p)]
      omega
    have hpR : (0:ℝ) < p := by exact_mod_cast hpp0
    have hkey : 12 * (p:ℝ) + 4 ≤ 3 * (n:ℝ) := by
      rcases le_or_gt 16 p with h16 | h16
      · have h16R : (16:ℝ) ≤ p := by exact_mod_cast h16
        nlinarith
      · have h16R : (p:ℝ) ≤ 15 := by exact_mod_cast (by omega : p ≤ 15)
        linarith
    have hlow : (2 * (n:ℝ)) / (3 * (p:ℝ)) - 1 ≤ ((2 * n / (3 * p) : ℕ) : ℝ) := by
      have h := cast_div_ge (2 * n) (3 * p) (by omega)
      simpa [Nat.cast_mul] using h
    have hup : (((n + 1) / (3 * p) : ℕ) : ℝ) ≤ ((n:ℝ) + 1) / (3 * (p:ℝ)) := by
      have h := Nat.cast_div_le (α := ℝ) (m := n + 1) (n := 3 * p)
      simpa [Nat.cast_mul] using h
    have hstep : (n:ℝ) / (12 * (p:ℝ)) ≤
        (2 * (n:ℝ)) / (3 * (p:ℝ)) - 1 - ((n:ℝ) + 1) / (3 * (p:ℝ)) := by
      have h12 : (0:ℝ) < 12 * p := by positivity
      have h3 : (0:ℝ) < 3 * p := by positivity
      have e : (2 * (n:ℝ)) / (3 * (p:ℝ)) - 1 - ((n:ℝ) + 1) / (3 * (p:ℝ)) =
          ((n:ℝ) - 1 - 3 * (p:ℝ)) / (3 * (p:ℝ)) := by
        field_simp [ne_of_gt h3]
        ring
      rw [e, div_le_div_iff₀ h12 h3]
      have hmul : 0 ≤ (p:ℝ) * (3 * (n:ℝ) - 12 * (p:ℝ) - 4) :=
        mul_nonneg (le_of_lt hpR) (by linarith)
      nlinarith
    have hAfcast : (Af n p : ℝ) =
        ((2 * n / (3 * p) : ℕ) : ℝ) - (((n + 1) / (3 * p) : ℕ) : ℝ) := by
      rw [hAf, Nat.cast_sub hle']
    rw [hAfcast]
    linarith

lemma exp_gamma_le : Real.exp Real.eulerMascheroniConstant ≤ E := by
  have hg := SmallRangeInputs.MertensGamma.gamma_bounds.2
  have h1 : Real.exp Real.eulerMascheroniConstant ≤ Real.exp (0.57721568:ℝ) :=
    Real.exp_le_exp.mpr hg
  refine le_trans h1 ?_
  have h2 := Real.exp_bound' (x := (0.57721568:ℝ)) (by norm_num) (by norm_num) (n := 12) (by norm_num)
  have h3 : (∑ m ∈ Finset.range 12, (0.57721568:ℝ) ^ m / (Nat.factorial m : ℝ)) +
      (0.57721568:ℝ) ^ 12 * (12 + 1) / ((Nat.factorial 12 : ℝ) * 12) ≤ 1782 / 1000 := by
    norm_num [Finset.sum_range_succ]
  unfold E
  linarith


/-! ### Main assembly -/

lemma vol_nonneg' (n z : ℕ) : 0 ≤ GoldbachLateDensity.vol n z := by
  unfold GoldbachLateDensity.vol
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _
  · apply Finset.prod_nonneg
    intro p hp
    have hp2 : 2 ≤ p := (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp
      (Finset.mem_filter.mp hp).1).1.two_le
    have hpR : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
    have hpp : (0:ℝ) < (p:ℝ) := by linarith
    have : (2:ℝ) / (p:ℝ) ≤ 1 := by
      rw [div_le_iff₀ hpp]
      linarith
    linarith

lemma Cf_nonneg (n p : ℕ) (hn : 64 ≤ n) (hlo : ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p) : 0 ≤ Cf n p := by
  unfold Cf
  apply Finset.prod_nonneg
  intro q hq
  have hq' := Finset.mem_filter.mp hq
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hcube : ((n:ℝ)^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hp4 : (4:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h1 : ((n:ℝ)^(1/3:ℝ))^3 < (4:ℝ)^3 := by
      exact pow_lt_pow_left₀ hlt (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/3:ℝ)) (by norm_num : (3:ℕ) ≠ 0)
    linarith [hn64]
  have hfl : 4 ≤ ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ := Nat.le_floor hp4
  have hp5 : 5 ≤ p := by omega
  have hq5 : (5:ℝ) ≤ (q:ℝ) := by exact_mod_cast (le_trans hp5 hq'.2.2.2)
  have hq1 : (1:ℝ) < (q:ℝ) - 1 := by linarith
  have : (0:ℝ) < 1 - 1 / ((q:ℝ) - 1) := by
    have : (1:ℝ) / ((q:ℝ) - 1) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  positivity

lemma summand_eq (n p : ℕ) :
    2 * A4 n p - (A2 n (p-1) - A2 n p) =
      (A2 n (p-1) - A2 n p) *
        (Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) / Real.log (Af n p : ℝ) - 1) := by
  unfold A4 Af Cf
  rw [div_div_eq_mul_div]
  ring

lemma factor_le (n p : ℕ) (u : ℝ) (hn : 64 ≤ n) (hx : 1000 ≤ Real.log (n:ℝ))
    (hu : (1:ℝ)/3 ≤ u) (hu12 : u ≤ (1/2 : ℝ))
    (hp : p.Prime) (hlo : ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p) (hhi : p ≤ ⌊(n:ℝ)^u⌋₊) :
    Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) / Real.log (Af n p : ℝ) - 1 ≤
      Gf u (Real.log (n:ℝ)) := by
  have hpos : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hx
    · exact_mod_cast h
  have hn1 : (1:ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hpsqrt : p ≤ n.sqrt := by
    have hle : p ≤ ⌊(n:ℝ)^(1/2:ℝ)⌋₊ :=
      hhi.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 hu12))
    rwa [← Real.sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt] at hle
  have hAf := Af_ge n p hn hpsqrt
  have hlogAf : Real.log ((n:ℝ) / (12 * (p:ℝ))) ≤ Real.log (Af n p : ℝ) :=
    Real.log_le_log (div_pos hpos (mul_pos (by norm_num) (by exact_mod_cast hp.pos))) hAf
  have hlogp : Real.log (p:ℝ) ≤ u * Real.log (n:ℝ) := by
    have hple : (p:ℝ) ≤ (n:ℝ)^u := (Nat.le_floor_iff (by positivity)).mp hhi
    calc Real.log (p:ℝ) ≤ Real.log ((n:ℝ)^u) := Real.log_le_log (by exact_mod_cast hp.pos) hple
      _ = u * Real.log (n:ℝ) := Real.log_rpow hpos u
  have hlog12 : Real.log (12:ℝ) ≤ 11 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)
    linarith
  have hden : 0 < (1 - u) * Real.log (n:ℝ) - Real.log 12 := by nlinarith
  have hlogAf2 : (1 - u) * Real.log (n:ℝ) - Real.log 12 ≤ Real.log (Af n p : ℝ) := by
    have h1 : Real.log ((n:ℝ) / (12 * (p:ℝ))) = Real.log (n:ℝ) - Real.log 12 - Real.log (p:ℝ) := by
      rw [Real.log_div (by linarith : (n:ℝ) ≠ 0) (mul_ne_zero (by norm_num) (by exact_mod_cast hp.ne_zero)),
        Real.log_mul (by norm_num) (by exact_mod_cast hp.ne_zero)]
      ring
    linarith
  have hE : 0 ≤ E := by unfold E; norm_num
  have hCf := Cf_le n p hn hlo
  have hCf0 := Cf_nonneg n p hn hlo
  have hlogp0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hnum0 : 0 ≤ Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) := by
    positivity
  have hstep1 : Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) ≤
      E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) := by
    have he : Real.exp Real.eulerMascheroniConstant ≤ E := exp_gamma_le
    have h1 : Real.exp Real.eulerMascheroniConstant * Cf n p ≤ E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) :=
      mul_le_mul he hCf hCf0 (by unfold E; norm_num)
    have hpos' : 0 ≤ 1 + 5 / (n:ℝ)^(1/3:ℝ) := by
      have : 0 ≤ 5 / (n:ℝ)^(1/3:ℝ) := div_nonneg (by norm_num) (by positivity)
      linarith
    exact mul_le_mul h1 hlogp hlogp0 (mul_nonneg hE hpos')
  have hnum : 0 ≤ E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) := by
    have h1 : 0 ≤ 1 + 5 / (n:ℝ)^(1/3:ℝ) := by
      have : 0 ≤ 5 / (n:ℝ)^(1/3:ℝ) := div_nonneg (by norm_num) (by positivity)
      linarith
    have h2 : 0 ≤ u * Real.log (n:ℝ) := by nlinarith [hx, hu]
    exact mul_nonneg (mul_nonneg hE h1) h2
  have hstep2 : E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) / Real.log (Af n p : ℝ) ≤
      E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) /
        ((1 - u) * Real.log (n:ℝ) - Real.log 12) :=
    div_le_div_of_nonneg_left hnum hden hlogAf2
  have hlogAfpos : 0 < Real.log (Af n p : ℝ) := by linarith [hden, hlogAf2]
  have hstep3 : Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) / Real.log (Af n p : ℝ) ≤
      E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) /
        ((1 - u) * Real.log (n:ℝ) - Real.log 12) :=
    le_trans (div_le_div_of_nonneg_right hstep1 (by linarith [hden, hlogAf2])) hstep2
  have hrpow : (n:ℝ)^(1/3:ℝ) = Real.exp ((1/3:ℝ) * Real.log (n:ℝ)) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have h5 : (5:ℝ) / (n:ℝ)^(1/3:ℝ) = 5 * Real.exp (-(1 / 3) * Real.log (n:ℝ)) := by
    rw [hrpow, div_eq_mul_inv, ← Real.exp_neg]
    ring
  have hEq : E * (1 + 5 / (n:ℝ)^(1/3:ℝ)) * (u * Real.log (n:ℝ)) /
        ((1 - u) * Real.log (n:ℝ) - Real.log 12) =
      E * (1 + 5 * Real.exp (-(1 / 3) * Real.log (n:ℝ))) * (u / (1 - u)) /
        (1 - Real.log 12 / ((1 - u) * Real.log (n:ℝ))) := by
    rw [h5]
    have h1u : (1:ℝ) - u ≠ 0 := by linarith
    have hden2 : (1 - u) * Real.log (n:ℝ) - Real.log 12 ≠ 0 := by linarith
    have hden3 : 1 - Real.log 12 / ((1 - u) * Real.log (n:ℝ)) ≠ 0 := by
      have : Real.log 12 / ((1 - u) * Real.log (n:ℝ)) < 1 := by
        rw [div_lt_one (by nlinarith [hx, hu])]
        linarith
      linarith
    field_simp
  unfold Gf
  linarith


lemma exp_neg_le_quarter {c : ℝ} (hc : 3 ≤ c) : Real.exp (-c) ≤ 1 / 4 := by
  have hlog4 : Real.log (4:ℝ) ≤ 3 := by
    have h1 : Real.log (4:ℝ) = 2 * Real.log 2 := by
      have : (4:ℝ) = (2:ℝ)^(2:ℕ) := by norm_num
      rw [this, Real.log_pow]
      norm_num
    rw [h1]
    have := Real.log_two_lt_d9
    linarith
  have : Real.exp (-c) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
  have : Real.exp (-Real.log (4:ℝ)) = 1/4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  linarith

lemma ratio_upper (n : ℕ) (u : ℝ) (hn : 64 ≤ n) (hx : 1000 ≤ Real.log (n:ℝ))
    (hu : (1:ℝ)/3 ≤ u) (hu12 : u ≤ (1/2 : ℝ)) :
    GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊ ≤ Uf u (Real.log (n:ℝ)) * GoldbachLateDensity.vol n n.sqrt := by
  have hpos : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hx
    · exact_mod_cast h
  have hn1 : (1:ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hux : 300 ≤ u * Real.log (n:ℝ) := by nlinarith
  have ha : 3 ≤ (n:ℝ)^u := by
    have : (n:ℝ)^u = Real.exp (u * Real.log (n:ℝ)) := by rw [Real.rpow_def_of_pos hpos, mul_comm]
    rw [this]
    have := Real.add_one_le_exp (u * Real.log (n:ℝ))
    linarith
  have hab : (n:ℝ)^u ≤ (n:ℝ)^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hu12
  have hratio := ratio_eq n ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ha hab
  have hsqrt : ⌊(n:ℝ)^(1/2 : ℝ)⌋₊ = n.sqrt := by
    rw [← Real.sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]
  rw [hsqrt] at hratio
  have hcorr := corr_le_one n ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ha
  rw [hsqrt] at hcorr
  have hUp := (Up_bounds ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ha hab).2
  have hUp0 : 0 ≤ Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) := by
    unfold Up
    refine Finset.prod_nonneg fun p hp => ?_
    have hsd := Finset.mem_sdiff.mp hp
    have hpm := ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp hsd.1
    have hgt : ⌊(n:ℝ)^u⌋₊ < p := by
      by_contra hle
      exact hsd.2 (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpm.1, Nat.not_lt.mp hle⟩)
    have hpa : (n:ℝ)^u < (p:ℝ) := by exact_mod_cast (Nat.floor_lt (by positivity)).mp hgt
    have hpp : (0:ℝ) < (p:ℝ) := by linarith
    have : (0:ℝ) ≤ 1 - 2 / (p:ℝ) := by
      have : (2:ℝ) / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ hpp]; linarith
      linarith
    positivity
  have hlogb : Real.log ((n:ℝ)^(1/2 : ℝ)) = (1/2 : ℝ) * Real.log (n:ℝ) := Real.log_rpow hpos _
  have hloga : Real.log ((n:ℝ)^u) = u * Real.log (n:ℝ) := Real.log_rpow hpos u
  have hrA1 : rA u (Real.log (n:ℝ)) ≤ 1 := by
    unfold rA
    have := exp_neg_le_quarter (by linarith : (3:ℝ) ≤ u * Real.log (n:ℝ))
    linarith
  have huxpos : 0 < u * Real.log (n:ℝ) := by linarith
  have hsub : 0 < u * Real.log (n:ℝ) - rA u (Real.log (n:ℝ)) := by linarith
  have hexpu : 1 < Real.exp (u * Real.log (n:ℝ)) := by
    have : Real.exp 1 ≤ Real.exp (u * Real.log (n:ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_d9]
  have hrA0 : 0 ≤ rA u (Real.log (n:ℝ)) := by unfold rA; positivity
  have hkf : 4 * mC / (u * Real.log (n:ℝ)) + 16 / Real.exp (u * Real.log (n:ℝ)) ≤
      kf u (Real.log (n:ℝ)) := by
    unfold kf
    have h1 : 4 * mC / (u * Real.log (n:ℝ)) ≤ 4 * mC / (u * Real.log (n:ℝ) - rA u (Real.log (n:ℝ))) := by
      apply div_le_div_of_nonneg_left
      · have := mC_spec.1; linarith
      · linarith
      · linarith
    have h2 : 16 / Real.exp (u * Real.log (n:ℝ)) ≤ 16 / (Real.exp (u * Real.log (n:ℝ)) - 1) := by
      apply div_le_div_of_nonneg_left
      · norm_num
      · linarith
      · linarith
    linarith
  have hsq : (1 - rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ))) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ)) := by positivity
    have h1 : rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ)) ≤ 1 := by
      rw [div_le_one huxpos]; linarith
    nlinarith
  have hUp_le : Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ≤ Uf u (Real.log (n:ℝ)) := by
    have hexp : Real.exp (4 * mC / Real.log ((n:ℝ)^u) + 16 / (n:ℝ)^u) ≤
        Real.exp (kf u (Real.log (n:ℝ))) := by
      apply Real.exp_le_exp.mpr
      have ha' : (n:ℝ)^u = Real.exp (u * Real.log (n:ℝ)) := by rw [Real.rpow_def_of_pos hpos, mul_comm]
      rw [hloga, ha']
      exact hkf
    have hratio2 : (Real.log ((n:ℝ)^(1/2 : ℝ)) / Real.log ((n:ℝ)^u)) ^ 2 = ((1/2 : ℝ) / u) ^ 2 := by
      rw [hlogb, hloga]
      have hx0 : Real.log (n:ℝ) ≠ 0 := by linarith
      have hu0 : u ≠ 0 := by linarith
      field_simp
    calc Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ))
        ≤ (Real.log ((n:ℝ)^(1/2 : ℝ)) / Real.log ((n:ℝ)^u)) ^ 2 *
            Real.exp (4 * mC / Real.log ((n:ℝ)^u) + 16 / (n:ℝ)^u) := hUp
      _ ≤ ((1/2 : ℝ) / u) ^ 2 * Real.exp (kf u (Real.log (n:ℝ))) := by
          rw [hratio2]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ Uf u (Real.log (n:ℝ)) := by
          unfold Uf
          have hpos2 : 0 < 1 - rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ)) := by
            have : rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ)) < 1 := by
              rw [div_lt_one huxpos]; linarith
            linarith
          have h1 : 1 ≤ ((1 - rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ))) ^ 2)⁻¹ :=
            (one_le_inv₀ (pow_pos hpos2 2)).mpr hsq
          have hA : 0 ≤ ((1/2 : ℝ)/u)^2 := sq_nonneg _
          have hC : 0 ≤ Real.exp (kf u (Real.log (n:ℝ))) := le_of_lt (Real.exp_pos _)
          calc ((1/2 : ℝ)/u)^2 * Real.exp (kf u (Real.log (n:ℝ)))
              = ((1/2 : ℝ)/u)^2 * (1 * Real.exp (kf u (Real.log (n:ℝ)))) := by ring
            _ ≤ ((1/2 : ℝ)/u)^2 *
                  (((1 - rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ))) ^ 2)⁻¹ *
                    Real.exp (kf u (Real.log (n:ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hC) hA
            _ = ((1/2 : ℝ)/u)^2 * ((1 - rA u (Real.log (n:ℝ)) / (u * Real.log (n:ℝ))) ^ 2)⁻¹ *
                  Real.exp (kf u (Real.log (n:ℝ))) := by ring
  have hcorr0 : 0 ≤ ∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
      ((1:ℝ) - 2/(p:ℝ)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hsd := Finset.mem_filter.mp hp
    have hpm := ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (Finset.mem_sdiff.mp hsd.1).1
    have hgt : ⌊(n:ℝ)^u⌋₊ < p := by
      by_contra hle
      exact (Finset.mem_sdiff.mp hsd.1).2
        (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpm.1, Nat.not_lt.mp hle⟩)
    have hpa : (n:ℝ)^u < (p:ℝ) := by exact_mod_cast (Nat.floor_lt (by positivity)).mp hgt
    have hpp : (0:ℝ) < (p:ℝ) := by linarith
    have : (2:ℝ) / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ hpp]; linarith
    linarith
  have hvol : 0 ≤ GoldbachLateDensity.vol n n.sqrt := vol_nonneg' n n.sqrt
  calc GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊
      = Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) *
          (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
            ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
            ((1:ℝ) - 2/(p:ℝ))) * GoldbachLateDensity.vol n n.sqrt := hratio
    _ ≤ Uf u (Real.log (n:ℝ)) * GoldbachLateDensity.vol n n.sqrt := by
        have : Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) *
            (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
              ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
              ((1:ℝ) - 2/(p:ℝ))) ≤ Uf u (Real.log (n:ℝ)) := by
          nlinarith [hUp_le, hUp0, hcorr, hcorr0,
            show (0:ℝ) ≤ Uf u (Real.log (n:ℝ)) by
              unfold Uf; positivity]
        exact mul_le_mul_of_nonneg_right this hvol


private noncomputable def Df (n p : ℕ) : ℝ :=
  max (0 : ℝ) (2 * A4 n p - (A2 n (p - 1) - A2 n p))

lemma ratio_lower (n : ℕ) (u : ℝ) (hn : 64 ≤ n) (hx : 1000 ≤ Real.log (n:ℝ))
    (hu : (1:ℝ)/3 ≤ u) (hu12 : u ≤ (1/2 : ℝ)) :
    Lwf u (Real.log (n:ℝ)) * GoldbachLateDensity.vol n n.sqrt ≤
      GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊ := by
  have hpos : (0:ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num at hx
    · exact_mod_cast h
  have hn1 : (1:ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hux : 300 ≤ u * Real.log (n:ℝ) := by nlinarith
  have haexp : (n:ℝ)^u = Real.exp (u * Real.log (n:ℝ)) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  have ha : 3 ≤ (n:ℝ)^u := by
    rw [haexp]
    have := Real.add_one_le_exp (u * Real.log (n:ℝ))
    linarith
  have hab : (n:ℝ)^u ≤ (n:ℝ)^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hu12
  have hratio := ratio_eq n ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ha hab
  have hsqrt : ⌊(n:ℝ)^(1/2 : ℝ)⌋₊ = n.sqrt := by
    rw [← Real.sqrt_eq_rpow, nat_floor_real_sqrt_eq_nat_sqrt]
  rw [hsqrt] at hratio
  have h13 : (n:ℝ)^(1/3 : ℝ) ≤ (n:ℝ)^u := Real.rpow_le_rpow_of_exponent_le hn1 hu
  have hcorr := corr_ge n ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) (by linarith) hab h13 (by omega)
  rw [hsqrt] at hcorr
  have hUp := (Up_bounds ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) ha hab).1
  have hlogb : Real.log ((n:ℝ)^(1/2 : ℝ)) = (1/2 : ℝ) * Real.log (n:ℝ) := Real.log_rpow hpos _
  have hloga : Real.log ((n:ℝ)^u) = u * Real.log (n:ℝ) := Real.log_rpow hpos u
  have hr2 : (Real.log ((n:ℝ)^(1/2 : ℝ)) / Real.log ((n:ℝ)^u)) ^ 2 = ((1/2 : ℝ) / u) ^ 2 := by
    rw [hlogb, hloga]
    have hx0 : Real.log (n:ℝ) ≠ 0 := by linarith
    have hu0 : u ≠ 0 := by linarith
    field_simp
  rw [hr2, hloga] at hUp
  have hrA0 : 0 ≤ rA u (Real.log (n:ℝ)) := by unfold rA; positivity
  have hrA1 : rA u (Real.log (n:ℝ)) ≤ 1 := by
    unfold rA
    have := exp_neg_le_quarter (by linarith : (3:ℝ) ≤ u * Real.log (n:ℝ))
    linarith
  have hsub : 0 < u * Real.log (n:ℝ) - rA u (Real.log (n:ℝ)) := by nlinarith
  have hkf : 4 * mC / (u * Real.log (n:ℝ)) ≤ kf u (Real.log (n:ℝ)) := by
    unfold kf
    have h1 : 4 * mC / (u * Real.log (n:ℝ)) ≤
        4 * mC / (u * Real.log (n:ℝ) - rA u (Real.log (n:ℝ))) := by
      apply div_le_div_of_nonneg_left
      · have := mC_spec.1; linarith
      · linarith
      · linarith
    have h2 : 0 ≤ 16 / (Real.exp (u * Real.log (n:ℝ)) - 1) := by
      apply div_nonneg (by norm_num)
      have := Real.add_one_le_exp (u * Real.log (n:ℝ))
      linarith
    linarith
  have hexpkf : Real.exp (-(kf u (Real.log (n:ℝ)))) ≤
      Real.exp (-(4 * mC / (u * Real.log (n:ℝ)))) := Real.exp_le_exp.mpr (by linarith)
  have htsq : (1 - 4 * Real.exp (-((1/2 : ℝ) * Real.log (n:ℝ))) / Real.log (n:ℝ)) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 4 * Real.exp (-((1/2 : ℝ) * Real.log (n:ℝ))) / Real.log (n:ℝ) := by positivity
    have h1 : 4 * Real.exp (-((1/2 : ℝ) * Real.log (n:ℝ))) / Real.log (n:ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have := exp_neg_le_quarter (by linarith : (3:ℝ) ≤ (1/2) * Real.log (n:ℝ))
      linarith
    nlinarith
  have h4a : 4 / (n:ℝ)^u = 4 * Real.exp (-(u * Real.log (n:ℝ))) := by
    rw [haexp, div_eq_mul_inv, ← Real.exp_neg]
  rw [h4a] at hcorr
  have hc0 : 0 ≤ 1 - 4 * Real.exp (-(u * Real.log (n:ℝ))) := by
    have := exp_neg_le_quarter (by linarith : (3:ℝ) ≤ u * Real.log (n:ℝ))
    linarith
  have hUpNonneg : 0 ≤ Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) := by
    unfold Up
    refine Finset.prod_nonneg fun p hp => ?_
    have hsd := Finset.mem_sdiff.mp hp
    have hpm := ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp hsd.1
    have hgt : ⌊(n:ℝ)^u⌋₊ < p := by
      by_contra hle
      exact hsd.2 (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mpr ⟨hpm.1, Nat.not_lt.mp hle⟩)
    have hpa : (n:ℝ)^u < (p:ℝ) := by exact_mod_cast (Nat.floor_lt (by positivity)).mp hgt
    have hpp : (0:ℝ) < (p:ℝ) := by linarith
    have : (0:ℝ) ≤ 1 - 2 / (p:ℝ) := by
      have : (2:ℝ) / (p:ℝ) ≤ 1 := by rw [div_le_iff₀ hpp]; linarith
      linarith
    positivity
  have hprod : ((1/2 : ℝ)/u)^2 * Real.exp (-(4 * mC / (u * Real.log (n:ℝ)))) *
      (1 - 4 * Real.exp (-(u * Real.log (n:ℝ)))) ≤
      Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) *
        (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
          ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
          ((1:ℝ) - 2/(p:ℝ))) :=
    mul_le_mul hUp hcorr hc0 hUpNonneg
  have hkey : Lwf u (Real.log (n:ℝ)) ≤
      Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) *
        (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
          ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
          ((1:ℝ) - 2/(p:ℝ))) := by
    have hA : 0 ≤ ((1/2 : ℝ)/u)^2 := sq_nonneg _
    have he0 : 0 ≤ Real.exp (-(kf u (Real.log (n:ℝ)))) := le_of_lt (Real.exp_pos _)
    have h1a : ((1/2 : ℝ)/u)^2 *
        (1 - 4 * Real.exp (-((1/2 : ℝ) * Real.log (n:ℝ))) / Real.log (n:ℝ)) ^ 2 ≤
        ((1/2 : ℝ)/u)^2 * 1 := mul_le_mul_of_nonneg_left htsq hA
    have h1 : ((1/2 : ℝ)/u)^2 *
        (1 - 4 * Real.exp (-((1/2 : ℝ) * Real.log (n:ℝ))) / Real.log (n:ℝ)) ^ 2 *
        Real.exp (-(kf u (Real.log (n:ℝ)))) ≤
        ((1/2 : ℝ)/u)^2 * 1 * Real.exp (-(4 * mC / (u * Real.log (n:ℝ)))) :=
      mul_le_mul h1a hexpkf he0 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hc0
    unfold Lwf
    linarith
  calc Lwf u (Real.log (n:ℝ)) * GoldbachLateDensity.vol n n.sqrt
      ≤ (Up ((n:ℝ)^u) ((n:ℝ)^(1/2 : ℝ)) *
          (∏ p ∈ (ErdosStraus.PrimeEstimates.Mertens.primesUpTo n.sqrt \
            ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊(n:ℝ)^u⌋₊).filter (fun p => p ∣ n),
            ((1:ℝ) - 2/(p:ℝ)))) * GoldbachLateDensity.vol n n.sqrt :=
        mul_le_mul_of_nonneg_right hkey (vol_nonneg' n n.sqrt)
    _ = GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊ := hratio.symm

lemma drift_le (n : ℕ) (hn : 64 ≤ n) (he : Even n) (hx : 1000 ≤ Real.log (n:ℝ))
    (hG0 : Gf u0 (Real.log (n:ℝ)) ≤ 0) (hG1 : 0 ≤ Gf u1 (Real.log (n:ℝ)))
    (hG2 : 0 ≤ Gf (5/12) (Real.log (n:ℝ))) :
    ∑ p ∈ A3 n, max (0 : ℝ) (2 * A4 n p - (A2 n (p - 1) - A2 n p)) ≤
      Phif (Real.log (n:ℝ)) * A2 n n.sqrt := by
  have hmain : ∑ p ∈ A3 n, Df n p ≤ Phif (Real.log (n:ℝ)) * A2 n n.sqrt := by
    have hpos : (0:ℝ) < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · norm_num at hx
      · exact_mod_cast h
    have hn1 : (1:ℝ) ≤ n := by
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hf13 : ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ ≤ ⌊(n:ℝ)^u0⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold u0; norm_num))
    have hf01 : ⌊(n:ℝ)^u0⌋₊ ≤ ⌊(n:ℝ)^u1⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold u0 u1; norm_num))
    have hf12 : ⌊(n:ℝ)^u1⌋₊ ≤ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn1 (by unfold u1; norm_num))
    have hm : ∀ p : ℕ, p.Prime → 0 ≤ A2 n (p - 1) - A2 n p := by
      intro p hp
      rw [A2_eq_vol, A2_eq_vol]
      exact m_nonneg n p hn he hp
    have hpt : ∀ p : ℕ, p.Prime → ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p →
        Df n p = (A2 n (p - 1) - A2 n p) *
          max 0 (Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) /
            Real.log (Af n p : ℝ) - 1) := by
      intro p hp hlo
      unfold Df
      rw [summand_eq]
      rcases le_total 0 (Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) /
          Real.log (Af n p : ℝ) - 1) with ht | ht
      · rw [max_eq_right ht, max_eq_right (mul_nonneg (hm p hp) ht)]
      · rw [max_eq_left ht, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (hm p hp) ht)]
        ring
    have hmid : ∀ (a : ℕ) (u : ℝ), ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ ≤ a → a ≤ ⌊(n:ℝ)^u⌋₊ →
        (1/3 : ℝ) ≤ u → u ≤ (1/2 : ℝ) → 0 ≤ Gf u (Real.log (n:ℝ)) →
        ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime, Df n p ≤
          Gf u (Real.log (n:ℝ)) *
            (GoldbachLateDensity.vol n a - GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊) := by
      intro a u ha hab hu hu12 hG
      calc ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime, Df n p
          ≤ ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime,
              (A2 n (p - 1) - A2 n p) * Gf u (Real.log (n:ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp' := Finset.mem_filter.mp hp
            have hpr : p.Prime := hp'.2
            have hpp := Finset.mem_Ioc.mp hp'.1
            have hlo : ⌊(n:ℝ)^(1/3 : ℝ)⌋₊ < p := lt_of_le_of_lt ha hpp.1
            have hf := factor_le n p u hn hx hu hu12 hpr hlo hpp.2
            rw [hpt p hpr hlo]
            exact mul_le_mul_of_nonneg_left (max_le hG hf) (hm p hpr)
        _ = Gf u (Real.log (n:ℝ)) *
              ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime, (A2 n (p - 1) - A2 n p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ = Gf u (Real.log (n:ℝ)) *
              (GoldbachLateDensity.vol n a - GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊) := by
            have htel := telescope n a ⌊(n:ℝ)^u⌋₊ hab
            have hsum : ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime,
                (A2 n (p - 1) - A2 n p) =
                GoldbachLateDensity.vol n a - GoldbachLateDensity.vol n ⌊(n:ℝ)^u⌋₊ := by
              calc _ = ∑ p ∈ (Finset.Ioc a ⌊(n:ℝ)^u⌋₊).filter Nat.Prime,
                    (GoldbachLateDensity.vol n (p - 1) - GoldbachLateDensity.vol n p) := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [A2_eq_vol, A2_eq_vol]
                _ = _ := htel.symm
            rw [hsum]
    have hzero : ∑ p ∈ (A3 n).filter (fun p => p ≤ ⌊(n:ℝ)^u0⌋₊), Df n p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.mem_filter.mp hp
      have hmem := mem_A3.mp hp'.1
      have hf := factor_le n p u0 hn hx (by unfold u0; norm_num) (by unfold u0; norm_num)
        hmem.1 hmem.2.1 hp'.2
      rw [hpt p hmem.1 hmem.2.1]
      have hnonpos : Real.exp Real.eulerMascheroniConstant * Cf n p * Real.log (p:ℝ) /
          Real.log (Af n p : ℝ) - 1 ≤ 0 := le_trans hf hG0
      rw [max_eq_left hnonpos, mul_zero]
    have hS1 := Finset.sum_filter_add_sum_filter_not (A3 n)
      (fun p => p ≤ ⌊(n:ℝ)^u0⌋₊) (Df n)
    have hS2 := Finset.sum_filter_add_sum_filter_not
      ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)) (fun p => p ≤ ⌊(n:ℝ)^u1⌋₊) (Df n)
    have hsplit : (∑ p ∈ A3 n, Df n p) =
        (∑ p ∈ (A3 n).filter (fun p => p ≤ ⌊(n:ℝ)^u0⌋₊), Df n p) +
        (∑ p ∈ ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
          (fun p => p ≤ ⌊(n:ℝ)^u1⌋₊), Df n p) +
        (∑ p ∈ ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
          (fun p => ¬ p ≤ ⌊(n:ℝ)^u1⌋₊), Df n p) := by linarith
    have hdf0 : ∀ p : ℕ, 0 ≤ Df n p := fun p => le_max_left 0 _
    have hsub2 : ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
        (fun p => p ≤ ⌊(n:ℝ)^u1⌋₊) ⊆
        (Finset.Ioc ⌊(n:ℝ)^u0⌋₊ ⌊(n:ℝ)^u1⌋₊).filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      have hmem := mem_A3.mp hp''.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_le hp''.2, hp'.2⟩, hmem.1⟩
    have hsub3 : ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
        (fun p => ¬ p ≤ ⌊(n:ℝ)^u1⌋₊) ⊆
        (Finset.Ioc ⌊(n:ℝ)^u1⌋₊ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hp'' := Finset.mem_filter.mp hp'.1
      have hmem := mem_A3.mp hp''.1
      have hgt : ⌊(n:ℝ)^u1⌋₊ < p := Nat.lt_of_not_le hp'.2
      have hle : p ≤ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊ := hmem.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, hmem.1⟩
    have hpart2 : (∑ p ∈ ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
          (fun p => p ≤ ⌊(n:ℝ)^u1⌋₊), Df n p) ≤
        Gf u1 (Real.log (n:ℝ)) *
          (GoldbachLateDensity.vol n ⌊(n:ℝ)^u0⌋₊ - GoldbachLateDensity.vol n ⌊(n:ℝ)^u1⌋₊) := by
      calc _ ≤ ∑ p ∈ (Finset.Ioc ⌊(n:ℝ)^u0⌋₊ ⌊(n:ℝ)^u1⌋₊).filter Nat.Prime, Df n p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p _ _ => hdf0 p)
        _ ≤ _ := hmid ⌊(n:ℝ)^u0⌋₊ u1 hf13 hf01 (by unfold u1; norm_num) (by unfold u1; norm_num) hG1
    have hpart3 : (∑ p ∈ ((A3 n).filter (fun p => ¬ p ≤ ⌊(n:ℝ)^u0⌋₊)).filter
          (fun p => ¬ p ≤ ⌊(n:ℝ)^u1⌋₊), Df n p) ≤
        Gf (5/12) (Real.log (n:ℝ)) *
          (GoldbachLateDensity.vol n ⌊(n:ℝ)^u1⌋₊ -
            GoldbachLateDensity.vol n ⌊(n:ℝ)^(5/12 : ℝ)⌋₊) := by
      calc _ ≤ ∑ p ∈ (Finset.Ioc ⌊(n:ℝ)^u1⌋₊ ⌊(n:ℝ)^(5/12 : ℝ)⌋₊).filter Nat.Prime, Df n p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun p _ _ => hdf0 p)
        _ ≤ _ := hmid ⌊(n:ℝ)^u1⌋₊ (5/12) (hf13.trans hf01) hf12
            (by norm_num) (by norm_num) hG2
    have hU0 := ratio_upper n u0 hn hx (by unfold u0; norm_num) (by unfold u0; norm_num)
    have hL1 := ratio_lower n u1 hn hx (by unfold u1; norm_num) (by unfold u1; norm_num)
    have hU1 := ratio_upper n u1 hn hx (by unfold u1; norm_num) (by unfold u1; norm_num)
    have hL2 := ratio_lower n (5/12) hn hx (by norm_num) (by norm_num)
    have hV : 0 ≤ GoldbachLateDensity.vol n n.sqrt := vol_nonneg' n n.sqrt
    have hd2 : GoldbachLateDensity.vol n ⌊(n:ℝ)^u0⌋₊ - GoldbachLateDensity.vol n ⌊(n:ℝ)^u1⌋₊ ≤
        (Uf u0 (Real.log (n:ℝ)) - Lwf u1 (Real.log (n:ℝ))) * GoldbachLateDensity.vol n n.sqrt := by
      linarith
    have hd3 : GoldbachLateDensity.vol n ⌊(n:ℝ)^u1⌋₊ -
        GoldbachLateDensity.vol n ⌊(n:ℝ)^(5/12 : ℝ)⌋₊ ≤
        (Uf u1 (Real.log (n:ℝ)) - Lwf (5/12) (Real.log (n:ℝ))) *
          GoldbachLateDensity.vol n n.sqrt := by
      linarith
    have hA2 : A2 n n.sqrt = GoldbachLateDensity.vol n n.sqrt := A2_eq_vol n n.sqrt
    rw [hA2]
    have hcomb : Gf (5/12) (Real.log (n:ℝ)) *
          (Uf u1 (Real.log (n:ℝ)) - Lwf (5/12) (Real.log (n:ℝ))) *
          GoldbachLateDensity.vol n n.sqrt +
        Gf u1 (Real.log (n:ℝ)) *
          (Uf u0 (Real.log (n:ℝ)) - Lwf u1 (Real.log (n:ℝ))) *
          GoldbachLateDensity.vol n n.sqrt =
        Phif (Real.log (n:ℝ)) * GoldbachLateDensity.vol n n.sqrt := by
      unfold Phif; ring
    have hp2 := mul_le_mul_of_nonneg_left hd2 hG1
    have hp3 := mul_le_mul_of_nonneg_left hd3 hG2
    linarith
  exact hmain

lemma aux_main :
    ∃ x5 : ℕ, (64 : ℕ) ≤ x5 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 →
      ∑ x9 ∈ A3 x6, max (0 : ℝ) (2 * A4 x6 x9 - (A2 x6 (x9 - 1) - A2 x6 x9)) ≤
        (9 / 50 : ℝ) * A2 x6 x6.sqrt := by
  obtain ⟨X, hX⟩ := eventually_bundle
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX' : ∀ᶠ n : ℕ in atTop, X ≤ Real.log (n:ℝ) := hlog.eventually_ge_atTop X
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hX'
  refine ⟨max 64 N, le_max_left _ _, ?_⟩
  intro n hn he
  have hN' : N ≤ n := le_trans (le_max_right _ _) hn
  have hn64 : 64 ≤ n := le_trans (le_max_left _ _) hn
  obtain ⟨hx1000, hG0, hG1, hG2, hPhi⟩ := hX (Real.log (n:ℝ)) (hN n hN')
  have hV : 0 ≤ A2 n n.sqrt := by rw [A2_eq_vol]; exact vol_nonneg' n n.sqrt
  have hd := drift_le n hn64 he hx1000 hG0 hG1 hG2
  calc ∑ x9 ∈ A3 n, max (0 : ℝ) (2 * A4 n x9 - (A2 n (x9 - 1) - A2 n x9))
      ≤ Phif (Real.log (n:ℝ)) * A2 n n.sqrt := hd
    _ ≤ (9 / 50 : ℝ) * A2 n n.sqrt := mul_le_mul_of_nonneg_right hPhi hV


end Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299_aux

theorem Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299 :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ → ℝ := fun (x2 x3 : ℕ) => (↑(x1 x2).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x3) with ¬x4 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x4 : ℝ)); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ {x4 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x3.sqrt) | ⌊(↑x3 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < x4} | x4 ≤ ⌊(↑x3 : ℝ) ^ (5 / 12 : ℝ)⌋₊}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => (Real.exp Real.eulerMascheroniConstant / (Real.log (↑((2 : ℕ) * x4 / ((3 : ℕ) * x5) - (x4 + (2 : ℕ) + (3 : ℕ) * x5 - (1 : ℕ)) / ((3 : ℕ) * x5) + (1 : ℕ)) : ℝ) / Real.log (↑x5 : ℝ)) * ∏ x6 ∈ Finset.Icc (2 : ℕ) x4 with Nat.Prime x6 ∧ x6 ∣ x4 ∧ x5 ≤ x6, ((1 : ℝ) - (1 : ℝ) / ((↑x6 : ℝ) - (1 : ℝ)))⁻¹) * (x2 x4 (x5 - (1 : ℕ)) - x2 x4 x5) / (2 : ℝ); ∃ (x5 : ℕ), (64 : ℕ) ≤ x5 ∧ ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → ∑ x9 ∈ x3 x6, Max.max (0 : ℝ) ((2 : ℝ) * x4 x6 x9 - (x2 x6 (x9 - (1 : ℕ)) - x2 x6 x9)) ≤ (9 / 50 : ℝ) * x2 x6 x6.sqrt := by
  intro x1 x2 x3 x4
  exact Conjectures.Cuts.Taskcc3d55bc14ddedf30451c299_aux.aux_main
