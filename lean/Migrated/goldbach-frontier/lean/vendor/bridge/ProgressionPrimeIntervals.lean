import PrimeNumberTheoremAnd.Wiener
import Mathlib.NumberTheory.Chebyshev

namespace GoldbachBridge.RoughReflection

open Finset Filter ArithmeticFunction
open scoped Topology

/-- Chebyshev's sum of prime logarithms in a single residue class. -/
noncomputable def progressionTheta (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p ≡ a [MOD q]), Real.log p

/-- Chebyshev's von Mangoldt sum in one residue class, including prime powers. -/
noncomputable def progressionPsi (q a : ℕ) (x : ℝ) : ℝ :=
  cumsum (fun n => if n ≡ a [MOD q] then vonMangoldt n else 0) (⌊x⌋₊+1)

/-- Omitting nonprime powers costs at most the ordinary, all-class error. -/
theorem progression_prime_power_error (q a : ℕ) (x : ℝ) :
    0 ≤ progressionPsi q a x - progressionTheta q a x ∧
      progressionPsi q a x - progressionTheta q a x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have term (n : ℕ) :
      let e := (if n ≡ a [MOD q] then vonMangoldt n else 0) -
        (if n.Prime then (if n ≡ a [MOD q] then Real.log n else 0) else 0)
      0 ≤ e ∧ e ≤ vonMangoldt n - (if n.Prime then Real.log n else 0) := by
    by_cases hc : n ≡ a [MOD q] <;> by_cases hp : n.Prime <;>
      simp [hc, hp, vonMangoldt_apply_prime, vonMangoldt_nonneg]
  simp only [progressionPsi, cumsum, Nat.range_succ_eq_Icc_zero, progressionTheta,
    Nat.primesLE_eq_filter_Icc_zero, Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    sum_filter, ← sum_sub_distrib]
  exact ⟨sum_nonneg (fun n _ => (term n).1), sum_le_sum (fun n _ => (term n).2)⟩

/-- The fixed-progression PNT also holds for genuine primes. Representatives
need only be coprime to the positive modulus and may exceed it. -/
theorem pnt_progression_theta_div_tendsto {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    Tendsto (fun x : ℝ => progressionTheta q a x/x) atTop (𝓝 (1/(q.totient : ℝ))) := by
  have hN : Tendsto (fun x : ℝ => ⌊x⌋₊+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hfloor : Tendsto (fun x : ℝ => ((⌊x⌋₊+1 : ℕ) : ℝ)/x) atTop (𝓝 1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, one_div, add_zero] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero
  have hap := WeakPNT_AP hq ((ZMod.coprime_mod_iff_coprime a q).mpr ha) (Nat.mod_lt a hq)
  have hpsi : Tendsto (fun x : ℝ => progressionPsi q a x/x) atTop (𝓝 (1/(q.totient : ℝ))) := by
    have h := (hap.comp hN).mul hfloor
    rw [mul_one] at h
    refine h.congr (fun x => ?_)
    change _ / (↑(⌊x⌋₊+1 : ℕ) : ℝ) * (_ / x) = _
    rw [div_mul_div_cancel₀ (by positivity)]
    rfl
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have herr : Tendsto (fun x : ℝ => (progressionPsi q a x-progressionTheta q a x)/x)
      atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x => C*(Real.sqrt x/x))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact div_nonneg (progression_prime_power_error q a x).1 hx
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((progression_prime_power_error q a x).2.trans (hC x)) hx
    · simpa only [Real.sqrt_div_self, Pi.inv_apply, mul_zero] using
        Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul C
  have h := hpsi.sub herr
  rw [sub_zero] at h
  exact h.congr (fun x => by ring)

private theorem scaled_progression_theta {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℕ => progressionTheta q a (c*(X : ℝ))/X) atTop (𝓝 (c/(q.totient : ℝ))) := by
  have hs : Tendsto (fun X : ℕ => c*(X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h := ((pnt_progression_theta_div_tendsto hq ha).comp hs).mul_const c
  rw [show 1/(q.totient : ℝ)*c = c/q.totient by ring] at h
  refine h.congr (fun X => ?_)
  change progressionTheta q a (c*(X : ℝ))/(c*X)*c = _
  rw [mul_comm c (X : ℝ), div_mul_eq_div_div, div_mul_cancel₀ _ hc.ne']

/-- In every sufficiently large proportional interval, any fixed reduced
class contains at least `(v-u)X/(4 φ(q) log X)` primes. -/
theorem progression_prime_interval_count_lower {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ 2) :
    ∃ T : ℕ, ∀ X : ℕ, T ≤ X → (v-u)/(4*(q.totient : ℝ))*(X : ℝ) ≤
      (((Nat.primesLE ⌊v*(X : ℝ)⌋₊ \ Nat.primesLE ⌊u*(X : ℝ)⌋₊).filter
        (fun p => p ≡ a [MOD q])).card : ℝ)*Real.log X := by
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hlim := (scaled_progression_theta hq ha (hu.trans huv)).sub (scaled_progression_theta hq ha hu)
  have hlt : (v-u)/(2*(q.totient : ℝ)) < v/q.totient-u/q.totient := by
    rw [← sub_div, ← div_div]
    exact div_lt_div_of_pos_right (by linarith) hφ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_const_lt hlt)
  refine ⟨max N 2,?_⟩
  intro X hX
  have htwo : (2 : ℝ) ≤ X := by exact_mod_cast (le_max_right N 2).trans hX
  have hx : (0 : ℝ) < X := by linarith
  have hgap := hN X ((le_max_left N 2).trans hX)
  change (v-u)/(2*(q.totient : ℝ)) <
    progressionTheta q a (v*X)/X-progressionTheta q a (u*X)/X at hgap
  rw [← sub_div, lt_div_iff₀ hx] at hgap
  let B := Nat.primesLE ⌊v*(X : ℝ)⌋₊
  let A := Nat.primesLE ⌊u*(X : ℝ)⌋₊
  let S := (B \ A).filter (fun p => p ≡ a [MOD q])
  have hsub : A ⊆ B := Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right huv.le hx.le))
  have hset : S = B.filter (fun p => p ≡ a [MOD q]) \ A.filter (fun p => p ≡ a [MOD q]) := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hdiff : progressionTheta q a (v*X)-progressionTheta q a (u*X) = ∑ p ∈ S, Real.log p := by
    rw [hset, sum_sdiff_eq_sub (filter_subset_filter _ hsub)]
    rfl
  have hw : (∑ p ∈ S, Real.log p) ≤ (S.card : ℝ)*(2*Real.log X) := by
    calc
      _ ≤ ∑ _p ∈ S, 2*Real.log X := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hpF,hprime⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
        have hpf := (Nat.le_floor_iff (mul_nonneg (hu.trans huv).le hx.le)).mp hpF
        have hpsq : (p : ℝ) ≤ (X : ℝ)^2 := hpf.trans
          ((mul_le_mul_of_nonneg_right hv hx.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right htwo hx.le]))
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hpsq
      _ = _ := by simp
  rw [hdiff] at hgap
  change (v-u)/(4*(q.totient : ℝ))*(X : ℝ) ≤ (S.card : ℝ)*Real.log X
  rw [show (v-u)/(4*(q.totient : ℝ)) = ((v-u)/(2*q.totient))/2 by ring]
  linarith only [hgap,hw]

end GoldbachBridge.RoughReflection
