import GRHCharacterSum
import ProgressionGoldbachDensity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Genuine primes in shrinking intervals and moving residue classes

The GRH character estimate has one absolute constant. Subtracting two
endpoints preserves uniformity in the interval width, modulus and residue.
-/

namespace GoldbachBridge.RoughReflection

open Finset ArithmeticFunction
open scoped Classical

private theorem progressionPsi_eq_sharp_sum (q a : ℕ) (u : ℝ) :
    progressionPsi q a u =
      ∑ n ∈ (Icc 1 ⌊u⌋₊).filter (fun n => n ≡ a [MOD q]), vonMangoldt n := by
  rw [progressionPsi, cumsum, Nat.range_succ_eq_Icc_zero, sum_filter,
    ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ← Icc_add_one_left_eq_Ioc]
  simp

private theorem one_le_ap_log {q u : ℝ} (hq : 1 ≤ q) (hu : 2 ≤ u) :
    1 ≤ Real.log (2 * q * u) := by
  have h₄ : (4 : ℝ) ≤ 2 * q * u := calc
    (4 : ℝ) = 2 * 1 * 2 := by norm_num
    _ ≤ _ := by gcongr
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))

/-- A sharp-cutoff prime number theorem for genuine primes, with one constant
for all reduced classes of every positive modulus and every real cutoff at
least two. -/
theorem grh_progression_theta_bound (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q a : ℕ), 0 < q → a.Coprime q → ∀ u : ℝ, 2 ≤ u →
      |progressionTheta q a u - u / q.totient| ≤
        K * Real.sqrt u * Real.log (2 * (q : ℝ) * u)^2 := by
  obtain ⟨K, hK, hψ⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound H
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨K + |D|, by positivity, ?_⟩
  intro q a hq ha u hu
  let : NeZero q := ⟨hq.ne'⟩
  have hpsi := hψ q a ha u hu
  rw [← progressionPsi_eq_sharp_sum] at hpsi
  have hlog := one_le_ap_log (q := (q : ℝ)) (by exact_mod_cast hq) hu
  have hs := progression_prime_power_error q a u
  have hpp : |progressionTheta q a u - progressionPsi q a u| ≤
      |D| * Real.sqrt u * Real.log (2 * q * u)^2 := by
    rw [abs_sub_comm, abs_of_nonneg hs.1]
    exact (hs.2.trans (hD u)).trans ((mul_le_mul_of_nonneg_right (le_abs_self D)
      (Real.sqrt_nonneg _)).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hlog)))
  calc
    _ ≤ |progressionTheta q a u - progressionPsi q a u| +
      |progressionPsi q a u - u / q.totient| := abs_sub_le ..
    _ ≤ _ := (add_le_add hpp hpsi).trans_eq (by ring)

/-- Every prime contributing to the difference of the two class theta sums
lies in the prescribed short window and has logarithm at most `log X`. -/
theorem progression_pair_theta_gap_le (q a X : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    progressionTheta q a (((1 + δ)/2)*(X : ℝ)) - progressionTheta q a ((1/2 : ℝ)*X) ≤
      ((progressionPairPrimes q a δ X).card : ℝ) * Real.log X := by
  let A := Nat.primesLE ⌊(1/2 : ℝ)*X⌋₊
  let B := Nat.primesLE ⌊((1+δ)/2)*(X : ℝ)⌋₊
  have hsub : A ⊆ B := Nat.primesLE_mono (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)))
  have hset : progressionPairPrimes q a δ X =
      B.filter (fun p => p ≡ a [MOD q]) \ A.filter (fun p => p ≡ a [MOD q]) := by
    ext p
    simp only [progressionPairPrimes, shortPairPrimes, A, B, mem_filter, mem_sdiff]
    tauto
  have hdiff : progressionTheta q a (((1 + δ)/2)*(X : ℝ)) - progressionTheta q a ((1/2 : ℝ)*X) =
      ∑ p ∈ progressionPairPrimes q a δ X, Real.log p := by
    rw [hset, sum_sdiff_eq_sub (filter_subset_filter _ hsub)]
    rfl
  rw [hdiff]
  calc
    _ ≤ ∑ _p ∈ progressionPairPrimes q a δ X, Real.log X := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, hupper, hprime⟩ := (mem_shortPairPrimes hδ).mp (mem_filter.mp hp).1
      exact Real.log_le_log (Nat.cast_pos.mpr hprime.pos)
        (hupper.trans (by nlinarith only [mul_le_mul_of_nonneg_right hδ₁ (Nat.cast_nonneg X)]))
    _ = _ := by simp

/-- A single absolute constant allows the modulus and window width to vary
with the target scale. Each endpoint is at least two. -/
theorem grh_progression_pair_primes_lower_four (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q a : ℕ) (δ : ℝ), 4 ≤ X → 0 < q → a.Coprime q →
      0 < δ → δ ≤ 1 →
      C * (q.totient : ℝ) * Real.sqrt X * Real.log (2 * (q : ℝ) * X)^2 ≤ δ * X →
      δ / (4 * (q.totient : ℝ)) * X ≤ ((progressionPairPrimes q a δ X).card : ℝ) * Real.log X := by
  obtain ⟨K, hK, hθ⟩ := grh_progression_theta_bound H
  refine ⟨8 * K, by positivity, ?_⟩
  intro X q a δ hX hq ha hδ hδ₁ hwidth
  let lo := (1/2 : ℝ) * X
  let hi := ((1+δ)/2) * (X : ℝ)
  let B := K * Real.sqrt X * Real.log (2 * (q : ℝ) * X)^2
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hx : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hlo : 2 ≤ lo := by dsimp [lo]; linarith
  have hlh : lo ≤ hi := by
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)
  have hix : hi ≤ X := calc
    _ ≤ (1 : ℝ) * X := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X)
    _ = _ := one_mul _
  have endpoint (u : ℝ) (hu : 2 ≤ u) (huX : u ≤ X) :
      |progressionTheta q a u - u / q.totient| ≤ B := by
    refine (hθ q a hq ha u hu).trans ?_
    have hlog : 0 ≤ Real.log (2 * (q : ℝ) * u) :=
      zero_le_one.trans (one_le_ap_log (by exact_mod_cast hq) hu)
    have hlog' : Real.log (2 * (q : ℝ) * u) ≤ Real.log (2 * (q : ℝ) * X) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left huX (by positivity))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huX) hK.le)
      (pow_le_pow_left₀ hlog hlog' 2) (sq_nonneg _) (by positivity)
  have herr : 2 * B ≤ δ / (4 * (q.totient : ℝ)) * X := by
    rw [show δ / (4 * (q.totient : ℝ)) * X = δ * X / (4 * q.totient) by ring,
      le_div_iff₀ (by positivity)]
    calc
      _ = (8 * K) * q.totient * Real.sqrt X * Real.log (2 * (q : ℝ) * X)^2 := by
        dsimp only [B]
        ring
      _ ≤ _ := hwidth
  have hmain : hi / q.totient - lo / q.totient = 2 * (δ / (4 * (q.totient : ℝ)) * X) := by
    dsimp only [hi, lo]
    ring
  apply le_trans _ (progression_pair_theta_gap_le q a X hδ.le hδ₁)
  change δ / (4 * (q.totient : ℝ)) * X ≤ progressionTheta q a hi - progressionTheta q a lo
  linarith only [(abs_le.mp (endpoint hi (hlo.trans hlh) hix)).1,
    (abs_le.mp (endpoint lo hlo (hlh.trans hix))).2, hmain, herr]

/-- The normalization used by the existing Goldbach density transfer. -/
theorem grh_progression_pair_primes_lower (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q a : ℕ) (δ : ℝ), 4 ≤ X → 0 < q → a.Coprime q →
      0 < δ → δ ≤ 1 →
      C * (q.totient : ℝ) * Real.sqrt X * Real.log (2 * (q : ℝ) * X)^2 ≤ δ * X →
      δ / (8 * (q.totient : ℝ)) * X ≤ ((progressionPairPrimes q a δ X).card : ℝ) * Real.log X := by
  obtain ⟨C, hC, h⟩ := grh_progression_pair_primes_lower_four H
  refine ⟨C, hC, ?_⟩
  intro X q a δ hX hq ha hδ hδ₁ hwidth
  refine le_trans ?_ (h X q a δ hX hq ha hδ hδ₁ hwidth)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg X)
  exact div_le_div_of_nonneg_left hδ.le (by positivity [Nat.totient_pos.mpr hq])
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg q.totient))

/-- Each odd prime satisfies `p ≤ (p-1)²`. The factor two accounts for the
unique exceptional prime in Euler's product for the totient. -/
theorem modulus_le_two_totient_sq (q : ℕ) : q ≤ 2 * q.totient^2 := by
  let P := q.primeFactors
  have hodd : (∏ p ∈ P.erase 2, p) ≤ (∏ p ∈ P.erase 2, (p-1))^2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpl := (Nat.prime_of_mem_primeFactors hmem).two_le
    have h₂ : 2 ≤ p - 1 := by omega
    calc
      p ≤ (p-1)*2 := by omega
      _ ≤ (p-1)*(p-1) := Nat.mul_le_mul_left _ h₂
      _ = _ := (pow_two _).symm
  have hP : (∏ p ∈ P, p) ≤ 2 * (∏ p ∈ P, (p-1))^2 := by
    by_cases h₂ : 2 ∈ P
    · rw [← mul_prod_erase P (fun p => p) h₂, ← mul_prod_erase P (fun p => p-1) h₂]
      simpa using Nat.mul_le_mul_left 2 hodd
    · rw [erase_eq_of_notMem h₂] at hodd
      omega
  let d := q / (∏ p ∈ P, p)
  rw [Nat.totient_eq_div_primeFactors_mul]
  change q ≤ 2 * (d * ∏ p ∈ P, (p-1))^2
  calc
    q = d * ∏ p ∈ P, p := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd q)).symm
    _ ≤ d * (2 * (∏ p ∈ P, (p-1))^2) := Nat.mul_le_mul_left d hP
    _ ≤ d^2 * (2 * (∏ p ∈ P, (p-1))^2) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) d)
    _ = _ := by ring

/-- The same width restriction already places the modulus below the physical
window length. This applies to the maximum-multiplicity transfer. -/
theorem grh_window_modulus_le {X q : ℕ} {C δ : ℝ} (hX : 4 ≤ X) (hq : 0 < q)
    (hC : 2 ≤ C) (hδ₁ : δ ≤ 1)
    (hw : C*(q.totient:ℝ)*Real.sqrt X*Real.log (2*(q:ℝ)*X)^2 ≤ δ*X) :
    (q : ℝ) ≤ δ * X := by
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL := one_le_ap_log (q := (q : ℝ)) (by exact_mod_cast hq)
    (u := (X : ℝ)) (by exact_mod_cast (show 2 ≤ X by omega))
  have hbase : 2 * (q.totient : ℝ) * Real.sqrt X ≤ δ * X := by
    apply le_trans _ hw
    calc
      _ ≤ C * (q.totient : ℝ) * Real.sqrt X := by gcongr
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg
        (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) (one_le_pow₀ hL)
  have hφ : 2 * (q.totient : ℝ) ≤ Real.sqrt X := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hx)).mp
    rw [Real.mul_self_sqrt hx.le]
    exact hbase.trans (mul_le_of_le_one_left hx.le hδ₁)
  have hφ' : (q.totient : ℝ) ≤ Real.sqrt X := by linarith [Nat.cast_nonneg q.totient (α := ℝ)]
  calc
    (q : ℝ) ≤ 2 * (q.totient : ℝ)^2 := by exact_mod_cast modulus_le_two_totient_sq q
    _ = 2 * (q.totient : ℝ) * q.totient := by ring
    _ ≤ 2 * (q.totient : ℝ) * Real.sqrt X := mul_le_mul_of_nonneg_left hφ' (by positivity)
    _ ≤ δ * X := hbase

end GoldbachBridge.RoughReflection
