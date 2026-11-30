import GBLinnikSelbergOptimal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Finset OAI.Problem337.SelbergOptimal OAI.Problem337.SelbergError

namespace GBLinnikSelbergWeighted

noncomputable section

/-- Retain only pairs of actual supported coefficients, with no combinatorial loss in
    the uniform local remainder envelope. -/
theorem weighted_cnt_sq (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (R : ℝ)
    (hR : 0 ≤ R)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, d ≤ z*z → |s.rem d| ≤ R) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      (((s.prodPrimes.divisors.filter (· ≤ z)).card : ℕ) : ℝ)^2 * R := by
  classical
  let lam := optimalWeight s z
  let D := s.prodPrimes.divisors
  let E := D.filter (· ≤ z)
  have hb (a : ℕ) (ha : a ∈ D) : |lam a| ≤ 1 := by
    have hd : a ∣ s.prodPrimes := Nat.dvd_of_mem_divisors ha
    dsimp only [lam]
    rw [optimalWeight_formula s z a hd, complementNormalizer]
    convert abs_normalized_complement_le_one s hz hd using 2; ring
  have hterm (a : ℕ) (ha : a ∈ D) (b : ℕ) (hb' : b ∈ D) :
      |lam a| * |lam b| * |s.rem (Nat.lcm a b)| ≤
        (if a ≤ z then 1 else 0) * ((if b ≤ z then 1 else 0) * R) := by
    by_cases haz : a ≤ z
    · by_cases hbz : b ≤ z
      · simp only [haz, hbz, ite_true, one_mul]
        have hl : Nat.lcm a b ∣ s.prodPrimes :=
          Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb'⟩
        have hle : Nat.lcm a b ≤ z*z := (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb')) (Nat.lcm_dvd_mul a b)).trans (Nat.mul_le_mul haz hbz)
        calc
          _ ≤ |lam a| * |lam b| * R := mul_le_mul_of_nonneg_left
            (hrem _ (Nat.mem_divisors.mpr ⟨hl, s.prodPrimes_ne_zero⟩) hle) (by positivity)
          _ ≤ 1 * 1 * R := mul_le_mul_of_nonneg_right
            (mul_le_mul (hb a ha) (hb b hb') (abs_nonneg _) (by norm_num)) hR
          _ = _ := by norm_num
      · simp [hbz, lam, optimalWeight_eq_zero_of_lt _ (Nat.lt_of_not_ge hbz)]
    · simp [haz, lam, optimalWeight_eq_zero_of_lt _ (Nat.lt_of_not_ge haz)]
  have herr : s.errSum (BoundingSieve.lambdaSquared lam) ≤ (E.card : ℝ)^2 * R := by
    refine (errSum_lambdaSquared_le _ _).trans ?_
    calc
      _ ≤ ∑ a ∈ D, ∑ b ∈ D, (if a ≤ z then 1 else 0) * ((if b ≤ z then 1 else 0) * R) :=
        sum_le_sum fun a ha => sum_le_sum fun b hB => hterm a ha b hB
      _ = (E.card : ℝ)^2 * R := by
        simp only [← mul_sum, ← sum_mul]
        simp [E]; ring
  exact (siftedSum_le s hz).trans (add_le_add_right herr _)

end
end GBLinnikSelbergWeighted
#print axioms GBLinnikSelbergWeighted.weighted_cnt_sq

namespace GBLinnikSelbergWeighted

/-- Exact phi-star normalizer for the actual admissible sieve-prime product. -/
theorem normalizer_phiStar (s : BoundingSieve) (z : ℕ)
    (hodd : Odd s.prodPrimes)
    (hnu : ∀ p, Nat.Prime p → p ∣ s.prodPrimes →
      s.nu p = 1 / ((p : ℝ) - 1)) :
    normalizer s z = ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z),
      1 / (∏ p ∈ d.primeFactors, ((p : ℝ) - 2)) := by
  classical
  rw [normalizer, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs
  · rw [BoundingSieve.selbergTerms_apply, ← s.prod_primeFactors_nu (Nat.dvd_of_mem_divisors hd),
      ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    have hp3 : (2:ℝ) < (p:ℝ) := by exact_mod_cast (show 2 < p by have := hp'.two_le; omega)
    have h1 : (p:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p:ℝ) - 2 ≠ 0 := by linarith
    rw [hnu p hp' hpd]
    have he : 1 - 1 / ((p:ℝ) - 1) = ((p:ℝ)-2)/((p:ℝ)-1) := by
      field_simp; ring
    rw [he, inv_div]
    field_simp
  · rfl

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.normalizer_phiStar

namespace GBLinnikSelbergWeighted

/-- Deleting the bad shift divisors costs at most their full Euler product.
    This is the needed direction for reintroducing the unrestricted normalizer. -/
theorem normalizer_delete_le (s : BoundingSieve) (z : ℕ) {bad : ℕ}
    (hbad : bad ∣ s.prodPrimes) :
    normalizer s z ≤
      (s.selbergTerms bad / s.nu bad) *
        (∑ t ∈ (s.prodPrimes / bad).divisors, if t ≤ z then s.selbergTerms t else 0) := by
  classical
  rw [normalizer_decompose s z hbad, ← sum_selbergTerms_divisors s hbad, sum_mul]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have he0 := (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors he).trans hbad)).le
  have ht0 := (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd hbad))).le
  by_cases h : t ≤ z
  · rw [ite_eq_left h]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg he0 ht0
  · have h' : ¬ e * t ≤ z := by
      intro hez
      apply h
      have he1 := Nat.pos_of_mem_divisors he
      exact (by simpa using (Nat.mul_le_mul_right t he1) : t ≤ e * t).trans hez
    simp [h,h']

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.normalizer_delete_le

namespace GBLinnikSelbergWeighted

/-- Selberg sieve upper bound rescaled into the real expression enclosed by
    selberg_C_sin2_finite. The preceding analytic and arithmetic hypotheses
    remain explicit. C is the unrestricted two-prime Euler factor. -/
theorem weighted_normalized (S E G Ggood F R count logN C exceptional : ℝ)
    (hE : 0 < E) (hG : 0 < G) (hGgood : 0 < Ggood)
    (hF : 1 ≤ F) (hC : 0 < C) (hlog : 0 ≤ logN)
    (hR : 0 ≤ R) (hex : 0 ≤ exceptional)
    (hcomp : G ≤ F * Ggood)
    (hS : S ≤ logN * (E / Ggood + count^2 * R + exceptional)) :
    S / (C * F * E) ≤
      (logN / (C * G)) *
        (1 + (count^2 * R * G + exceptional * G) / E) := by
  have hF' : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have hmain : E / Ggood ≤ F * (E / G) := by
    apply (div_le_iff₀ hGgood).2
    calc
      E = (E / G) * G := by field_simp
      _ ≤ (E / G) * (F * Ggood) := mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = _ := by ring
  have hrema : count^2 * R + exceptional ≤ F * (count^2 * R + exceptional) := by
    have hh : 0 ≤ count^2 * R + exceptional := by positivity
    simpa using mul_le_mul_of_nonneg_right hF hh
  apply (div_le_iff₀ (by positivity : 0 < C * F * E)).2
  calc
    S ≤ logN * (E / Ggood + count^2 * R + exceptional) := hS
    _ ≤ logN * (F * (E / G) + F * (count^2 * R + exceptional)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmain, hrema]) hlog
    _ = _ := by field_simp

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.weighted_normalized
