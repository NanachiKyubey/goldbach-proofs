import GBLinnikSelbergWeighted
import Mathlib.Data.Nat.Totient
open Finset OAI.Problem337.SelbergOptimal OAI.Problem337.SelbergError
open scoped ArithmeticFunction.Moebius

namespace GBLinnikSelbergWeighted

theorem abs_optimalWeight_multiples (s : BoundingSieve) {z a : ℕ}
    (hz : 1 ≤ z) (ha : a ∣ s.prodPrimes) :
    |optimalWeight s z a| =
      (s.nu a)⁻¹ / normalizer s z *
        (∑ t ∈ s.prodPrimes.divisors, if a ∣ t then
           (if t ≤ z then s.selbergTerms t else 0) else 0) := by
  classical
  have hG := normalizer_pos s hz
  have hν := s.nu_pos_of_dvd_prodPrimes ha
  have hμ : |(μ a : ℝ)| = 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (s.squarefree_of_dvd_prodPrimes ha)
  have hterm := s.selbergTerms_pos ha
  have hcomp : (∑ t ∈ s.prodPrimes.divisors, if a ∣ t then
           (if t ≤ z then s.selbergTerms t else 0) else 0) =
      s.selbergTerms a * complementNormalizer s z a := by
    rw [sum_multiples_eq _ _ s.prodPrimes_ne_zero ha, complementNormalizer, mul_sum]
    apply sum_congr rfl
    intro t ht
    have htd := Nat.dvd_of_mem_divisors ht
    have hat : a * t ∣ s.prodPrimes := by
      simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd ha).1 htd
    have hac := Nat.coprime_of_squarefree_mul (s.squarefree_of_dvd_prodPrimes hat)
    have hap : 0 < a := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero ha)
    have hiff : a * t ≤ z ↔ t ≤ z / a := by rw [Nat.le_div_iff_mul_le hap, Nat.mul_comm]
    simp only [hiff]
    split_ifs
    · exact s.selbergTerms_isMultiplicative.map_mul_of_coprime hac
    · simp
  have hcomp0 : 0 ≤ complementNormalizer s z a := by
    unfold complementNormalizer
    apply sum_nonneg
    intro t ht
    split_ifs
    · exact (s.selbergTerms_pos ((Nat.dvd_of_mem_divisors ht).trans (Nat.div_dvd_of_dvd ha))).le
    · rfl
  rw [optimalWeight_formula s z a ha, abs_mul, abs_div, abs_div, abs_mul, hμ, one_mul,
      abs_of_pos hterm, abs_of_pos hν, abs_of_pos hG, abs_of_nonneg hcomp0, hcomp]
  ring

/-- Exact L¹ mass of the optimal one-dimensional Selberg coefficients. -/
theorem sum_abs_optimalWeight_totient (s : BoundingSieve) {z : ℕ}
    (hz : 1 ≤ z)
    (hν : ∀ a, a ∣ s.prodPrimes → s.nu a = (a.totient : ℝ)⁻¹) :
    (∑ a ∈ s.prodPrimes.divisors, |optimalWeight s z a|) =
      (∑ t ∈ s.prodPrimes.divisors.filter (· ≤ z),
         (t : ℝ) * s.selbergTerms t) / normalizer s z := by
  classical
  let P := s.prodPrimes.divisors
  let G := normalizer s z
  calc
    _ = ∑ a ∈ P, ∑ t ∈ P,
         if a ∣ t then (if t ≤ z then (a.totient : ℝ) / G * s.selbergTerms t else 0) else 0 := by
      apply sum_congr rfl
      intro a ha
      have had := Nat.dvd_of_mem_divisors ha
      rw [abs_optimalWeight_multiples s hz had, hν a had, inv_inv, mul_sum]
      exact sum_congr rfl fun t ht => by split_ifs <;> simp [G]
    _ = ∑ t ∈ P, ∑ a ∈ P,
         if a ∣ t then (if t ≤ z then (a.totient : ℝ) / G * s.selbergTerms t else 0) else 0 := sum_comm
    _ = (∑ t ∈ P, if t ≤ z then (t : ℝ) * s.selbergTerms t else 0) * G⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors ht)]
      split_ifs with ht'
      · simp_rw [div_eq_mul_inv, mul_assoc, ← sum_mul]
        simp only [← Nat.cast_sum, Nat.sum_totient]
        ring
      · simp
    _ = _ := by rw [sum_filter, div_eq_mul_inv]

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.sum_abs_optimalWeight_totient

namespace GBLinnikSelbergWeighted

/-- Stronger weighted remainder, with the exact L¹ mass rather than the
    number of coefficients. Applicable before any finite certificate. -/
theorem weighted_L1_sq (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (R : ℝ)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, d ≤ z*z → |s.rem d| ≤ R) :
    s.siftedSum ≤ s.totalMass / normalizer s z +
      (∑ a ∈ s.prodPrimes.divisors, |optimalWeight s z a|)^2 * R := by
  let f := optimalWeight s z
  refine (siftedSum_le s hz).trans (add_le_add_right ?_ _)
  refine (errSum_lambdaSquared_le s f).trans ?_
  calc
    _ ≤ ∑ a ∈ s.prodPrimes.divisors, ∑ b ∈ s.prodPrimes.divisors,
          |f a| * |f b| * R := by
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      by_cases haz : a ≤ z
      · by_cases hbz : b ≤ z
        · have hld : Nat.lcm a b ∣ s.prodPrimes :=
            Nat.lcm_dvd_iff.mpr ⟨Nat.dvd_of_mem_divisors ha, Nat.dvd_of_mem_divisors hb⟩
          have hlm : Nat.lcm a b ≤ a*b := Nat.le_of_dvd
            (Nat.mul_pos (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul a b)
          exact mul_le_mul_of_nonneg_left
            (hrem _ (Nat.mem_divisors.mpr ⟨hld, s.prodPrimes_ne_zero⟩)
              (hlm.trans (Nat.mul_le_mul haz hbz))) (by positivity)
        · simp [f, optimalWeight_eq_zero_of_lt _ (Nat.lt_of_not_ge hbz)]
      · simp [f, optimalWeight_eq_zero_of_lt _ (Nat.lt_of_not_ge haz)]
    _ = _ := by simp only [← sum_mul, ← mul_sum, sq, f]

/-- Normalization with an admissible squared L¹ budget. This is precisely
    the inequality giving the sharper certificate's unmultiplied AP term. -/
theorem weighted_normalized_L1 (S E G Ggood F R count logN C exceptional L1 : ℝ)
    (hE : 0 < E) (hG : 0 < G) (hGgood : 0 < Ggood)
    (hF : 1 ≤ F) (hC : 0 < C) (hlog : 0 ≤ logN)
    (hR : 0 ≤ R) (hex : 0 ≤ exceptional)
    (hcomp : G ≤ F * Ggood)
    (hL1 : G * L1^2 ≤ F * count^2)
    (hS : S ≤ logN * (E / Ggood + L1^2 * R + exceptional)) :
    S / (C * F * E) ≤
      (logN / (C * G)) *
        (1 + (count^2 * R + exceptional * G) / E) := by
  have hF' : 0 < F := lt_of_lt_of_le zero_lt_one hF
  have hmain : E / Ggood ≤ F * (E / G) := by
    apply (div_le_iff₀ hGgood).2
    calc
      E = (E / G) * G := by field_simp
      _ ≤ (E / G) * (F * Ggood) := mul_le_mul_of_nonneg_left hcomp (by positivity)
      _ = _ := by ring
  have hL1' : L1^2 * R ≤ F * (count^2 * R / G) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hG).2
    rw [show L1 ^ 2 * R * G = G * L1^2 * R by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hL1 hR
  have hex' : exceptional ≤ F * exceptional := by simpa using mul_le_mul_of_nonneg_right hF hex
  apply (div_le_iff₀ (by positivity : 0 < C * F * E)).2
  calc
    S ≤ logN * (E / Ggood + L1^2 * R + exceptional) := hS
    _ ≤ logN * (F * (E / G) + F * (count^2 * R / G) + F * exceptional) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmain, hL1', hex']) hlog
    _ = _ := by field_simp; ring

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.weighted_L1_sq
#print axioms GBLinnikSelbergWeighted.weighted_normalized_L1

namespace GBLinnikSelbergWeighted

/-- A finite outward certificate on a superset of the good divisors is
    sufficient for the exact L¹ budget, via compensation. -/
theorem l1_budget_of_superset_cert (G Ggood F Fupper A Aupper count : ℝ)
    (hG : 0 < G) (hgood : 0 < Ggood) (hF : 0 < F)
    (hA : 0 ≤ A) (hAupper : A ≤ Aupper) (hFupper : F ≤ Fupper)
    (hcomp : G ≤ F * Ggood)
    (hcert : Fupper * Aupper^2 ≤ G * count^2) :
    G * (A / Ggood)^2 ≤ F * count^2 := by
  have hupper0 : 0 ≤ Aupper := hA.trans hAupper
  have hFs : F * A^2 ≤ G * count^2 := calc
    _ ≤ F * Aupper^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hAupper _) hF.le
    _ ≤ Fupper * Aupper^2 := mul_le_mul_of_nonneg_right hFupper (sq_nonneg _)
    _ ≤ _ := hcert
  have hmain : A / Ggood ≤ F * A / G := by
    apply (div_le_div_iff₀ hgood hG).2
    calc
      A * G ≤ A * (F*Ggood) := mul_le_mul_of_nonneg_left hcomp hA
      _ = _ := by ring
  calc
    _ ≤ G * (F*A/G)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmain _) hG.le
    _ = (F / G) * (F * A^2) := by field_simp
    _ ≤ (F / G) * (G * count^2) := mul_le_mul_of_nonneg_left hFs (by positivity)
    _ = _ := by field_simp

end GBLinnikSelbergWeighted

#print axioms GBLinnikSelbergWeighted.l1_budget_of_superset_cert
