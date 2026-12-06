import Goldbach.SieveRangeMeanAuxSigns
import Goldbach.SieveRangeMeanAuxPrime

/-! The two composite losses. Factor lists retain multiplicity, while the support
of each loss is bounded by an image of a finite set of prime tuples. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRangeMean

private def lossSupport (X : ℕ) (p : SRParams) (j : ℕ) : Finset ℕ :=
  (srI X).filter fun n => ¬ n.Prime ∧ n.primeFactorsList.length = j ∧ srW X p n ≠ 0

private lemma loss_le_of_support {X j : ℕ} {p : SRParams} {B : Finset ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hB : ∀ n ∈ lossSupport X p j, n ∈ B ∧ -srW X p n ≤ C) :
    srLoss X p j ≤ C * B.card := by
  have hsum : srLoss X p j = ∑ n ∈ lossSupport X p j, -srW X p n := by
    simp only [srLoss, lossSupport, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hw : srW X p n = 0 <;> simp [hw]
  rw [hsum]
  calc
    _ ≤ ∑ _n ∈ lossSupport X p j, C := sum_le_sum fun n hn => (hB n hn).2
    _ = C * (lossSupport X p j).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card fun n hn => (hB n hn).1)) hC

private lemma semiprime_cost {X : ℕ} {p : SRParams}
    (hrough : ∀ n, srW X p n ≠ 0 → srPhi (srZ X p) n = 1)
    (hnonpos : ∀ n, ¬ n.Prime → srW X p n ≤ 0) :
    srLoss X p 2 ≤ Real.log (x X) * (((X / 2).sqrt.primeCounting : ℝ) ^ 2) := by
  let P := Nat.primesLE (X / 2).sqrt
  let B := (P ×ˢ P).image (fun d => d.1 * d.2)
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hcost : srLoss X p 2 ≤ Real.log (x X) * B.card := by
    refine loss_le_of_support hlog fun n hn => ?_
    obtain ⟨hI, hnp, hlen, hw⟩ := mem_filter.mp hn
    have hphi := hrough n hw
    have hW : srW X p n = Real.log (x X) * (1 - (srMarks X p n).card) := by
      rw [weight_in_interval hI, hphi, one_mul]
    have hneg : srW X p n < 0 := lt_of_le_of_ne (hnonpos n hnp) hw
    have hmarks : 1 < (srMarks X p n).card := by
      by_contra! h
      rw [hW] at hneg
      have h' : ((srMarks X p n).card : ℝ) ≤ 1 := by exact_mod_cast h
      exact hneg.not_ge (mul_nonneg hlog (sub_nonneg.mpr h'))
    have hcard : ((srMarks X p n).card : ℝ) ≤ 2 :=
      Nat.cast_le.mpr ((marks_card_le_length X p n).trans_eq hlen)
    have hweight : -srW X p n ≤ Real.log (x X) := by
      rw [hW, ← mul_neg]
      have h : -(1 - ((srMarks X p n).card : ℝ)) ≤ 1 := by linarith only [hcard]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hlog
    obtain ⟨r, hr, s, hs, hrs⟩ := one_lt_card.mp hmarks
    obtain ⟨u, v, hlist⟩ := List.length_eq_two.mp hlen
    have hprod : r * s = n := by
      have hrlist := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (mem_filter.mp hr).1
      have hslist := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (mem_filter.mp hs).1
      simp only [hlist, List.mem_cons, List.not_mem_nil, or_false] at hrlist hslist
      have hnprod : u * v = n := by
        simpa [hlist] using Nat.prod_primeFactorsList (phi_eq_one_iff.mp hphi).1.ne'
      rcases hrlist with rfl | rfl <;> rcases hslist with rfl | rfl
      · exact (hrs rfl).elim
      · exact hnprod
      · simpa only [mul_comm] using hnprod
      · exact (hrs rfl).elim
    have marked_prime (q : ℕ) (hq : q ∈ srMarks X p n) : q ∈ P := by
      obtain ⟨hqf, _, hqJ⟩ := mem_filter.mp hq
      exact Nat.mem_primesLE.mpr ⟨hqJ, Nat.prime_of_mem_primeFactors hqf⟩
    exact ⟨mem_image.mpr ⟨(r, s), mem_product.mpr ⟨marked_prime r hr, marked_prime s hs⟩,
      hprod⟩, hweight⟩
  refine hcost.trans (mul_le_mul_of_nonneg_left ?_ hlog)
  have hcard : B.card ≤ P.card ^ 2 := by
    calc
      _ ≤ (P ×ˢ P).card := card_image_le
      _ = _ := by rw [card_product, pow_two]
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  exact_mod_cast hcard

private lemma triple_rpow_bounds {y r q s : ℝ} (hy : 0 < y) (hr : 0 ≤ r)
    (hrq : r ≤ q) (hqs : q ≤ s) (hprod : r * q * s ≤ y) (hmin : y ^ (1 / 4 : ℝ) ≤ r) :
    r ≤ y ^ (1 / 3 : ℝ) ∧ q ≤ y ^ (3 / 8 : ℝ) ∧ r * q ≤ y ^ (2 / 3 : ℝ) := by
  have hq := hr.trans hrq
  have hrq₀ := mul_nonneg hr hq
  have hcube : r ^ (3 : ℕ) ≤ r * q * s := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrq hr) (hrq.trans hqs) hr hrq₀
  have hrcube : (y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = y := by
    rw [← Real.rpow_mul_natCast hy.le]
    norm_num
  have hrUpper : r ≤ y ^ (1 / 3 : ℝ) :=
    (pow_le_pow_iff_left₀ hr (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
      ((hcube.trans hprod).trans_eq hrcube.symm)
  have hquart : y ^ (1 / 4 : ℝ) * (y ^ (3 / 8 : ℝ)) ^ (2 : ℕ) = y := by
    rw [← Real.rpow_mul_natCast hy.le, ← Real.rpow_add hy]
    norm_num
  have hqlower : y ^ (1 / 4 : ℝ) * q ^ 2 ≤ r * q * s := calc
    _ ≤ r * q ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg q)
    _ ≤ _ := by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hqs hrq₀
  have hqUpper : q ≤ y ^ (3 / 8 : ℝ) := by
    apply (pow_le_pow_iff_left₀ hq (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    exact le_of_mul_le_mul_left ((hqlower.trans hprod).trans_eq hquart.symm)
      (Real.rpow_pos_of_pos hy _)
  have hpair : (r * q) ^ (2 : ℕ) ≤ (y ^ (2 / 3 : ℝ)) ^ (2 : ℕ) := calc
    _ ≤ (r * q) * (r * s) := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqs hr) hrq₀
    _ = r * (r * q * s) := by ring
    _ ≤ r * y := mul_le_mul_of_nonneg_left hprod hr
    _ ≤ y ^ (1 / 3 : ℝ) * y := mul_le_mul_of_nonneg_right hrUpper hy.le
    _ = y ^ (1 / 3 : ℝ) * y ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_add hy, ← Real.rpow_mul_natCast hy.le]
      norm_num
  exact ⟨hrUpper, hqUpper,
    (pow_le_pow_iff_left₀ hrq₀ (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp hpair⟩

private lemma mem_band_of_bounds {X q : ℕ} {b : ℝ} (hq : q.Prime)
    (hlo : x X ^ (1 / 4 : ℝ) ≤ q) (hhi : (q : ℝ) ≤ x X ^ b) : q ∈ srPrimeBand X b :=
  mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.ceil_le.mpr hlo, (Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mpr hhi⟩, hq⟩

private lemma mem_slice_of_mul_mem_interval {X k q : ℕ} (hk : 0 < k) (hq : q.Prime)
    (h : k * q ∈ srI X) : q ∈ srPrimeSlice X k := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp h
  apply mem_filter.mpr
  refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hk).mpr ?_, (Nat.le_div_iff_mul_le hk).mpr ?_⟩, hq⟩
  · simpa only [mul_comm q k] using hlo
  · simpa only [mul_comm q k] using hhi

private lemma triple_cost {X : ℕ} {p : SRParams} (hX : 1 ≤ X)
    (hrough : ∀ n, srW X p n ≠ 0 → srPhi (srZ X p) n = 1)
    (habs : ∀ n, |srW X p n| ≤ 2 * Real.log (x X))
    (hslice : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ x X ^ (2 / 3 : ℝ) →
      Real.log (x X) * (srPrimeSlice X k).card ≤ (7 / 2 : ℝ) * (x X / (4 * k))) :
    srLoss X p 3 ≤ 2 * ((7 / 2 : ℝ) * (x X / 4)) *
      (srHarm X (1 / 3) * srHarm X (3 / 8)) := by
  let P := srPrimeBand X (1 / 3)
  let Q := srPrimeBand X (3 / 8)
  let E := (P ×ˢ Q).filter fun d => ((d.1 * d.2 : ℕ) : ℝ) ≤ x X ^ (2 / 3 : ℝ)
  let products (d : ℕ × ℕ) := (srPrimeSlice X (d.1 * d.2)).image fun s => d.1 * d.2 * s
  let B := E.biUnion products
  have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr hX
  have hx : 0 < x X := zero_lt_one.trans_le hx₁
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hsupp : lossSupport X p 3 ⊆ B := by
    intro n hn
    obtain ⟨hI, _, hlen, hw⟩ := mem_filter.mp hn
    obtain ⟨hn₀, hrough'⟩ := phi_eq_one_iff.mp (hrough n hw)
    obtain ⟨r, q, s, hlist⟩ := List.length_eq_three.mp hlen
    have hprod : r * q * s = n := by
      simpa [hlist, mul_assoc] using Nat.prod_primeFactorsList hn₀.ne'
    have hmem (v : ℕ) (hv : v ∈ [r, q, s]) : v ∈ n.primeFactorsList := by
      simpa only [hlist] using hv
    have hrmem := hmem r (by simp)
    have hr := Nat.prime_of_mem_primeFactorsList hrmem
    have hq := Nat.prime_of_mem_primeFactorsList (hmem q (by simp))
    have hs := Nat.prime_of_mem_primeFactorsList (hmem s (by simp))
    have hsort := (Nat.primeFactorsList_sorted n).pairwise
    rw [hlist] at hsort
    have hrq : r ≤ q := (List.pairwise_cons.mp hsort).1 _ (by simp)
    have hqs : q ≤ s := (List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ (by simp)
    have hprodR : (r : ℝ) * q * s ≤ x X := by
      change (r : ℝ) * q * s ≤ (X : ℝ)
      exact_mod_cast (hprod.trans_le ((mem_Ioc.mp hI).2.trans (Nat.div_le_self X 2)))
    have hz : srZ X p ≤ r := hrough' r (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hrmem)
    have hmin : x X ^ (1 / 4 : ℝ) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hx₁ p.quarter_lt.le).trans
        ((Nat.le_ceil (x X ^ p.t)).trans (Nat.cast_le.mpr hz))
    obtain ⟨hrhi, hqhi, hkhi⟩ := triple_rpow_bounds hx (Nat.cast_nonneg r)
      (Nat.cast_le.mpr hrq) (Nat.cast_le.mpr hqs) hprodR hmin
    have hrP : r ∈ P := mem_band_of_bounds hr hmin hrhi
    have hqQ : q ∈ Q := mem_band_of_bounds hq (hmin.trans (Nat.cast_le.mpr hrq)) hqhi
    refine mem_biUnion.mpr ⟨(r, q), mem_filter.mpr ⟨mem_product.mpr ⟨hrP, hqQ⟩, ?_⟩, ?_⟩
    · simpa only [Nat.cast_mul] using hkhi
    · refine mem_image.mpr ⟨s, mem_slice_of_mul_mem_interval (Nat.mul_pos hr.pos hq.pos) hs ?_,
        hprod⟩
      rwa [hprod]
  have hsize (d : ℕ × ℕ) (hd : d ∈ E) :
      Real.log (x X) * (products d).card ≤ (7 / 2 : ℝ) * (x X / 4) *
        ((d.1 : ℝ)⁻¹ * (d.2 : ℝ)⁻¹) := by
    obtain ⟨hPQ, hk⟩ := mem_filter.mp hd
    obtain ⟨hd₁, hd₂⟩ := mem_product.mp hPQ
    have h₁ := (mem_filter.mp hd₁).2.pos
    have h₂ := (mem_filter.mp hd₂).2.pos
    calc
      _ ≤ Real.log (x X) * (srPrimeSlice X (d.1 * d.2)).card :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) hlog
      _ ≤ (7 / 2 : ℝ) * (x X / (4 * (d.1 * d.2 : ℕ))) :=
        hslice (d.1 * d.2) (Nat.mul_pos h₁ h₂) hk
      _ = _ := by
        rw [Nat.cast_mul]
        field_simp [Nat.cast_ne_zero.mpr h₁.ne', Nat.cast_ne_zero.mpr h₂.ne']
  have hsum : ∑ d ∈ P ×ˢ Q, (d.1 : ℝ)⁻¹ * (d.2 : ℝ)⁻¹ =
      srHarm X (1 / 3) * srHarm X (3 / 8) := by
    rw [sum_product, srHarm, srHarm, Finset.sum_mul_sum]
  calc
    srLoss X p 3 ≤ (2 * Real.log (x X)) * B.card :=
      loss_le_of_support (by positivity) fun n hn => ⟨hsupp hn, (neg_le_abs _).trans (habs n)⟩
    _ ≤ (2 * Real.log (x X)) * ((∑ d ∈ E, (products d).card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    _ = 2 * ∑ d ∈ E, Real.log (x X) * (products d).card := by
      push_cast
      simp only [mul_sum, mul_assoc]
    _ ≤ 2 * ∑ d ∈ E, (7 / 2 : ℝ) * (x X / 4) * ((d.1 : ℝ)⁻¹ * (d.2 : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hsize) (by norm_num)
    _ ≤ 2 * ∑ d ∈ P ×ˢ Q, (7 / 2 : ℝ) * (x X / 4) * ((d.1 : ℝ)⁻¹ * (d.2 : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity) (by norm_num)
    _ = _ := by
      rw [← mul_sum, hsum]
      ring

end SieveRangeMean

open SieveRangeMean

/-- Total negative mass of semiprimes and of products of three primes. -/
theorem sr_composite_cost_of : sr_composite_cost := by
  intro H p
  obtain ⟨Xs, hXs, hs⟩ := sr_signs_of p
  obtain ⟨Xp, _, hp⟩ := sr_prime_inputs_of H
  refine ⟨max Xs Xp, hXs.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hXsX := (le_max_left Xs Xp).trans hX
  have hX₁ : 1 ≤ X := by omega
  obtain ⟨_, htwo, hslice, hband₁, hband₂⟩ := hp X ((le_max_right _ _).trans hX)
  have hrough (n : ℕ) := (hs X hXsX n).2.2.2.1
  refine ⟨(semiprime_cost hrough (fun n => (hs X hXsX n).2.2.1)).trans htwo, ?_⟩
  have hx₀ : 0 ≤ x X := Nat.cast_nonneg X
  have hH₂ : 0 ≤ srHarm X (3 / 8) := sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ 2 * ((7 / 2 : ℝ) * (x X / 4)) * (srHarm X (1 / 3) * srHarm X (3 / 8)) :=
      triple_cost hX₁ hrough (fun n => (hs X hXsX n).1) hslice
    _ ≤ 2 * ((7 / 2 : ℝ) * (x X / 4)) * ((3 / 10 : ℝ) * (5 / 12)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hband₁ hband₂ hH₂ (by norm_num)) (by positivity)
    _ = _ := by ring

end
end Goldbach
