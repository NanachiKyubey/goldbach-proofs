import Goldbach.SieveRangeDefs

/-! Factor a rough integer into its largest prime and the remaining cofactor. -/

namespace Goldbach.SieveRangeGap

open Finset
open scoped Classical

noncomputable section

lemma phi_eq_one {z n : ℕ} :
    srPhi z n = 1 ↔ 0 < n ∧ ∀ q ∈ n.primeFactors, z ≤ q := by
  unfold srPhi
  split_ifs <;> simp_all

private lemma phi_of_dvd {z u n : ℕ} (hu : u ∣ n) (hn : srPhi z n = 1) :
    srPhi z u = 1 := by
  obtain ⟨hn₀, hrough⟩ := phi_eq_one.mp hn
  exact phi_eq_one.mpr ⟨Nat.pos_of_dvd_of_pos hu hn₀, fun q hq =>
    hrough q (Nat.primeFactors_mono hu hn₀.ne' hq)⟩

private lemma phi_mul_prime {z u q : ℕ} (hu : srPhi z u = 1) (hq : q.Prime) (hzq : z ≤ q) :
    srPhi z (u * q) = 1 := by
  obtain ⟨hu₀, hrough⟩ := phi_eq_one.mp hu
  refine phi_eq_one.mpr ⟨Nat.mul_pos hu₀ hq.pos, ?_⟩
  rw [Nat.primeFactors_mul hu₀.ne' hq.ne_zero, hq.primeFactors]
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · exact hrough r hr
  · rwa [mem_singleton.mp hr]

/-- A rough integer has a contribution of one for each distinct marked prime. -/
private lemma rough_weight {X n : ℕ} {p : SRParams} (hn : n ∈ srI X)
    (hrough : srPhi (srZ X p) n = 1) :
    srW X p n = Real.log (x X) * (1 - (srMarks X p n).card) := by
  have hmark (q : ℕ) (hq : q ∈ srMarks X p n) : srPhi (srZ X p) (n / q) = 1 :=
    phi_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)) hrough
  rw [srW, if_pos hn, hrough, sum_congr rfl hmark]
  simp

private def largest (u : ℕ) : ℕ := u.primeFactors.sup id

private lemma le_largest {u q : ℕ} (hq : q ∈ u.primeFactors) : q ≤ largest u :=
  le_sup (f := id) hq

private lemma largest_mem {u : ℕ} (hu : u.primeFactors.Nonempty) :
    largest u ∈ u.primeFactors := by
  obtain ⟨q, hq, he⟩ := exists_mem_eq_sup u.primeFactors hu id
  change u.primeFactors.sup id ∈ u.primeFactors
  rwa [he]

private lemma largest_mul_prime {u q : ℕ} (hu : 0 < u) (hq : q.Prime) (hle : largest u ≤ q) :
    largest (u * q) = q := by
  unfold largest
  rw [Nat.primeFactors_mul hu.ne' hq.ne_zero, hq.primeFactors, sup_union, sup_singleton]
  exact sup_eq_right.mpr hle

private lemma largest_lt_of_not_mem {u q : ℕ} (hq : 0 < q) (hle : largest u ≤ q) :
    q ∉ u.primeFactors ↔ largest u < q := by
  constructor
  · intro hn
    rcases u.primeFactors.eq_empty_or_nonempty with h | h
    · simpa [largest, h] using hq
    · exact lt_of_le_of_ne hle (fun he => hn (he ▸ largest_mem h))
  · exact fun h hm => (not_le_of_gt h) (le_largest hm)

def cofactorLimit (X : ℕ) (p : SRParams) : ℕ := X / 2 / srZ X p

def cofactors (X : ℕ) (p : SRParams) : Finset ℕ :=
  (Icc 1 (cofactorLimit X p)).filter fun u => srPhi (srZ X p) u = 1

private def primeFiberLo (X : ℕ) (p : SRParams) (u : ℕ) : ℕ :=
  max (X / 4 / u) (max (srZ X p - 1) (largest u - 1))

def primeFiber (X : ℕ) (p : SRParams) (u : ℕ) : Finset ℕ :=
  (Ioc (primeFiberLo X p u) (X / 2 / u)).filter Nat.Prime

def markCorrection (X : ℕ) (p : SRParams) (u : ℕ) : Finset ℕ :=
  (Ioc (max (primeFiberLo X p u) (largest u)) (min (X / 2 / u) (X / 2).sqrt)).filter Nat.Prime

private lemma mem_primeFiber {X u q : ℕ} {p : SRParams} (hu : 0 < u) :
    q ∈ primeFiber X p u ↔
      q.Prime ∧ u * q ∈ srI X ∧ srZ X p ≤ q ∧ largest u ≤ q := by
  simp only [primeFiber, primeFiberLo, mem_filter, mem_Ioc, srI, max_lt_iff,
    Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu, Nat.mul_comm q u]
  constructor
  · rintro ⟨⟨⟨hlo, hz, hl⟩, hhi⟩, hp⟩
    have hq := hp.pos
    exact ⟨hp, ⟨hlo, hhi⟩, by omega, by omega⟩
  · rintro ⟨hp, ⟨hlo, hhi⟩, hz, hl⟩
    have hq := hp.pos
    exact ⟨⟨⟨hlo, by omega, by omega⟩, hhi⟩, hp⟩

private lemma correction_filter (X : ℕ) (p : SRParams) (u : ℕ) :
    (primeFiber X p u).filter (fun q => q ≤ (X / 2).sqrt ∧ largest u < q) =
      markCorrection X p u := by
  ext q
  simp only [primeFiber, markCorrection, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  tauto

private lemma weight_in_fiber {X u q : ℕ} {p : SRParams} (hu : srPhi (srZ X p) u = 1)
    (hq : q ∈ primeFiber X p u) :
    srW X p (u * q) = Real.log (x X) *
      ((1 - (srMarks X p u).card) - if q ≤ (X / 2).sqrt ∧ largest u < q then 1 else 0) := by
  have hu₀ := (phi_eq_one.mp hu).1
  obtain ⟨hp, hi, hz, hlarge⟩ := (mem_primeFiber hu₀).mp hq
  rw [rough_weight hi (phi_mul_prime hu hp hz)]
  have hmarks : srMarks X p (u * q) =
      if q ≤ (X / 2).sqrt then insert q (srMarks X p u) else srMarks X p u := by
    unfold srMarks
    rw [Nat.primeFactors_mul hu₀.ne' hp.ne_zero, hp.primeFactors]
    by_cases hj : q ≤ (X / 2).sqrt
    · rw [if_pos hj]
      ext r
      by_cases hr : r = q
      · subst r
        simp [hz, hj]
      · simp [hr]
    · rw [if_neg hj]
      ext r
      by_cases hr : r = q
      · subst r
        simp [hj]
      · simp [hr]
  rw [hmarks]
  by_cases hj : q ≤ (X / 2).sqrt
  · rw [if_pos hj]
    by_cases hqu : q ∈ u.primeFactors
    · have hmark : q ∈ srMarks X p u := mem_filter.mpr ⟨hqu, hz, hj⟩
      have hnot : ¬largest u < q := not_lt_of_ge (le_largest hqu)
      simp [hmark, hj, hnot]
    · have hmark : q ∉ srMarks X p u := fun h => hqu (mem_filter.mp h).1
      have hlt := (largest_lt_of_not_mem hp.pos hlarge).mp hqu
      rw [card_insert_of_notMem hmark, if_pos ⟨hj, hlt⟩, Nat.cast_add, Nat.cast_one]
      ring
  · simp [hj]

/-- Regroup the twisted weight by the cofactor after removing one largest prime. -/
lemma twist_by_largest {X : ℕ} {p : SRParams} (hX : 4 ≤ X) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hsupport : ∀ j, srW X p j ≠ 0 → srPhi (srZ X p) j = 1) :
    (∑ j ∈ srI X, srWC X p j * χ (j : ZMod d)) =
      ∑ u ∈ cofactors X p, ∑ q ∈ primeFiber X p u, srWC X p (u * q) * χ (↑(u * q) : ZMod d) := by
  have hrestrict : (∑ j ∈ srI X, srWC X p j * χ (j : ZMod d)) =
      ∑ j ∈ (srI X).filter (fun j => srPhi (srZ X p) j = 1), srWC X p j * χ (j : ZMod d) := by
    refine (sum_subset (filter_subset _ _) (fun j hj hn => ?_)).symm
    have hz : srW X p j = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj, hsupport j h⟩)
    simp [srWC, hz]
  rw [hrestrict, sum_sigma']
  have hfactor {j : ℕ} (hj : j ∈ srI X) :
      largest j ∈ j.primeFactors := by
    have hlow := (mem_Ioc.mp hj).1
    exact largest_mem (Nat.nonempty_primeFactors.mpr (by omega))
  refine sum_nbij' (fun j => (⟨j / largest j, largest j⟩ : Σ _ : ℕ, ℕ))
    (fun b => b.1 * b.2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hi, hrough⟩ := mem_filter.mp hj
    have hq := hfactor hi
    have hqj := Nat.dvd_of_mem_primeFactors hq
    have hqz := (phi_eq_one.mp hrough).2 _ hq
    have he := Nat.div_mul_cancel hqj
    have hu := phi_of_dvd (Nat.div_dvd_of_dvd hqj) hrough
    have hu₀ := (phi_eq_one.mp hu).1
    have hlarge : largest (j / largest j) ≤ largest j := by
      apply Finset.sup_le
      intro r hr
      exact le_largest (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqj)
        (phi_eq_one.mp hrough).1.ne' hr)
    have hsize : j / largest j ≤ cofactorLimit X p := by
      have hz₀ : 0 < srZ X p := by
        have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
        exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx p.t)
      apply (Nat.le_div_iff_mul_le hz₀).mpr
      calc
        _ ≤ j / largest j * largest j := Nat.mul_le_mul_left _ hqz
        _ = j := he
        _ ≤ X / 2 := (mem_Ioc.mp hi).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀, hsize⟩, hu⟩,
      (mem_primeFiber hu₀).mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hqz, hlarge⟩⟩
    simpa only [he] using hi
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hrough := (mem_filter.mp hu).2
    obtain ⟨hp, hi, hz, _⟩ := (mem_primeFiber (phi_eq_one.mp hrough).1).mp hq
    exact mem_filter.mpr ⟨hi, phi_mul_prime hrough hp hz⟩
  · intro j hj
    exact Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))
  · rintro ⟨u, q⟩ hb
    obtain ⟨hu, hq⟩ := mem_sigma.mp hb
    have hu₀ := (mem_Icc.mp (mem_filter.mp hu).1).1
    obtain ⟨hp, _, _, hlarge⟩ := (mem_primeFiber hu₀).mp hq
    rw [largest_mul_prime hu₀ hp hlarge, Nat.mul_div_cancel _ hp.pos]
  · intro j hj
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors (hfactor (mem_filter.mp hj).1))]

/-- An added marked prime contributes on a second interval, with the repeated-prime case excluded. -/
lemma twist_fiber {X u d : ℕ} {p : SRParams} (hu : u ∈ cofactors X p)
    (χ : DirichletCharacter ℂ d) :
    (∑ q ∈ primeFiber X p u, srWC X p (u * q) * χ (↑(u * q) : ZMod d)) =
      (Real.log (x X) : ℂ) * χ (u : ZMod d) *
        (((1 - (srMarks X p u).card : ℝ) : ℂ) *
          (∑ q ∈ primeFiber X p u, χ (q : ZMod d)) -
          ∑ q ∈ markCorrection X p u, χ (q : ZMod d)) := by
  rw [← correction_filter, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [srWC, weight_in_fiber (mem_filter.mp hu).2 hq, Nat.cast_mul, map_mul,
    Complex.ofReal_mul, Complex.ofReal_sub]
  by_cases h : q ≤ (X / 2).sqrt ∧ largest u < q <;> simp [h] <;> ring

/-- The base mark coefficient is bounded on every nonempty fiber. -/
lemma mark_coefficient_le {X u : ℕ} {p : SRParams} (hX : 1 < X) (hu : u ∈ cofactors X p)
    (hne : (primeFiber X p u).Nonempty)
    (habs : ∀ j, |srW X p j| ≤ 2 * Real.log (x X)) :
    |1 - ((srMarks X p u).card : ℝ)| ≤ 3 := by
  obtain ⟨q, hq⟩ := hne
  let bit : ℝ := if q ≤ (X / 2).sqrt ∧ largest u < q then 1 else 0
  let coeff : ℝ := 1 - (srMarks X p u).card
  have hlog : 0 < Real.log (x X) := Real.log_pos (Nat.one_lt_cast.mpr hX)
  have hdiff : |coeff - bit| ≤ 2 := by
    have h := habs (u * q)
    rw [weight_in_fiber (mem_filter.mp hu).2 hq, abs_mul, abs_of_pos hlog] at h
    apply le_of_mul_le_mul_left _ hlog
    simpa only [coeff, bit, mul_comm (Real.log (x X)) 2] using h
  have hbit : |bit| ≤ 1 := by dsimp [bit]; split_ifs <;> norm_num
  calc
    |coeff| = |(coeff - bit) + bit| := by rw [sub_add_cancel]
    _ ≤ |coeff - bit| + |bit| := abs_add_le _ _
    _ ≤ 3 := by linarith only [hdiff, hbit]

end
end Goldbach.SieveRangeGap
