import Goldbach.LinnikConstantsAuxDivisors
import Goldbach.GeneralModel
import Goldbach.ModelMajorAux1
import Mathlib.NumberTheory.EulerProduct.Basic

/-! Absolute convergence and the Euler factors of the full Goldbach series. -/

namespace Goldbach.Linnik

open Finset
open scoped Classical ArithmeticFunction.Moebius
noncomputable section

def singularCoeff (n q : ℕ) : ℝ :=
  ((μ q : ℤ) : ℝ)^2 * (ramanujanInt q n : ℝ) / (q.totient : ℝ)^2

@[simp] lemma singularCoeff_zero (n : ℕ) : singularCoeff n 0 = 0 := by
  simp [singularCoeff]

@[simp] lemma singularCoeff_one (n : ℕ) : singularCoeff n 1 = 1 := by
  simp [singularCoeff, ramanujanInt]

private lemma singularCoeff_of_not_squarefree {n q : ℕ} (hq : ¬Squarefree q) :
    singularCoeff n q = 0 := by
  simp [singularCoeff, hq]

private lemma singularCoeff_gcd {n q : ℕ} (hq : Squarefree q) :
    let d := q.gcd n
    let r := q / d
    singularCoeff n q =
      (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) := by
  dsimp only
  have hq' : q.gcd n * (q / q.gcd n) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hg := ModelCount.term_mul (q.gcd n) (q / q.gcd n) n
    (by rwa [hq']) (by rw [hq'])
  rw [hq'] at hg
  unfold singularCoeff
  rw [GeneralTargets.ramanujanInt_cast_eq hq.ne_zero, ← hg, div_pow]
  ring

private def primeCoeff (n p : ℕ) : ℝ :=
  if p ∣ n then (p.totient : ℝ)⁻¹ else -((p.totient : ℝ)^2)⁻¹

private lemma totient_eq_prime_prod {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, (p.totient : ℝ) := by
  rw [← Nat.cast_prod]
  congr 1
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero), one_mul]
  exact prod_congr rfl fun p hp => (Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)).symm

private lemma singularCoeff_prime_prod {n q : ℕ} (hn : n ≠ 0) (hq : Squarefree q) :
    singularCoeff n q = ∏ p ∈ q.primeFactors, primeCoeff n p := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsq : Squarefree (d * r) := hq' ▸ hq
  obtain ⟨hcop, hdsq, hrsq⟩ := Nat.squarefree_mul_iff.mp hsq
  have hrd : Nat.Coprime r n := Nat.coprime_div_gcd_of_squarefree hq hn
  have hd (p : ℕ) (hp : p ∈ d.primeFactors) : p ∣ n :=
    (Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right q n)
  have hr (p : ℕ) (hp : p ∈ r.primeFactors) : ¬p ∣ n := by
    have hcop' := hrd.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp hcop'
  rw [singularCoeff_gcd hq]
  change (d.totient : ℝ)⁻¹ * (((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹) = _
  have hpf := hcop.primeFactors_mul
  rw [hq'] at hpf
  rw [hpf, prod_union hcop.disjoint_primeFactors]
  have hdprod : (∏ p ∈ d.primeFactors, primeCoeff n p) = (d.totient : ℝ)⁻¹ := by
    rw [totient_eq_prime_prod hdsq, ← prod_inv_distrib]
    exact prod_congr rfl fun p hp => if_pos (hd p hp)
  have hrprod : (∏ p ∈ r.primeFactors, primeCoeff n p) =
      ((μ r : ℤ) : ℝ) * ((r.totient : ℝ)^2)⁻¹ := by
    rw [← ArithmeticFunction.isMultiplicative_moebius.prod_primeFactors hrsq, Int.cast_prod,
      totient_eq_prime_prod hrsq, ← prod_pow, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [primeCoeff, if_neg (hr p hp),
      ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    simp
  rw [hdprod, hrprod]

private lemma singularCoeff_mul {n a b : ℕ} (hn : n ≠ 0) (h : a.Coprime b) :
    singularCoeff n (a * b) = singularCoeff n a * singularCoeff n b := by
  by_cases ha : Squarefree a
  · by_cases hb : Squarefree b
    · have hab := Nat.squarefree_mul_iff.mpr ⟨h, ha, hb⟩
      rw [singularCoeff_prime_prod hn hab, singularCoeff_prime_prod hn ha,
        singularCoeff_prime_prod hn hb, h.primeFactors_mul, prod_union h.disjoint_primeFactors]
    · have hab : ¬Squarefree (a * b) := fun hh => hb (Nat.squarefree_mul_iff.mp hh).2.2
      simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree hb]
  · have hab : ¬Squarefree (a * b) := fun hh => ha (Nat.squarefree_mul_iff.mp hh).2.1
    simp [singularCoeff_of_not_squarefree hab, singularCoeff_of_not_squarefree ha]

private lemma singularCoeff_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    singularCoeff n p = primeCoeff n p := by
  rw [singularCoeff_prime_prod hn hp.squarefree, hp.primeFactors, prod_singleton]

private lemma primePower_sum {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (∑' j : ℕ, singularCoeff n (p ^ j)) = 1 + primeCoeff n p := by
  calc
    _ = ∑ j ∈ ({0, 1} : Finset ℕ), singularCoeff n (p ^ j) := by
      apply tsum_eq_sum
      intro j hj
      have hj' : 1 < j := by simp at hj; omega
      apply singularCoeff_of_not_squarefree
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega : j ≠ 0)]
      omega
    _ = _ := by simp [singularCoeff_prime hn hp]

private def finiteCorrection (n p : ℕ) : ℝ :=
  if p ∈ n.primeFactors then
    if p = 2 then 2 else ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 1

private lemma prod_finiteCorrection {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∏ p ∈ n.primeFactors, finiteCorrection n p) = 2 * shiftFactor n := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hn⟩
  rw [← prod_erase_mul _ _ h2, mul_comm]
  have h2prod : finiteCorrection n 2 = 2 := by simp [finiteCorrection, h2]
  rw [h2prod, shiftFactor]
  congr 1
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (2 < ·) := by
    ext p
    simp only [mem_erase, mem_filter]
    constructor
    · rintro ⟨hp', hp⟩
      exact ⟨hp, lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le hp'.symm⟩
    · rintro ⟨hp, hp'⟩
      exact ⟨hp'.ne', hp⟩
  rw [heq]
  exact prod_congr rfl fun p hp => by
    obtain ⟨hmem, hp'⟩ := mem_filter.mp hp
    simp [finiteCorrection, hmem, hp'.ne']

private lemma local_euler_factor {n : ℕ} (hn : n ≠ 0) (he : Even n) (p : ℕ) :
    Set.mulIndicator {p | p.Prime} (fun p => ∑' j : ℕ, singularCoeff n (p ^ j)) p =
      twinFactor p * finiteCorrection n p := by
  by_cases hp : p.Prime
  · rw [Set.mulIndicator_of_mem (show p ∈ {p : ℕ | p.Prime} from hp), primePower_sum hn hp]
    by_cases h2 : p = 2
    · subst p
      have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, he.two_dvd, hn⟩
      norm_num [primeCoeff, twinFactor, finiteCorrection, he.two_dvd, hmem]
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (fun h => h2 h.symm)
      have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
      have hc : (p.totient : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [twinFactor, if_pos ⟨hp, hp2⟩, primeCoeff, hc]
      by_cases hd : p ∣ n
      · have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
        simp only [hd, if_true, finiteCorrection, hmem, if_false, h2]
        field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
        ring
      · have hmem : p ∉ n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
        simp [finiteCorrection, hd, hmem, one_div, sub_eq_add_neg]
  · have hmem : p ∉ n.primeFactors := fun h => hp (Nat.prime_of_mem_primeFactors h)
    rw [Set.mulIndicator_of_notMem (s := {p : ℕ | p.Prime}) hp]
    simp [twinFactor, finiteCorrection, hp, hmem]

theorem singularCoeff_tsum_eq_series (twin : lk_twin) {n : ℕ} (hn : 0 < n) (he : Even n)
    (hs : Summable (fun q => ‖singularCoeff n q‖)) :
    (∑' q : ℕ, singularCoeff n q) = series n := by
  have hEuler := EulerProduct.eulerProduct_hasProd_mulIndicator (singularCoeff_one n)
    (fun {_ _} h => singularCoeff_mul hn.ne' h) hs (singularCoeff_zero n)
  have hF : HasProd (finiteCorrection n) (∏ p ∈ n.primeFactors, finiteCorrection n p) :=
    hasProd_prod_of_ne_finset_one (s := n.primeFactors)
    (f := finiteCorrection n) (fun p hp => if_neg hp)
  have hprod : HasProd (fun p => twinFactor p * finiteCorrection n p)
      (C₂ * ∏ p ∈ n.primeFactors, finiteCorrection n p) := twin.1.hasProd.mul hF
  have htarget : C₂ * (∏ p ∈ n.primeFactors, finiteCorrection n p) = series n := by
    rw [prod_finiteCorrection hn.ne' he, series, if_pos ⟨hn, he⟩, localMass_eq_shiftFactor hn.ne']
    ring
  rw [htarget] at hprod
  exact HasProd.unique hEuler (hprod.congr_fun (local_euler_factor hn.ne' he))

private lemma totient_inv_le {q : ℕ} (hq : 0 < q) :
    (q.totient : ℝ)⁻¹ ≤ 2 * (q : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have h := totientLowerBound q hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hr : 0 < (q : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  rw [Real.rpow_neg (Nat.cast_nonneg q), ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ hφ hr).mpr
  linarith

private lemma weighted_norm_bound {n q : ℕ} (hq : Squarefree q) :
    ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) ≤
      8 * ((q / q.gcd n : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
  let d := q.gcd n
  let r := q / d
  have hq' : d * r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hq' ▸ hq.ne_zero))
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrR : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hμ : |((μ r : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
  have hrsq : |((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2 ≤
      (2 * (r : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (totient_inv_le hr) 2
  rw [singularCoeff_gcd hq, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (d.totient : ℝ)⁻¹),
    abs_of_nonneg (by positivity : 0 ≤ ((r.totient : ℝ)^2)⁻¹), ← inv_pow]
  change (d.totient : ℝ)⁻¹ * (|((μ r : ℤ) : ℝ)| * ((r.totient : ℝ)⁻¹)^2) *
      (q : ℝ) ^ (1 / 4 : ℝ) ≤ _
  calc
    _ ≤ (2 * (d : ℝ) ^ (-(3 / 4 : ℝ))) * (2 * (r : ℝ) ^ (-(3 / 4 : ℝ)))^2 *
        (q : ℝ) ^ (1 / 4 : ℝ) := by
      gcongr
      · exact totient_inv_le hd
    _ = 8 * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
      nth_rw 1 [← hq']
      have hrpow : ((r : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 : ℕ) = (r : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le]
        norm_num
      rw [Nat.cast_mul, Real.mul_rpow hdR.le hrR.le, mul_pow, hrpow]
      calc
        _ = 8 * ((d : ℝ) ^ (-(3 / 4 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)) *
            ((r : ℝ) ^ (-(3 / 2 : ℝ)) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hdR, ← Real.rpow_add hrR]
          norm_num
    _ ≤ _ := by
      have hle : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd) (by norm_num)
      calc
        _ ≤ 8 * 1 * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = _ := by simp [r, d]

private def seriesTailConstant : ℝ := 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ))

private lemma tailConstant_nonneg : 0 ≤ seriesTailConstant :=
  mul_nonneg (by norm_num) (tsum_nonneg fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _)

private lemma weighted_sums_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    (∑ q ∈ s, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ)) ≤
      seriesTailConstant * (n.divisors.card : ℝ) := by
  let D := s.filter Squarefree
  let R := D.sup id + 1
  let g : ℕ → ℕ × ℕ := fun q => (q.gcd n, q / q.gcd n)
  let f : ℕ → ℝ := fun r => 8 * (r : ℝ) ^ (-(5 / 4 : ℝ))
  have hg (q : ℕ) : (g q).1 * (g q).2 = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
  have hsub : D.image g ⊆ n.divisors ×ˢ range R := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q n, hn.ne'⟩,
      mem_range.mpr ((Nat.div_le_self _ _).trans_lt (Nat.lt_succ_of_le (le_sup (f := id) hq)))⟩
  have hf (r : ℕ) : 0 ≤ f r := mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hs : Summable f := (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 8
  calc
    _ = ∑ q ∈ D, ‖singularCoeff n q‖ * (q : ℝ) ^ (1 / 4 : ℝ) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro q hq hq'
      have hnq : ¬Squarefree q := fun h => hq' (mem_filter.mpr ⟨hq, h⟩)
      simp [singularCoeff_of_not_squarefree hnq]
    _ ≤ ∑ q ∈ D, f (g q).2 := sum_le_sum fun q hq => weighted_norm_bound (mem_filter.mp hq).2
    _ = ∑ x ∈ D.image g, f x.2 := by
      rw [sum_image]
      intro q _ q' _ h
      rw [← hg q, ← hg q', h]
    _ ≤ ∑ x ∈ n.divisors ×ˢ range R, f x.2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf p.2)
    _ = (n.divisors.card : ℝ) * (∑ r ∈ range R, f r) := by
      rw [sum_product]
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ (n.divisors.card : ℝ) * ∑' r, f r :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => hf j)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [seriesTailConstant, show (∑' r, f r) = 8 * ∑' j : ℕ, (j : ℝ) ^ (-(5 / 4 : ℝ)) from
        tsum_mul_left]
      ring

lemma singular_uniform_bound (twin : lk_twin) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n R : ℕ, 0 < n → Even n → 0 < R →
      |singularTrunc R n - series n| ≤ K * (n.divisors.card : ℝ) / (R : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨seriesTailConstant, tailConstant_nonneg, fun n R hn he hR => ?_⟩
  let f : ℕ → ℝ := singularCoeff n
  let g : ℕ → ℝ := fun q => ‖f q‖ * (q : ℝ) ^ (1 / 4 : ℝ)
  have hg (q : ℕ) : 0 ≤ g q := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hgs : Summable g := summable_of_sum_le hg (weighted_sums_le hn)
  have hgB : (∑' q, g q) ≤ seriesTailConstant * (n.divisors.card : ℝ) :=
    hgs.tsum_le_of_sum_le (weighted_sums_le hn)
  have hs : Summable (fun q => ‖f q‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hgs
    intro q
    rcases q.eq_zero_or_pos with rfl | hq
    · simp [f, g]
    · exact le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hq) (by norm_num))
  have hsum := singularCoeff_tsum_eq_series twin hn he hs
  have htrunc : (∑ q ∈ range (R + 1), f q) = singularTrunc R n := by
    have h := sum_range_add_sum_Ico f (show 1 ≤ R + 1 by omega)
    rw [sum_range_one, show f 0 = 0 from singularCoeff_zero _, zero_add,
      Ico_add_one_right_eq_Icc] at h
    exact h.symm
  have hInject : Function.Injective (fun j : ℕ => j + (R + 1)) :=
    fun _ _ h => Nat.add_right_cancel h
  have htail : Summable (fun j => ‖f (j + (R + 1))‖) :=
    hs.comp_injective hInject
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (R + 1)
  rw [htrunc, hsum] at hsplit
  have hRpow : 0 < (R : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR) _
  calc
    _ = ‖∑' j : ℕ, f (j + (R + 1))‖ := by
      rw [← hsplit, sub_add_cancel_left, abs_neg, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖f (j + (R + 1))‖ := norm_tsum_le_tsum_norm htail
    _ ≤ _ := by
      apply (le_div_iff₀ hRpow).mpr
      rw [← tsum_mul_right]
      have hshift : Summable (fun j : ℕ => g (j + (R + 1))) :=
        hgs.comp_injective hInject
      calc
        _ ≤ ∑' j : ℕ, g (j + (R + 1)) := by
          apply (htail.mul_right _).tsum_le_tsum _ hshift
          intro j
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show R ≤ j + (R + 1) by omega))
            (by norm_num)
        _ ≤ ∑' j : ℕ, g j := tsum_comp_le_tsum_of_inj hgs hg hInject
        _ ≤ _ := hgB

end
end Goldbach.Linnik
