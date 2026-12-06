import Goldbach.SieveRange2Defs
import Batteries.Tactic.OpenPrivate

/-! Distribution of the physical Buchstab minorant in residue classes up to the model cutoff. -/

namespace Goldbach

open Finset
open scoped Classical

noncomputable section

namespace SieveRange2GapShell

open SieveRangeGap (cutoff_cast_le log_X_le_L phi_eq_one)

open private phi_of_dvd phi_mul_prime largest le_largest largest_mem largest_mul_prime
  largest_lt_of_not_mem from Goldbach.SieveRangeGapAuxLargest

open private norm_prime_interval recip_sqrt_sum_le from Goldbach.SieveRangeGapAuxClasses

lemma one_sixth_lt {t : ℝ} (ht : sr2T₀ < t) : 1 / 6 < t :=
  lt_trans (by norm_num [sr2T₀]) ht

lemma param_range (p : SRParams2) : sr2Range p.t :=
  ⟨p.threshold_lt, p.t_lt_a.le.trans p.a_le_third⟩

lemma nu_eq (p : SRParams2) : srNu p.primeSide = 1 / 30 := by
  norm_num [srNu, SRParams2.primeSide]

lemma eps_le (p : SRParams2) : srEps p.primeSide ≤ 1 / 60000 := by
  change ((4 / 15 + min (p.a - p.t) (1 / 15) - 4 / 15) / 4 / 10 / 100 : ℝ) ≤ 1 / 60000
  linarith only [min_le_right (p.a - p.t) (1 / 15 : ℝ)]

lemma weight_const_le {t : ℝ} (ht : sr2T₀ < t) : 1 / t + 1 ≤ 7 := by
  have ht₀ : 0 < t := (by norm_num : (0 : ℝ) < 1 / 6).trans (one_sixth_lt ht)
  have hinv : 1 / t ≤ 6 := (div_le_iff₀ ht₀).mpr (by linarith only [one_sixth_lt ht])
  linarith only [hinv]

lemma buchstab_pos (hPositive : sr2_positive) (p : SRParams2) : 0 < sr2B p.t := by
  have hprod := hPositive p.t ⟨p.threshold_lt.le, (param_range p).2⟩
  exact pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1 / (10 : ℝ) ^ 16).trans_le hprod)
    ((by norm_num : (0 : ℝ) < 1 / 6).trans (one_sixth_lt p.threshold_lt)).le

private lemma cutoff_lt_z {X : ℕ} (hX : 1 < X) (p : SRParams2) :
    srR₀ X p.primeSide < sr2Z X p.t := by
  have hx : 1 < x X := Nat.one_lt_cast.mpr hX
  have hν : srNu p.primeSide < p.t := by
    rw [nu_eq]
    linarith only [one_sixth_lt p.threshold_lt]
  exact Nat.cast_lt.mp ((cutoff_cast_le X p.primeSide).trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hν).trans_le (Nat.le_ceil (x X ^ p.t))))

private lemma coprime_of_rough {X j d : ℕ} {t : ℝ} (hd : 0 < d)
    (hdz : d < sr2Z X t) (hrough : srPhi (sr2Z X t) j = 1) : j.Coprime d := by
  obtain ⟨hj, hrough⟩ := phi_eq_one.mp hrough
  apply (Nat.disjoint_primeFactors hj.ne' hd.ne').mp
  exact disjoint_left.mpr fun q hq hqd =>
    (not_le_of_gt (hdz.trans_le (hrough q hq))) (Nat.le_of_mem_primeFactors hqd)

/-- A rough integer has a contribution of one for each distinct marked prime. -/
private lemma rough_weight {X n : ℕ} {t : ℝ} (hn : n ∈ srI X)
    (hrough : srPhi (sr2Z X t) n = 1) :
    sr2W X t n = Real.log (x X) * (1 - (sr2Marks X t n).card) := by
  have hmark (q : ℕ) (hq : q ∈ sr2Marks X t n) : srPhi (sr2Z X t) (n / q) = 1 :=
    phi_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1)) hrough
  rw [sr2W, if_pos hn, hrough, sum_congr rfl hmark]
  simp

private def cofactorLimit (X : ℕ) (t : ℝ) : ℕ := X / 2 / sr2Z X t

private def cofactors (X : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc 1 (cofactorLimit X t)).filter fun u => srPhi (sr2Z X t) u = 1

private def primeFiberLo (X : ℕ) (t : ℝ) (u : ℕ) : ℕ :=
  max (X / 4 / u) (max (sr2Z X t - 1) (largest u - 1))

private def primeFiber (X : ℕ) (t : ℝ) (u : ℕ) : Finset ℕ :=
  (Ioc (primeFiberLo X t u) (X / 2 / u)).filter Nat.Prime

private def markCorrection (X : ℕ) (t : ℝ) (u : ℕ) : Finset ℕ :=
  (Ioc (max (primeFiberLo X t u) (largest u)) (min (X / 2 / u) (X / 2).sqrt)).filter Nat.Prime

private lemma mem_primeFiber {X u q : ℕ} {t : ℝ} (hu : 0 < u) :
    q ∈ primeFiber X t u ↔
      q.Prime ∧ u * q ∈ srI X ∧ sr2Z X t ≤ q ∧ largest u ≤ q := by
  simp only [primeFiber, primeFiberLo, mem_filter, mem_Ioc, srI, max_lt_iff,
    Nat.div_lt_iff_lt_mul hu, Nat.le_div_iff_mul_le hu, Nat.mul_comm q u]
  constructor
  · rintro ⟨⟨⟨hlo, hz, hl⟩, hhi⟩, hp⟩
    have hq := hp.pos
    exact ⟨hp, ⟨hlo, hhi⟩, by omega, by omega⟩
  · rintro ⟨hp, ⟨hlo, hhi⟩, hz, hl⟩
    have hq := hp.pos
    exact ⟨⟨⟨hlo, by omega, by omega⟩, hhi⟩, hp⟩

private lemma correction_filter (X : ℕ) (t : ℝ) (u : ℕ) :
    (primeFiber X t u).filter (fun q => q ≤ (X / 2).sqrt ∧ largest u < q) =
      markCorrection X t u := by
  ext q
  simp only [primeFiber, markCorrection, mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
  tauto

private lemma weight_in_fiber {X u q : ℕ} {t : ℝ} (hu : srPhi (sr2Z X t) u = 1)
    (hq : q ∈ primeFiber X t u) :
    sr2W X t (u * q) = Real.log (x X) *
      ((1 - (sr2Marks X t u).card) - if q ≤ (X / 2).sqrt ∧ largest u < q then 1 else 0) := by
  have hu₀ := (phi_eq_one.mp hu).1
  obtain ⟨hp, hi, hz, hlarge⟩ := (mem_primeFiber hu₀).mp hq
  rw [rough_weight hi (phi_mul_prime hu hp hz)]
  have hmarks : sr2Marks X t (u * q) =
      if q ≤ (X / 2).sqrt then insert q (sr2Marks X t u) else sr2Marks X t u := by
    unfold sr2Marks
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
    · have hmark : q ∈ sr2Marks X t u := mem_filter.mpr ⟨hqu, hz, hj⟩
      have hnot : ¬largest u < q := not_lt_of_ge (le_largest hqu)
      simp [hmark, hj, hnot]
    · have hmark : q ∉ sr2Marks X t u := fun h => hqu (mem_filter.mp h).1
      have hlt := (largest_lt_of_not_mem hp.pos hlarge).mp hqu
      rw [card_insert_of_notMem hmark, if_pos ⟨hj, hlt⟩, Nat.cast_add, Nat.cast_one]
      ring
  · simp [hj]

/-- Regroup the twisted weight by the cofactor after removing one largest prime. -/
private lemma twist_by_largest {X : ℕ} {t : ℝ} (hX : 4 ≤ X) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hsupport : ∀ j, sr2W X t j ≠ 0 → srPhi (sr2Z X t) j = 1) :
    (∑ j ∈ srI X, sr2WC X t j * χ (j : ZMod d)) =
      ∑ u ∈ cofactors X t, ∑ q ∈ primeFiber X t u, sr2WC X t (u * q) * χ (↑(u * q) : ZMod d) := by
  have hrestrict : (∑ j ∈ srI X, sr2WC X t j * χ (j : ZMod d)) =
      ∑ j ∈ (srI X).filter (fun j => srPhi (sr2Z X t) j = 1), sr2WC X t j * χ (j : ZMod d) := by
    refine (sum_subset (filter_subset _ _) (fun j hj hn => ?_)).symm
    have hz : sr2W X t j = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hj, hsupport j h⟩)
    simp [sr2WC, hz]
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
    have hsize : j / largest j ≤ cofactorLimit X t := by
      have hz₀ : 0 < sr2Z X t := by
        have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
        exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hx t)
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
private lemma twist_fiber {X u d : ℕ} {t : ℝ} (hu : u ∈ cofactors X t)
    (χ : DirichletCharacter ℂ d) :
    (∑ q ∈ primeFiber X t u, sr2WC X t (u * q) * χ (↑(u * q) : ZMod d)) =
      (Real.log (x X) : ℂ) * χ (u : ZMod d) *
        (((1 - (sr2Marks X t u).card : ℝ) : ℂ) *
          (∑ q ∈ primeFiber X t u, χ (q : ZMod d)) -
          ∑ q ∈ markCorrection X t u, χ (q : ZMod d)) := by
  rw [← correction_filter, sum_filter, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [sr2WC, weight_in_fiber (mem_filter.mp hu).2 hq, Nat.cast_mul, map_mul,
    Complex.ofReal_mul, Complex.ofReal_sub]
  by_cases h : q ≤ (X / 2).sqrt ∧ largest u < q <;> simp [h] <;> ring

/-- The base mark coefficient is bounded on every nonempty fiber. -/
private lemma mark_coefficient_le {X u : ℕ} {t : ℝ} (hX : 1 < X) (hu : u ∈ cofactors X t)
    (hne : (primeFiber X t u).Nonempty)
    (habs : ∀ j, |sr2W X t j| ≤ 7 * Real.log (x X)) :
    |1 - ((sr2Marks X t u).card : ℝ)| ≤ 8 := by
  obtain ⟨q, hq⟩ := hne
  let bit : ℝ := if q ≤ (X / 2).sqrt ∧ largest u < q then 1 else 0
  let coeff : ℝ := 1 - (sr2Marks X t u).card
  have hlog : 0 < Real.log (x X) := Real.log_pos (Nat.one_lt_cast.mpr hX)
  have hdiff : |coeff - bit| ≤ 7 := by
    have h := habs (u * q)
    rw [weight_in_fiber (mem_filter.mp hu).2 hq, abs_mul, abs_of_pos hlog] at h
    apply le_of_mul_le_mul_left _ hlog
    simpa only [coeff, bit, mul_comm (Real.log (x X)) 7] using h
  have hbit : |bit| ≤ 1 := by dsimp [bit]; split_ifs <;> norm_num
  calc
    |coeff| = |(coeff - bit) + bit| := by rw [sub_add_cancel]
    _ ≤ |coeff - bit| + |bit| := abs_add_le _ _
    _ ≤ 8 := by linarith only [hdiff, hbit]

private lemma sqrt_cofactor_limit_le {X : ℕ} (hX : 0 < X) (t : ℝ) :
    Real.sqrt (cofactorLimit X t : ℝ) ≤ x X ^ ((1 - t) / 2) := by
  have hx : 0 < x X := Nat.cast_pos.mpr hX
  have hz : 0 < x X ^ t := Real.rpow_pos_of_pos hx _
  have hceil : x X ^ t ≤ (sr2Z X t : ℝ) := Nat.le_ceil _
  have hmul : cofactorLimit X t * sr2Z X t ≤ X :=
    (Nat.div_mul_le_self (X / 2) (sr2Z X t)).trans (Nat.div_le_self X 2)
  have hV : (cofactorLimit X t : ℝ) ≤ x X ^ (1 - t) := calc
    _ ≤ x X / (sr2Z X t : ℝ) :=
      (le_div_iff₀ (hz.trans_le hceil)).mpr (by unfold x; exact_mod_cast hmul)
    _ ≤ x X / x X ^ t := div_le_div_of_nonneg_left hx.le hz hceil
    _ = x X ^ (1 : ℝ) / x X ^ t := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hx _ _).symm
  refine (Real.sqrt_le_sqrt hV).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
  congr 1
  ring

/-- Summing the endpoint-scale prime bounds over the cofactors saves (t/2). -/
private lemma norm_rough_twist {X d : ℕ} {t : ℝ} (hX : 4 ≤ X) {C : ℝ} (hC : 0 < C)
    (χ : DirichletCharacter ℂ d)
    (hprefix : ∀ y, 1 ≤ y → y ≤ Y X →
      ‖∑ q ∈ (Icc 1 y).filter Nat.Prime, χ (q : ZMod d)‖ ≤ C * Real.sqrt y * L X ^ 3)
    (habs : ∀ j, |sr2W X t j| ≤ 7 * Real.log (x X))
    (hsupport : ∀ j, sr2W X t j ≠ 0 → srPhi (sr2Z X t) j = 1) :
    ‖∑ j ∈ srI X, sr2WC X t j * χ (j : ZMod d)‖ ≤
      36 * C * L X ^ 4 * x X ^ (1 - t / 2) := by
  have hL : 0 ≤ L X := zero_le_one.trans (PowerSavingGap.one_le_L X)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (x X) := Real.log_natCast_nonneg X
  have hfiber (u : ℕ) (hu : u ∈ cofactors X t) :
      ‖∑ q ∈ primeFiber X t u, sr2WC X t (u * q) * χ (↑(u * q) : ZMod d)‖ ≤
        18 * C * L X ^ 4 * Real.sqrt (x X / u) := by
    by_cases hne : (primeFiber X t u).Nonempty
    · have hu₁ := (mem_Icc.mp (mem_filter.mp hu).1).1
      let B := 2 * C * Real.sqrt (x X / u) * L X ^ 3
      have hprime : ‖∑ q ∈ primeFiber X t u, χ (q : ZMod d)‖ ≤ B :=
        norm_prime_interval hC.le χ hprefix hu₁ le_rfl
      have hcorr : ‖∑ q ∈ markCorrection X t u, χ (q : ZMod d)‖ ≤ B :=
        norm_prime_interval hC.le χ hprefix hu₁ (min_le_left _ _)
      have hcoeff := mark_coefficient_le (by omega) hu hne habs
      have hlogL := log_X_le_L (X := X) (by omega)
      rw [twist_fiber hu χ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog]
      calc
        _ ≤ (Real.log (x X) * 1) * (8 * B + B) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (χ.norm_le_one _) hlog)
            ((norm_sub_le _ _).trans (add_le_add ?_ hcorr)) (norm_nonneg _) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul hcoeff hprime (norm_nonneg _) (by norm_num)
        _ = 18 * C * (Real.log (x X) * L X ^ 3) * Real.sqrt (x X / u) := by dsimp [B]; ring
        _ ≤ 18 * C * (L X * L X ^ 3) * Real.sqrt (x X / u) := by gcongr
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty, norm_zero]
      positivity
  rw [twist_by_largest hX χ hsupport]
  calc
    _ ≤ ∑ u ∈ cofactors X t, 18 * C * L X ^ 4 * Real.sqrt (x X / u) :=
      (norm_sum_le _ _).trans (sum_le_sum hfiber)
    _ ≤ ∑ u ∈ Icc 1 (cofactorLimit X t), 18 * C * L X ^ 4 * Real.sqrt (x X / u) := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (18 * C * L X ^ 4 * Real.sqrt (x X)) *
        ∑ u ∈ Icc 1 (cofactorLimit X t), (Real.sqrt (u : ℝ))⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by
        rw [Real.sqrt_div hx.le, div_eq_mul_inv]
        ring
    _ ≤ (18 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * Real.sqrt (cofactorLimit X t : ℝ)) :=
      mul_le_mul_of_nonneg_left (recip_sqrt_sum_le _) (by positivity)
    _ ≤ (18 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * x X ^ ((1 - t) / 2)) := by
      gcongr
      exact sqrt_cofactor_limit_le (by omega) t
    _ = _ := by
      rw [show (18 * C * L X ^ 4 * Real.sqrt (x X)) * (2 * x X ^ ((1 - t) / 2)) =
        36 * C * L X ^ 4 * (Real.sqrt (x X) * x X ^ ((1 - t) / 2)) by ring,
        Real.sqrt_eq_rpow, ← Real.rpow_add hx]
      congr 2
      ring

private lemma class_error_of_twists {X d b : ℕ} [NeZero d] {t : ℝ} {E : ℝ} (hE : 0 ≤ E)
    (hunit : ∀ j, sr2W X t j ≠ 0 → j.Coprime d)
    (htwist : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ j ∈ srI X, sr2WC X t j * χ (j : ZMod d)‖ ≤ E) :
    ‖classSum (sr2WC X t) (X / 4) (X / 2) d b - (sr2Mass X t : ℂ) * dens d b‖ ≤ E := by
  by_cases hb : b.Coprime d
  · have hbu := (ZMod.isUnit_iff_coprime b d).mpr hb
    have hφ : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
    let S (χ : DirichletCharacter ℂ d) := ∑ j ∈ srI X, sr2WC X t j * χ (j : ZMod d)
    let T (χ : DirichletCharacter ℂ d) := χ ((b : ZMod d)⁻¹) * S χ
    have hclass : (∑ χ, T χ) = (d.totient : ℂ) * classSum (sr2WC X t) (X / 4) (X / 2) d b := by
      simp only [T, S, mul_sum]
      rw [sum_comm]
      change _ = (d.totient : ℂ) * ∑ j ∈ (srI X).filter (fun j => j ≡ b [MOD d]), sr2WC X t j
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) *
            (sr2WC X t j * χ (j : ZMod d))) =
          (∑ χ : DirichletCharacter ℂ d, χ ((b : ZMod d)⁻¹) * χ (j : ZMod d)) * sr2WC X t j by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hbu]
      have hiff : (b : ZMod d) = (j : ZMod d) ↔ j ≡ b [MOD d] :=
        eq_comm.trans (ZMod.natCast_eq_natCast_iff j b d)
      by_cases hj : j ≡ b [MOD d] <;> simp [hj, hiff]
    have hSone : S 1 = (sr2Mass X t : ℂ) := by
      unfold S sr2Mass
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : sr2W X t j = 0
      · simp [sr2WC, hj]
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime j d).mpr (hunit j hj)), mul_one]
        rfl
    have hTone : T 1 = (d.totient : ℂ) * ((sr2Mass X t : ℂ) * dens d b) := by
      have hbi : IsUnit ((b : ZMod d)⁻¹) := by
        obtain ⟨u, hu⟩ := hbu
        rw [← hu, ZMod.inv_coe_unit]
        exact Units.isUnit _
      unfold T
      rw [hSone, MulChar.one_apply hbi, one_mul, dens, if_pos hb]
      have hφ' : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
      field_simp
    have herr : (d.totient : ℂ) * (classSum (sr2WC X t) (X / 4) (X / 2) d b -
        (sr2Mass X t : ℂ) * dens d b) =
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ := by
      rw [mul_sub, ← hclass, ← hTone, ← sum_erase_add univ T (mem_univ 1), add_sub_cancel_right]
    have hcard : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [card_univ, ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hnorm : ‖∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), T χ‖ ≤ (d.totient : ℝ) * E := by
      calc
        _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d), E := by
          apply (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
          change ‖χ ((b : ZMod d)⁻¹) * S χ‖ ≤ E
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
            (htwist χ (mem_erase.mp hχ).1)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          rw [← hcard]
          exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
    rw [← herr, norm_mul, Complex.norm_natCast] at hnorm
    exact le_of_mul_le_mul_left hnorm hφ
  · rw [dens, if_neg hb, mul_zero, sub_zero, classSum]
    have hz : (∑ j ∈ (Ioc (X / 4) (X / 2)).filter (fun j => j ≡ b [MOD d]),
        sr2WC X t j) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hjb := (mem_filter.mp hj).2
      have hj₀ : sr2W X t j = 0 := by
        by_contra hj₀
        have hu := (ZMod.isUnit_iff_coprime j d).mpr (hunit j hj₀)
        rw [(ZMod.natCast_eq_natCast_iff j b d).mpr hjb] at hu
        exact hb ((ZMod.isUnit_iff_coprime b d).mp hu)
      simp [sr2WC, hj₀]
    rwa [hz, norm_zero]

end SieveRange2GapShell

open SieveRangeGap (cutoff_le_X eps_pos)
open SieveRange2GapShell

/-- The signed Buchstab minorant is equidistributed in unit classes through the model cutoff. -/
theorem sr2_classes_of (hSigns : sr2_signs) : sr2_classes := by
  intro H p
  obtain ⟨C, hC, hprefix⟩ := sr_prime_character_of H
  obtain ⟨Xs, _, hsign⟩ := hSigns p.t (param_range p)
  obtain ⟨Xl, _, hlog⟩ := ps_log_budget_of (36 * C) (srEps p.primeSide) 4 (eps_pos p.primeSide)
  refine ⟨max 4 (max Xs Xl), by omega, ?_⟩
  intro X hX d b hd hdR
  have hX₄ : 4 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have : NeZero d := ⟨by omega⟩
  have hdX := hdR.trans (cutoff_le_X (by omega) p.primeSide)
  have hdZ := hdR.trans_lt (cutoff_lt_z (by omega) p)
  have hsup (j : ℕ) := (hsign X (by omega) j).2.2.2.1
  have habs (j : ℕ) : |sr2W X p.t j| ≤ 7 * Real.log (x X) :=
    (hsign X (by omega) j).1.trans
      (mul_le_mul_of_nonneg_right (weight_const_le p.threshold_lt) (Real.log_natCast_nonneg X))
  let E := 36 * C * L X ^ 4 * x X ^ (1 - p.t / 2)
  have hclass := class_error_of_twists (X := X) (b := b) (t := p.t) (E := E)
    (by dsimp [E]; positivity) (fun j hj => coprime_of_rough hd hdZ (hsup j hj))
    (fun χ hχ => norm_rough_twist hX₄ hC χ (hprefix X (by omega) d hdX χ hχ) habs hsup)
  have hbudget := hlog X (by omega)
  rw [abs_of_nonneg (by positivity : 0 ≤ 36 * C)] at hbudget
  calc
    _ ≤ E := hclass
    _ ≤ x X ^ srEps p.primeSide * x X ^ (1 - p.t / 2) :=
      mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add hx]

end
end Goldbach
