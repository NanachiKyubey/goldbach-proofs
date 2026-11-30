import Mathlib
import Conjectures.Goldbach.ReflectedMajorSharpFloor

/-! For each modulus, the mean absolute Ramanujan coefficient is bounded by a
summable function of the modulus. This controls the truncated major-arc model
in mean, and the Euler product identifies its limit. Bessel's inequality gives
the mean estimate on the complementary arcs. -/

open Finset Filter MeasureTheory
open scoped Topology

namespace OrdinaryGoldbachAsymptotic

open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc (coefficient coefficient_one coefficient_prime coefficient_im_zero
  coefficient_higher_power coefficient_mul localCoefficient)

noncomputable section

private theorem coefficient_zero (n : ℕ) : coefficient 0 n = 0 := by
  simp [coefficient]

private theorem weighted_coefficient (q n : ℕ) :
    ‖coefficient q n‖ * (q.totient : ℝ)^2 ≤ (q.gcd n : ℝ) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => simp [coefficient_zero]
  | one => simp [coefficient_one]
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one, coefficient_prime hp, Complex.norm_real, Real.norm_eq_abs,
          Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
        have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        by_cases h : p ∣ n
        · rw [localCoefficient, ite_eq_left h, abs_of_nonneg (by positivity), Nat.gcd_eq_left h]
          field_simp
          linarith
        · rw [localCoefficient, ite_eq_right h, abs_neg, abs_of_nonneg (by positivity),
            (hp.coprime_iff_not_dvd.mpr h).gcd_eq_one, Nat.cast_one]
          field_simp
          rfl
      | succ k => simp [coefficient_higher_power hp]
  | coprime a b ha hb hab hA hB =>
    rw [coefficient_mul (by omega : 0 < a) (by omega : 0 < b) hab, norm_mul,
      Nat.totient_mul hab, Nat.cast_mul, mul_pow]
    have hAB : (a.gcd n).Coprime (b.gcd n) :=
      (hab.coprime_dvd_left (Nat.gcd_dvd_left a n)).coprime_dvd_right (Nat.gcd_dvd_left b n)
    have hd : a.gcd n * b.gcd n ∣ (a * b).gcd n :=
      Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left a n) (Nat.gcd_dvd_left b n))
        (hAB.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a n) (Nat.gcd_dvd_right b n))
    have hg : a.gcd n * b.gcd n ≤ (a*b).gcd n :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by positivity)) hd
    calc
      _ = (‖coefficient a n‖ * (a.totient : ℝ)^2) *
          (‖coefficient b n‖ * (b.totient : ℝ)^2) := by ring
      _ ≤ (a.gcd n : ℝ) * (b.gcd n : ℝ) := mul_le_mul hA hB (by positivity) (by positivity)
      _ ≤ _ := by exact_mod_cast hg

private theorem div_totient_sq {q : ℕ} (hq : 0 < q) :
    1 / (q.totient : ℝ)^2 ≤ 1600 * (q : ℝ)^(-(7/4 : ℝ)) := by
  have h := SharpBaseLimit.totient_ratio_le_rpow (show (0 : ℝ) < 1/8 by norm_num) q hq
  norm_num at h
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hinv : 1 / (q.totient : ℝ) ≤ 40 * (q : ℝ)^(-(7/8 : ℝ)) := calc
    _ = ((q : ℝ) / q.totient) / q := by field_simp
    _ ≤ (40 * (q : ℝ)^(1/8 : ℝ)) / q := div_le_div_of_nonneg_right h hqR.le
    _ = _ := by rw [show (-(7/8 : ℝ)) = 1/8 - 1 by norm_num,
      Real.rpow_sub hqR, Real.rpow_one]; ring
  have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / q.totient) hinv 2
  rw [div_pow, one_pow, mul_pow, ← Real.rpow_mul_natCast hqR.le] at hs
  norm_num at hs ⊢
  exact hs

private theorem coefficient_bound (q n : ℕ) :
    ‖coefficient q n‖ ≤ 1600 * (q : ℝ)^(-(7/4 : ℝ)) * (q.gcd n : ℝ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [coefficient_zero, Real.zero_rpow (by norm_num : (-(7/4 : ℝ)) ≠ 0)]
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  calc
    _ ≤ (q.gcd n : ℝ) / (q.totient : ℝ)^2 :=
      (le_div_iff₀ (sq_pos_of_pos hφ)).mpr (weighted_coefficient q n)
    _ = (1 / (q.totient : ℝ)^2) * (q.gcd n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_totient_sq hq) (Nat.cast_nonneg _)

private theorem coefficient_summable {n : ℕ} (hn : 0 < n) :
    Summable (fun q => ‖coefficient q n‖) := by
  have hs := (Real.summable_nat_rpow.mpr (show (-(7/4 : ℝ)) < -1 by norm_num)).mul_left
    (1600 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.mul_right (n : ℝ))
  intro q
  exact (coefficient_bound q n).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.gcd_le_right q hn) (by positivity))

private theorem divisor_card (q : ℕ) :
    q.divisors.card ≤ 2 * q.sqrt := by
  let s := Icc 1 q.sqrt
  have hsub : q.divisors ⊆ s ∪ s.image (fun d => q / d) := by
    intro d hd
    obtain ⟨hdiv, hq⟩ := Nat.mem_divisors.mp hd
    obtain ⟨e, he⟩ := hdiv
    have hdp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      exact hq (by simpa [hz] using he)
    have hep : 0 < e := by
      by_contra! h
      have hz : e = 0 := by omega
      exact hq (by simpa [hz] using he)
    rcases Nat.le_sqrt_of_eq_mul he with hl | hr
    · exact mem_union_left _ (mem_Icc.mpr ⟨hdp, hl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, mem_Icc.mpr ⟨hep, hr⟩,
        by rw [he, Nat.mul_div_cancel _ hep]⟩)
  have hcard : s.card = q.sqrt := by simp [s, Nat.card_Icc]
  calc
    _ ≤ (s ∪ s.image (fun d => q / d)).card := card_le_card hsub
    _ ≤ s.card + (s.image (fun d => q / d)).card := card_union_le _ _
    _ ≤ 2 * q.sqrt := by have h := card_image_le (s := s) (f := fun d => q / d); omega

private theorem multiples_sum (X d : ℕ) (_hd : 0 < d) :
    (∑ n ∈ Icc 1 X, if d ∣ n then d else 0) ≤ X := by
  classical
  rw [← sum_filter]
  have hcard : ((Icc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
    let U := (Icc 1 X).filter (fun n => d ∣ n)
    have hinj : Set.InjOn (fun n : ℕ => n / d) (↑U : Set ℕ) := by
      intro a ha b hb hab
      have ha' := Nat.div_mul_cancel (mem_filter.mp (show a ∈ U from ha)).2
      have hb' := Nat.div_mul_cancel (mem_filter.mp (show b ∈ U from hb)).2
      dsimp at hab
      rw [hab, hb'] at ha'
      exact ha'.symm
    rw [← card_image_of_injOn hinj,
      ← show (Icc 1 (X/d)).card = X/d by simp [Nat.card_Icc]]
    apply card_le_card
    intro r hr
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hr
    obtain ⟨hN, hdN⟩ := mem_filter.mp hn
    obtain ⟨hn, hnX⟩ := mem_Icc.mp hN
    have hh := Nat.div_mul_cancel hdN
    have hn' : 1 ≤ n / d := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      exact (Nat.ne_of_gt hn) (by simpa [hz] using hh.symm)
    exact mem_Icc.mpr ⟨hn', Nat.div_le_div_right hnX⟩
  simp only [sum_const, smul_eq_mul]
  exact (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self X d)

private theorem gcd_sum (X q : ℕ) (hq : 0 < q) :
    ∑ n ∈ Icc 1 X, q.gcd n ≤ X * q.divisors.card := by
  classical
  calc
    _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ q.divisors, if d ∣ n then d else 0 := by
      apply sum_le_sum
      intro n _
      have hd : q.gcd n ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hq.ne'⟩
      simpa only [ite_eq_left (Nat.gcd_dvd_right q n)] using
        (single_le_sum (fun d (_ : d ∈ q.divisors) => Nat.zero_le (if d ∣ n then d else 0)) hd)
    _ = ∑ d ∈ q.divisors, ∑ n ∈ Icc 1 X, if d ∣ n then d else 0 := sum_comm
    _ ≤ ∑ _d ∈ q.divisors, X :=
      sum_le_sum (fun d hd => multiples_sum X d (Nat.pos_of_mem_divisors hd))
    _ = _ := by simp [Nat.mul_comm]

private def envelope (q : ℕ) : ℝ := 3200 * (q : ℝ)^(-(5/4 : ℝ))

private theorem envelope_nonneg (q : ℕ) : 0 ≤ envelope q := by
  unfold envelope
  positivity

private theorem envelope_summable : Summable envelope :=
  (Real.summable_nat_rpow.mpr (show (-(5/4 : ℝ)) < -1 by norm_num)).mul_left _

private theorem coefficient_mean (X q : ℕ) :
    ∑ n ∈ Icc 1 X, ‖coefficient q n‖ ≤ X * envelope q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [coefficient_zero, envelope, Real.zero_rpow (by norm_num : (-(5/4 : ℝ)) ≠ 0)]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (q.sqrt : ℝ) ≤ (q : ℝ)^(1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' q
  have hg : (∑ n ∈ Icc 1 X, (q.gcd n : ℝ)) ≤ X * (2 * (q : ℝ)^(1/2 : ℝ)) := calc
    _ ≤ (X : ℝ) * (q.divisors.card : ℝ) := by exact_mod_cast gcd_sum X q hq
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact (show (q.divisors.card : ℝ) ≤ 2 * (q.sqrt : ℝ) by exact_mod_cast divisor_card q).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))
  calc
    _ ≤ ∑ n ∈ Icc 1 X, 1600 * (q : ℝ)^(-(7/4 : ℝ)) * (q.gcd n : ℝ) :=
      sum_le_sum (fun n _ => coefficient_bound q n)
    _ ≤ 1600 * (q : ℝ)^(-(7/4 : ℝ)) * ((X : ℝ) * (2 * (q : ℝ)^(1/2 : ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by
      unfold envelope
      rw [show (-(5/4 : ℝ)) = -(7/4) + 1/2 by norm_num, Real.rpow_add hqR]
      ring

private def realCoefficient (n q : ℕ) : ℝ := (coefficient q n).re

private def localFactor (n p : ℕ) : ℝ :=
  if p.Prime then 1 + realCoefficient n p else 1

private theorem realCoefficient_mul (n : ℕ) {a b : ℕ} (h : a.Coprime b) :
    realCoefficient n (a*b) = realCoefficient n a * realCoefficient n b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [realCoefficient, coefficient_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [realCoefficient, coefficient_zero]
  simp [realCoefficient, coefficient_mul ha hb h, Complex.mul_re, coefficient_im_zero n ha]

private theorem local_series (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, realCoefficient n (p^j)) = 1 + realCoefficient n p := by
  rw [tsum_eq_sum (s := {0,1})]
  · simp [realCoefficient, coefficient_one]
  · intro j hj
    have h : 2 ≤ j := by
      by_contra! h
      interval_cases j <;> simp_all
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm]
    simp [realCoefficient, coefficient_higher_power hp]

private theorem euler_product {n : ℕ} (hn : 0 < n) :
    HasProd (localFactor n) (∑' q, realCoefficient n q) := by
  have hs : Summable (fun q => ‖realCoefficient n q‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _) (coefficient_summable hn)
  have h := EulerProduct.eulerProduct_hasProd_mulIndicator
    (show realCoefficient n 1 = 1 by simp [realCoefficient, coefficient_one])
    (fun {_ _} h => realCoefficient_mul n h) hs
    (show realCoefficient n 0 = 0 by simp [realCoefficient, coefficient_zero])
  convert h using 1
  ext p
  by_cases hp : p.Prime
  · rw [localFactor, ite_eq_left hp, Set.mulIndicator_of_mem hp, local_series n hp]
  · rw [localFactor, ite_eq_right hp, Set.mulIndicator_of_notMem hp]

private def corrections (n : ℕ) : Finset ℕ := n.primeFactors.filter (2 < ·)
private def correctionFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

private def singularSeries (n : ℕ) : ℝ :=
  (2 * ∏' p : ℕ, SharpBaseLimit.factor p) * ∏ p ∈ corrections n, correctionFactor p

private theorem localFactor_formula {n : ℕ} (hn : 0 < n) (he : Even n) (p : ℕ) :
    localFactor n p =
      (if p = 2 then 2 else 1) * SharpBaseLimit.factor p *
        (if p ∈ corrections n then correctionFactor p else 1) := by
  by_cases hp : p.Prime
  · rw [localFactor, ite_eq_left hp, realCoefficient, coefficient_prime hp, Complex.ofReal_re]
    by_cases hp2 : p = 2
    · subst p
      have hd := even_iff_two_dvd.mp he
      norm_num [localCoefficient, SharpBaseLimit.factor, corrections, hd]
    have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    have hpR : (2 : ℝ) < p := by exact_mod_cast hpgt
    have hs : p ∈ corrections n ↔ p ∣ n := by
      simp [corrections, hpgt, Nat.mem_primeFactors, hp, hn.ne']
    rw [ite_eq_right hp2, one_mul, SharpBaseLimit.factor, ite_eq_left ⟨hp, hpgt⟩, localCoefficient]
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd, ite_eq_left (hs.mpr hd), correctionFactor]
      have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h₁, h₂]
      ring
    · rw [ite_eq_right hd, ite_eq_right (fun hx => hd (hs.mp hx)), mul_one]
      ring
  · have hp2 : p ≠ 2 := fun h => hp (h ▸ Nat.prime_two)
    have hs : p ∉ corrections n := fun h => hp (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1)
    simp [localFactor, hp, hp2, SharpBaseLimit.factor, hs]

private theorem factor_product : Multipliable SharpBaseLimit.factor := by
  have hn : (0 : ℕ) < 2 := by decide
  have he : Even (2 : ℕ) := by decide
  have heul := euler_product hn
  have half : HasProd (fun p : ℕ => if p = 2 then (1/2 : ℝ) else 1) (1/2) := by
    simpa only [eq_comm] using (hasProd_ite_eq (2 : ℕ) (1/2 : ℝ))
  have h := half.mul heul
  have hf : (fun p : ℕ => (if p = 2 then (1/2 : ℝ) else 1) * localFactor 2 p) =
      SharpBaseLimit.factor := by
    funext p
    rw [localFactor_formula hn he p]
    have hnone : p ∉ corrections 2 := by
      intro hp
      obtain ⟨hm, hlt⟩ := mem_filter.mp hp
      have hd := Nat.dvd_of_mem_primeFactors hm
      have hp' := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    rw [ite_eq_right hnone, mul_one]
    by_cases hp : p = 2 <;> simp [hp]
  rw [hf] at h
  exact h.multipliable

private theorem realSeries_eq {n : ℕ} (hn : 0 < n) (he : Even n) :
    (∑' q, realCoefficient n q) = singularSeries n := by
  have two : HasProd (fun p : ℕ => if p = 2 then (2 : ℝ) else 1) 2 := by
    simpa only [eq_comm] using (hasProd_ite_eq (2 : ℕ) (2 : ℝ))
  have correction : HasProd (fun p => if p ∈ corrections n then correctionFactor p else 1)
      (∏ p ∈ corrections n, correctionFactor p) := by
    have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ)
      (s := corrections n) (f := fun p : ℕ => if p ∈ corrections n then correctionFactor p else 1)
      (fun p hp => ite_eq_right hp)
    simpa using h
  have prod := (two.mul factor_product.hasProd).mul correction
  change HasProd (fun p : ℕ => (if p = 2 then 2 else 1) * SharpBaseLimit.factor p *
    (if p ∈ corrections n then correctionFactor p else 1)) (singularSeries n) at prod
  simp_rw [← localFactor_formula hn he] at prod
  exact (euler_product hn).unique prod

private theorem partial_series {n : ℕ} (hn : 0 < n) :
    Tendsto (fun M : ℕ => ∑ q ∈ Icc 1 M, coefficient q n) atTop
      (𝓝 (∑' q, coefficient q n)) := by
  have h := ((coefficient_summable hn).of_norm.hasSum.tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)
  apply h.congr'
  filter_upwards with M
  change (∑ q ∈ range (M+1), coefficient q n) = _
  rw [show range (M+1) = insert 0 (Icc 1 M) by ext q; simp; omega,
    sum_insert (by simp), coefficient_zero, zero_add]

private theorem singularSeries_complex {n : ℕ} (hn : 0 < n) (he : Even n) :
    (∑' q, coefficient q n) = (singularSeries n : ℂ) := by
  have hR := (Complex.reCLM.map_tsum (coefficient_summable hn).of_norm)
  have hI := (Complex.imCLM.map_tsum (coefficient_summable hn).of_norm)
  apply Complex.ext
  · change Complex.reCLM (∑' q, coefficient q n) = singularSeries n
    rw [hR]
    exact realSeries_eq hn he
  · change Complex.imCLM (∑' q, coefficient q n) = 0
    rw [hI]
    have hzero (q : ℕ) : Complex.imCLM (coefficient q n) = 0 := by
      change (coefficient q n).im = 0
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [coefficient_zero, Complex.zero_im]
      · exact coefficient_im_zero n hq
    simp only [hzero, tsum_zero]

private theorem singularSeries_lower {n : ℕ} (hn : 0 < n) (he : Even n) :
    (1/3 : ℝ) ≤ singularSeries n := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (partial_series hn)
  rw [singularSeries_complex hn he] at h
  change Tendsto (fun M => (∑ q ∈ Icc 1 M, coefficient q n).re) atTop
    (𝓝 (singularSeries n)) at h
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  let W (q : ℕ) : ℝ := if q ≤ M then 1 else 0
  have hnon (q : ℕ) : 0 ≤ W q := by dsimp [W]; split <;> norm_num
  have hmono (a b : ℕ) (_ : 0 < a) (hab : a ≤ b) : W b ≤ W a := by
    by_cases hb : b ≤ M
    · simp [W, hb, hab.trans hb]
    · simpa [W, hb] using hnon a
  have hfloor := GoldbachMajorArc.arithmetic_floor (Q := M) he W hnon hmono
    (fun q hq => by simp [W, not_le.mpr hq])
  rw [Complex.re_sum]
  calc
    _ = W 1 / 3 := by simp [W, hM]
    _ ≤ ∑ q ∈ Icc 1 M, (coefficient q n).re * W q := hfloor
    _ = _ := sum_congr rfl (fun q hq => by simp [W, (mem_Icc.mp hq).2])

private def scale (Q q : ℕ) : ℝ := if q ≤ Q then 2 * (q : ℝ) / Q else 2

private theorem scale_nonneg (Q q : ℕ) : 0 ≤ scale Q q := by
  unfold scale
  split <;> positivity

private theorem scale_le_two {Q : ℕ} (hQ : 0 < Q) (q : ℕ) : scale Q q ≤ 2 := by
  unfold scale
  split_ifs with h
  · have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    exact (div_le_iff₀ hQr).mpr (by gcongr)
  · rfl

private theorem small_weighted_envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ Q ≥ K, ∀ M : ℕ,
      (∑ q ∈ Icc 1 M, scale Q q * envelope q) ≤ ε := by
  let C := ∑' q, envelope q
  have hC : 0 ≤ C := tsum_nonneg envelope_nonneg
  have hlim := envelope_summable.hasSum.tendsto_sum_nat
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 hlim).1 (C - ε/4) (by linarith))
  let R := max 1 R₀
  have hR : C - ε/4 < ∑ q ∈ range (R+1), envelope q := hR₀ _ (by dsimp [R]; omega)
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (4 * (R : ℝ) * C / ε)
  refine ⟨max R K₀, by dsimp [R]; omega, ?_⟩
  intro Q hQ M
  have hRQ : R ≤ Q := (le_max_left ..).trans hQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by dsimp [R] at hRQ; omega)
  have hKQ : 4 * (R : ℝ) * C / ε ≤ Q := hK₀.trans
    (Nat.cast_le.mpr ((le_max_right ..).trans hQ))
  let U := (Icc 1 M).filter (fun q => q ≤ R)
  let V := (Icc 1 M).filter (fun q => ¬q ≤ R)
  have hU : ∑ q ∈ U, envelope q ≤ C :=
    envelope_summable.sum_le_tsum U (fun q _ => envelope_nonneg q)
  have hV : ∑ q ∈ V, envelope q ≤ ε/4 := by
    have hd : Disjoint (range (R+1)) V := by
      apply disjoint_left.mpr
      intro q hq hq'
      have := mem_range.mp hq
      have := (mem_filter.mp hq').2
      omega
    have hv := envelope_summable.sum_le_tsum (range (R+1) ∪ V)
      (fun q _ => envelope_nonneg q)
    rw [sum_union hd] at hv
    linarith
  have hU' : ∑ q ∈ U, scale Q q * envelope q ≤ ε/2 := calc
    _ ≤ ∑ q ∈ U, (2 * (R : ℝ)/Q) * envelope q := by
      apply sum_le_sum
      intro q hq
      have hqR := (mem_filter.mp hq).2
      apply mul_le_mul_of_nonneg_right _ (envelope_nonneg q)
      rw [scale, ite_eq_left (hqR.trans hRQ)]
      gcongr
    _ = (2 * (R : ℝ)/Q) * (∑ q ∈ U, envelope q) := (mul_sum ..).symm
    _ ≤ (2 * (R : ℝ)/Q) * C := mul_le_mul_of_nonneg_left hU (by positivity)
    _ ≤ ε/2 := by
      have hh := (div_le_iff₀ hε).mp hKQ
      rw [div_mul_eq_mul_div, div_le_iff₀ hQr]
      nlinarith only [hh]
  have hV' : ∑ q ∈ V, scale Q q * envelope q ≤ ε/2 := calc
    _ ≤ ∑ q ∈ V, 2 * envelope q := sum_le_sum fun q _ =>
      mul_le_mul_of_nonneg_right (scale_le_two (by exact_mod_cast hQr) q) (envelope_nonneg q)
    _ = 2 * (∑ q ∈ V, envelope q) := (mul_sum ..).symm
    _ ≤ _ := by linarith
  have hsplit := sum_filter_add_sum_filter_not (s := Icc 1 M)
    (p := fun q : ℕ => q ≤ R) (f := fun q => scale Q q * envelope q)
  change (∑ q ∈ U, scale Q q * envelope q) + (∑ q ∈ V, scale Q q * envelope q) = _ at hsplit
  linarith

open GoldbachEstermannKernel (twisted)
open GoldbachBlockGeometry (width)
open GoldbachMajorArc (primeSum primeWeight phase)

private def kernelPiece (X Q n q : ℕ) : ℂ :=
  ∫ t in -(width Q X q)..width Q X q, twisted X n t

/-- The geometric-kernel estimate follows the accepted proof in Goldbach PR 4109
    as specialized to the common kernel in the proof of the BA-08 premise. -/
private theorem kernel_reciprocal (N : ℕ) {t : ℝ} (ht : 0 < |t|) (hh : |t| ≤ 1/2) :
    ‖GoldbachEstermannKernel.kernel N t‖ ≤ 1 / |t| := by
  have hsin := OAI.Problem337.sin_pi_mul_lower_on_middle (δ := |t|) (x := |t|) ht le_rfl (by linarith)
  have hpos : 0 < Real.sin (Real.pi * |t|) := by linarith
  have habs : |Real.sin (Real.pi*t)| = |Real.sin (Real.pi * |t|)| := by
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg, Real.sin_neg, abs_neg]
  have ha : |Real.sin (Real.pi*t)| = Real.sin (Real.pi * |t|) := by
    rw [habs, abs_of_pos hpos]
  have hs : 0 < |Real.sin (Real.pi*t)| := by rw [ha]; exact hpos
  have h := OAI.Problem337.norm_geometric_phase_sum_le (abs_pos.mp hs) (N+1)
  calc
    _ = ‖∑ k ∈ range (N+1), Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))^k‖ := by
      congr 1
      apply sum_congr rfl
      intro k _
      rw [← Complex.exp_nat_mul]
      unfold GoldbachEstermannKernel.phase
      push_cast
      congr 1
      ring
    _ ≤ 1 / |Real.sin (Real.pi*t)| := h
    _ ≤ _ := one_div_le_one_div_of_le ht (by rw [ha]; linarith)

private theorem kernelPiece_error {X Q n q : ℕ} (hX : 0 < X) (hQ : 0 < Q)
    (hgeom : 2*Q^2 < X) (hn : n ≤ X) (hq : 0 < q) (hqQ : q ≤ Q) :
    ‖kernelPiece X Q n q - ((n : ℂ)+1)‖ ≤ (X : ℝ) * scale Q q := by
  let b := width Q X q
  have hb : 0 < b := by
    unfold b width
    positivity
  have hh : b ≤ 1/2 := by
    unfold b width
    apply (div_le_iff₀ (by positivity)).mpr
    have hQ' : Q ≤ Q^2 := Nat.le_self_pow (by decide) Q
    have hX' : 2*Q ≤ X := by omega
    have hr : (2 : ℝ)*Q ≤ X := by exact_mod_cast hX'
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith only [hr, mul_le_mul_of_nonneg_right hqR (Nat.cast_nonneg (α := ℝ) X)]
  have H := GoldbachBa08Kernel.centered_truncation (twisted X n)
    (by unfold twisted GoldbachEstermannKernel.kernel GoldbachEstermannKernel.phase; fun_prop)
    hb hh (by
      intro t hlow hupp
      rw [twisted, norm_mul, norm_pow,
        show ‖GoldbachEstermannKernel.phase (-(n:ℝ)*t)‖ = 1 from
          Complex.norm_exp_ofReal_mul_I _, mul_one]
      exact (pow_le_pow_left₀ (norm_nonneg _) (kernel_reciprocal X (hb.trans_le hlow) hupp) 2).trans_eq
        (by rw [div_pow, one_pow]))
  rw [GoldbachEstermannKernel.full_coefficient X n hn] at H
  unfold scale
  rw [ite_eq_left hqQ]
  calc
    _ ≤ 2 / b := H
    _ = _ := by dsimp [b, width]; field_simp

private def largeEven (X : ℕ) : Finset ℕ := (Icc 1 X).filter Even

private theorem finite_model_error {X Q M : ℕ} (hX : 0 < X) (hQ : 0 < Q)
    (hgeom : 2*Q^2 < X) (hQM : Q ≤ M) (n : ℕ) (hn : n ≤ X) :
    ‖GoldbachBa08Approx.scaledModel X n Q Q -
        ((n : ℂ)+1) * ∑ q ∈ Icc 1 M, coefficient q n‖ ≤
      (X : ℝ) * ∑ q ∈ Icc 1 M, scale Q q * ‖coefficient q n‖ := by
  let F (q : ℕ) := if q ≤ Q then kernelPiece X Q n q else 0
  have hmodel : GoldbachBa08Approx.scaledModel X n Q Q =
      ∑ q ∈ Icc 1 M, coefficient q n * F q := by
    have hset : (Icc 1 M).filter (fun q => q ≤ Q) = Icc 1 Q := by
      ext q
      simp only [mem_filter, mem_Icc]
      omega
    unfold GoldbachBa08Approx.scaledModel
    simp only [F, mul_ite, mul_zero, ← sum_filter, hset, kernelPiece]
  rw [hmodel, mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
  rw [mul_comm ((n : ℂ)+1), ← mul_sub, norm_mul]
  have hq' := (mem_Icc.mp hq).1
  have hb : ‖F q - ((n : ℂ)+1)‖ ≤ (X : ℝ) * scale Q q := by
    unfold F scale
    split_ifs with h
    · simpa [scale, h] using kernelPiece_error hX hQ hgeom hn hq' h
    · rw [zero_sub, norm_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
        ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
      have hn' : (n : ℝ) ≤ X := by exact_mod_cast hn
      linarith
  calc
    _ ≤ ‖coefficient q n‖ * ((X : ℝ) * scale Q q) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

private theorem model_error_sum {X Q : ℕ} (hX : 0 < X) (hQ : 0 < Q) (hgeom : 2*Q^2 < X)
    {ε : ℝ} (hε : ∀ M : ℕ, (∑ q ∈ Icc 1 M, scale Q q * envelope q) ≤ ε) :
    ∑ n ∈ largeEven X, ‖GoldbachBa08Approx.scaledModel X n Q Q -
      ((n : ℂ)+1) * (singularSeries n : ℂ)‖ ≤ ε * (X : ℝ)^2 := by
  have hs (n : ℕ) (hn : n ∈ largeEven X) :
      Tendsto (fun M : ℕ => ∑ q ∈ Icc 1 M, coefficient q n) atTop
        (𝓝 (singularSeries n : ℂ)) := by
    have hn' := mem_filter.mp hn
    rw [← singularSeries_complex (mem_Icc.mp hn'.1).1 hn'.2]
    exact partial_series (mem_Icc.mp hn'.1).1
  have hlim : Tendsto (fun M : ℕ => ∑ n ∈ largeEven X,
        ‖GoldbachBa08Approx.scaledModel X n Q Q -
          ((n : ℂ)+1) * ∑ q ∈ Icc 1 M, coefficient q n‖) atTop
      (𝓝 (∑ n ∈ largeEven X, ‖GoldbachBa08Approx.scaledModel X n Q Q -
        ((n : ℂ)+1) * (singularSeries n : ℂ)‖)) :=
    tendsto_finsetSum _ fun n hn =>
      (tendsto_const_nhds.sub ((hs n hn).const_mul _)).norm
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop Q] with M hM
  calc
    _ ≤ ∑ n ∈ largeEven X, (X : ℝ) * ∑ q ∈ Icc 1 M, scale Q q * ‖coefficient q n‖ :=
      sum_le_sum fun n hn => finite_model_error hX hQ hgeom hM n
        (mem_Icc.mp (mem_filter.mp hn).1).2
    _ = (X : ℝ) * ∑ q ∈ Icc 1 M, scale Q q * ∑ n ∈ largeEven X, ‖coefficient q n‖ := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ (X : ℝ) * ∑ q ∈ Icc 1 M, scale Q q * ((X : ℝ) * envelope q) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (scale_nonneg Q q)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => norm_nonneg _)).trans
        (coefficient_mean X q)
    _ = (X : ℝ)^2 * ∑ q ∈ Icc 1 M, scale Q q * envelope q := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro q _; ring
    _ ≤ _ := by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left (hε M) (sq_nonneg _)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem mode_integral (m : ℤ) :
    (∫ t in (0:ℝ)..1, phase ((m:ℝ)*t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [phase]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold phase c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]

private def reps (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), primeWeight k * primeWeight (n-k)

private def integrand (X n : ℕ) (t : ℝ) : ℂ := (primeSum X t)^2 * phase (-(n : ℝ)*t)

private theorem integrand_continuous (X n : ℕ) : Continuous (integrand X n) := by
  unfold integrand primeSum phase
  fun_prop

/-- Fourier orthogonality, uniformly for all target frequencies up to the scale. -/
private theorem full_integral {X n : ℕ} (hn : n ≤ X) :
    (∫ t in (0:ℝ)..1, integrand X n t) = (reps n : ℂ) := by
  let I := range (X+1)
  let F (k j : ℕ) (t : ℝ) :=
    ((primeWeight k * primeWeight j : ℝ) : ℂ) * phase (((k : ℤ) + j - n : ℤ) * t)
  have hcont (k j : ℕ) : Continuous (F k j) := by unfold F phase; fun_prop
  have hpoint (t : ℝ) : integrand X n t = ∑ k ∈ I, ∑ j ∈ I, F k j t := by
    unfold integrand primeSum I
    simp only [sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    unfold F
    push_cast
    rw [show ((k : ℝ)+j-n)*t = (k*t+j*t)+(-n)*t by ring, phase_add, phase_add]
    ring
  have hrow (k : ℕ) : (∫ t in (0:ℝ)..1, ∑ j ∈ I, F k j t) =
      if k ≤ n then (↑(primeWeight k * primeWeight (n-k)) : ℂ) else 0 := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _)]
    simp only [F, intervalIntegral.integral_const_mul, mode_integral]
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk, sum_eq_single_of_mem (n-k) (show n-k ∈ I by apply mem_range.mpr; omega)]
      · simp [show (k : ℤ) + ↑(n-k) - ↑n = 0 by omega]
      · intro j _ hj; simp [show (k : ℤ) + ↑j - ↑n ≠ 0 by omega]
    · rw [ite_eq_right hk]
      apply sum_eq_zero
      intro j _
      simp [show (k : ℤ) + ↑j - ↑n ≠ 0 by omega]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _]
  simp_rw [hrow, ← sum_filter]
  have hI : I.filter (fun k => k ≤ n) = range (n+1) := by ext k; simp [I]; omega
  rw [hI, reps, Complex.ofReal_sum]

private def minor (X Q n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (GoldbachBa08Approx.arcs X Q Q)ᶜ.indicator (integrand X n) t

private def cutoff (X : ℕ) : ℕ := GoldbachMajorArc.Polylog.cutoff 20 X

private theorem cutoff_atTop : Tendsto cutoff atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro K
  filter_upwards [eventually_ge_atTop (2^K)] with X hX
  exact (Nat.le_log_of_pow_le (by decide) (hX.trans (Nat.le_add_right X 2))).trans
    (Nat.le_self_pow (by decide) _)

private theorem cutoff_geometry : ∀ᶠ X : ℕ in atTop, 2 * cutoff X ^ 2 < X := by
  have asy := (isLittleO_log_rpow_rpow_atTop (40 : ℝ) (by norm_num : (0:ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hbound := asy.bound (show 0 < (1 : ℝ) / (4 * 4^40) by positivity)
  filter_upwards [hbound, eventually_ge_atTop (2 : ℕ)] with X hX hX2
  have hpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  change ‖(Real.log (X:ℝ)) ^ (40:ℝ)‖ ≤ _ * ‖(X:ℝ) ^ (1:ℝ)‖ at hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog _), Real.rpow_one,
    Real.norm_eq_abs, abs_of_pos hpos, show (40:ℝ) = (↑(40:ℕ):ℝ) by norm_num,
    Real.rpow_natCast] at hX
  have hc := pow_le_pow_left₀ (Nat.cast_nonneg (cutoff X) (α := ℝ))
    (GoldbachMajorArc.Polylog.cutoff_le_log 20 hX2) 2
  change (cutoff X : ℝ)^2 ≤ ((4 * Real.log (X : ℝ))^20)^2 at hc
  rw [← pow_mul, show 20*2 = 40 by decide, mul_pow] at hc
  have hr : (2 : ℝ) * (cutoff X : ℝ)^2 < X := by nlinarith only [hc, hX, hpos]
  exact_mod_cast hr

private theorem minor_sq {X : ℕ} (hX : 2 ≤ X) (hL : 0 < Real.log (X : ℝ))
    (hminor : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachBa08Approx.arcs X (cutoff X) (cutoff X) →
      ‖primeSum X t‖ ≤ (X : ℝ)/(Real.log (X : ℝ))^2) :
    ∑ n ∈ largeEven X, ‖minor X (cutoff X) n‖^2 ≤
      (2*(X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ))^2 := by
  let A := GoldbachBa08Approx.arcs X (cutoff X) (cutoff X)
  let L := Real.log (X : ℝ)
  let U := (X : ℝ) / L^2
  have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
  have h := WindowBessel.minorFourthMoment X (X+1) primeWeight A U hA
    (by dsimp [U]; positivity) hminor
  change (∑ n ∈ range (X+1), ‖minor X (cutoff X) n‖^2) ≤
    U^2 * ∑ k ∈ range (X+1), (primeWeight k)^2 at h
  have hsub : largeEven X ⊆ range (X+1) := by
    intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hn).1).2)
  have hweight : (∑ k ∈ range (X+1), (primeWeight k)^2) ≤ 2*(X:ℝ)*L^2 := calc
    _ ≤ ∑ _k ∈ range (X+1), L^2 := by
      apply sum_le_sum
      intro k hk
      unfold primeWeight
      split_ifs with hp
      · exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) (Real.log_le_log
          (by exact_mod_cast hp.pos)
          (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk))) 2
      · simpa using sq_nonneg L
    _ = ((X : ℝ)+1)*L^2 := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
      linarith
  calc
    _ ≤ ∑ n ∈ range (X+1), ‖minor X (cutoff X) n‖^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sq_nonneg _)
    _ ≤ U^2 * (2*(X:ℝ)*L^2) := h.trans
      (mul_le_mul_of_nonneg_left hweight (sq_nonneg _))
    _ = _ := by
      have hL' : L ≠ 0 := hL.ne'
      dsimp only [U]
      change ((X:ℝ)/L^2)^2*(2*(X:ℝ)*L^2) = (2*(X:ℝ))*((X:ℝ)/L)^2
      field_simp

set_option maxHeartbeats 450000 in
private theorem minor_sum {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ largeEven X, ‖minor X (cutoff X) n‖) ≤ ε * (X : ℝ)^2 := by
  obtain ⟨N, hN⟩ := GoldbachEstermann.uniformMinorSum 2 (by norm_num)
  simp only [Nat.ceil_ofNat] at hN
  have hlogs := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4/ε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2:ℕ), hlogs] with X hXN hX hlog
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL : 0 < Real.log (X : ℝ) := (div_pos (by norm_num) hε).trans_le hlog
  have hpoint : ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ GoldbachBa08Approx.arcs X (cutoff X) (cutoff X) →
      ‖primeSum X t‖ ≤ (X : ℝ)/(Real.log (X : ℝ))^2 := by
    intro t ht hA
    have hb : ‖primeSum X t‖ ≤ (X : ℝ) * (Real.log (X : ℝ))^(-(2 : ℝ)) :=
      (hN X hXN t ht hA).2
    simpa only [Real.rpow_neg hL.le, Real.rpow_two, div_eq_mul_inv] using hb
  have hs := minor_sq hX hL hpoint
  let D := ε * (X : ℝ) / 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hdiv : (X : ℝ)/Real.log (X : ℝ) ≤ D/2 := by
    change 4/ε ≤ Real.log (X : ℝ) at hlog
    have hh := (div_le_iff₀ hε).mp hlog
    apply (div_le_iff₀ hL).mpr
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_left hh hXr.le]
  have hcard : (largeEven X).card ≤ X := by
    have h := card_le_card (filter_subset Even (Icc 1 X))
    simpa [largeEven, Nat.card_Icc] using h
  calc
    _ ≤ ∑ n ∈ largeEven X, (D + ‖minor X (cutoff X) n‖^2 / D) := by
      apply sum_le_sum
      intro n _
      let v := ‖minor X (cutoff X) n‖
      change v ≤ D + v^2/D
      have hh : v - D ≤ v^2/D := by
        apply (le_div_iff₀ hD).mpr
        nlinarith only [sq_nonneg (v-D), sq_nonneg v]
      linarith
    _ = ((largeEven X).card : ℝ)*D + (∑ n ∈ largeEven X, ‖minor X (cutoff X) n‖^2) / D := by
      rw [sum_add_distrib, sum_div]
      simp
    _ ≤ (X : ℝ)*D + (2*(X:ℝ))*(D/2)^2/D := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD.le
      · apply div_le_div_of_nonneg_right _ hD.le
        exact hs.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2)
          (by positivity))
    _ ≤ _ := by
      calc
        _ = 3*(X:ℝ)*D/2 := by field_simp; ring
        _ ≤ _ := by dsimp [D]; nlinarith only [mul_nonneg hε.le (sq_nonneg (X:ℝ))]

private def deviation (n : ℕ) : ℝ := |reps n - ((n : ℝ)+1) * singularSeries n|

private theorem triangle_model (J m M v : ℂ) (b : ℝ) (h : ‖J-M‖ ≤ b) :
    ‖J + m - v‖ ≤ (‖m‖ + b) + ‖M-v‖ := by
  have heq : J + m - v = (m + (J-M)) + (M-v) := by abel
  calc
    _ = ‖(m + (J-M)) + (M-v)‖ := congrArg norm heq
    _ ≤ ‖m + (J-M)‖ + ‖M-v‖ := norm_add_le (m + (J-M)) (M-v)
    _ ≤ (‖m‖ + ‖J-M‖) + ‖M-v‖ := add_le_add_left (norm_add_le m (J-M)) ‖M-v‖
    _ ≤ _ := by exact add_le_add_left (add_le_add_right h ‖m‖) ‖M-v‖

set_option maxHeartbeats 600000 in
private theorem mean_deviation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ n ∈ largeEven X, deviation n) ≤ ε * (X : ℝ)^2 := by
  let δ := ε/3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, htail⟩ := small_weighted_envelope hδ
  have hq := (tendsto_atTop.mp cutoff_atTop) K
  filter_upwards [hq, cutoff_geometry, eventually_ge_atTop (1 : ℕ), minor_sum hδ,
    GoldbachMajorArc.Polylog.eventually_totalArcError_lt 20 0 (by decide) hδ]
    with X hQ hgeom hX hminor hmajor
  let Q := cutoff X
  let A := GoldbachBa08Approx.arcs X Q Q
  have hA : MeasurableSet A := GoldbachEstermann.measurable_block_arcs _ _
  have hQpos : 0 < Q := hK.trans_le hQ
  have hmodels := model_error_sum hX hQpos hgeom (htail Q hQ)
  have harc (n : ℕ) : ‖GoldbachBa08Approx.coefficient X n Q Q -
      GoldbachBa08Approx.scaledModel X n Q Q‖ ≤ δ * (X : ℝ) := by
    have hd : 2 * Q * Q < X := by simpa [Q, pow_two, Nat.mul_assoc] using hgeom
    refine (GoldbachBa08Approx.approx hQpos le_rfl hd).trans ?_
    simpa only [Q, cutoff, pow_zero, one_mul] using (hmajor n).le
  have hcard : (largeEven X).card ≤ X := by
    simpa [largeEven, Nat.card_Icc] using card_le_card (filter_subset Even (Icc 1 X))
  have err (n : ℕ) (hn : n ∈ largeEven X) :
      deviation n ≤ (‖minor X Q n‖ + δ * (X : ℝ)) +
        ‖GoldbachBa08Approx.scaledModel X n Q Q - ((n : ℂ)+1)*(singularSeries n : ℂ)‖ := by
    have hnX := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split
      hA ((integrand_continuous X n).intervalIntegrable (μ := volume) 0 1)
    change GoldbachBa08Approx.coefficient X n Q Q + minor X Q n =
      (∫ t in (0:ℝ)..1, integrand X n t) at hsplit
    rw [full_integral hnX] at hsplit
    have hnorm : deviation n = ‖(reps n : ℂ) - ((n : ℂ)+1) * (singularSeries n : ℂ)‖ := by
      unfold deviation
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, ← hsplit]
    let M := GoldbachBa08Approx.scaledModel X n Q Q
    let J := GoldbachBa08Approx.coefficient X n Q Q
    let v := ((n : ℂ)+1)*(singularSeries n : ℂ)
    let m := minor X Q n
    change ‖J + m - v‖ ≤ (‖m‖ + δ * (X : ℝ)) + ‖M-v‖
    exact triangle_model J m M v (δ * (X : ℝ)) (harc n)
  calc
    _ ≤ ∑ n ∈ largeEven X, ((‖minor X Q n‖ + δ * (X : ℝ)) +
        ‖GoldbachBa08Approx.scaledModel X n Q Q - ((n : ℂ)+1)*(singularSeries n : ℂ)‖) :=
      sum_le_sum err
    _ = ((∑ n ∈ largeEven X, ‖minor X Q n‖) +
        ((largeEven X).card : ℝ) * (δ * (X : ℝ))) +
        ∑ n ∈ largeEven X, ‖GoldbachBa08Approx.scaledModel X n Q Q -
          ((n : ℂ)+1)*(singularSeries n : ℂ)‖ := by simp [sum_add_distrib]
    _ ≤ (δ * (X : ℝ)^2 + (X : ℝ)*(δ*(X : ℝ))) + δ*(X : ℝ)^2 :=
      by exact add_le_add (add_le_add hminor
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))) hmodels
    _ = _ := by unfold δ; ring

set_option maxHeartbeats 1200000 in
private theorem exceptional_count (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ X ≥ T, ∀ B ⊆ Icc 4 X,
      (∀ n ∈ B, Even n ∧ ε * singularSeries n * (n : ℝ) <
        |reps n - singularSeries n * (n : ℝ)|) → (B.card : ℝ) ≤ ε * (X : ℝ) := by
  let η := ε^3/24
  have hη : 0 < η := by dsimp [η]; positivity
  have hXlarge : ∀ᶠ X : ℕ in atTop, 4/ε^2 ≤ (X : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
  apply eventually_atTop.mp
  filter_upwards [mean_deviation hη, hXlarge, eventually_ge_atTop (1 : ℕ)] with X hmean hlarge hX
  intro B hB hw
  classical
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  let A : Finset ℕ := B.filter (fun n : ℕ => (n : ℝ) < ε * (X : ℝ)/2)
  let C : Finset ℕ := B.filter (fun n : ℕ => ¬ (n : ℝ) < ε * (X : ℝ)/2)
  have hA : (A.card : ℝ) ≤ ε * (X : ℝ)/2 := by
    let R := ⌊ε * (X : ℝ)/2⌋₊
    have hs : A ⊆ Icc 1 R := by
      intro n hn
      have hn' := mem_filter.mp hn
      have hfour := (mem_Icc.mp (hB hn'.1)).1
      exact mem_Icc.mpr ⟨by omega, Nat.le_floor hn'.2.le⟩
    have hc : A.card ≤ R := by simpa [Nat.card_Icc] using card_le_card hs
    have hr : (R : ℝ) ≤ ε * (X : ℝ)/2 := Nat.floor_le (by positivity)
    exact (show (A.card : ℝ) ≤ R by exact_mod_cast hc).trans hr
  have hCsub : C ⊆ largeEven X := by
    intro n hn
    have hnB := (mem_filter.mp hn).1
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp (hB hnB)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hn₂⟩, (hw n hnB).1⟩
  have heach (n : ℕ) (hn : n ∈ C) : (ε^2/12) * (X : ℝ) ≤ deviation n := by
    have hnB := (mem_filter.mp hn).1
    have hnX := le_of_not_gt (mem_filter.mp hn).2
    have hn₁ : 0 < n := (by decide : 0 < 4).trans_le (mem_Icc.mp (hB hnB)).1
    have hsing := singularSeries_lower hn₁ (hw n hnB).1
    have hs0 : 0 ≤ singularSeries n := by linarith
    have hN : 1 ≤ ε*(n : ℝ)/2 := by
      have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp hlarge
      have h := mul_le_mul_of_nonneg_left hnX hε.le
      nlinarith only [hh, h]
    have hsplit : |reps n - singularSeries n * (n : ℝ)| ≤ deviation n + singularSeries n := by
      rw [show reps n - singularSeries n*(n:ℝ) =
        (reps n - ((n:ℝ)+1)*singularSeries n) + singularSeries n by ring]
      simpa only [deviation, abs_of_nonneg hs0] using abs_add_le
        (reps n - ((n:ℝ)+1)*singularSeries n) (singularSeries n)
    have hsle : singularSeries n ≤ (ε/2) * singularSeries n * (n : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right hN hs0
      convert hh using 1 <;> ring
    calc
      _ = (ε/2)*(1/3)*(ε*(X:ℝ)/2) := by ring
      _ ≤ (ε/2)*singularSeries n*(n:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsing (by positivity)) hnX
          (by positivity) (by positivity)
      _ ≤ deviation n := by linarith only [(hw n hnB).2, hsplit, hsle]
  have hCmass : (C.card : ℝ)*((ε^2/12)*(X : ℝ)) ≤ η*(X : ℝ)^2 := calc
    _ = ∑ _n ∈ C, (ε^2/12)*(X : ℝ) := by simp
    _ ≤ ∑ n ∈ C, deviation n := sum_le_sum heach
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hCsub
      (fun n _ _ => abs_nonneg _)).trans hmean
  have hC : (C.card : ℝ) ≤ ε*(X : ℝ)/2 := by
    apply (le_of_mul_le_mul_right _ (show 0 < (ε^2/12)*(X : ℝ) by positivity))
    convert hCmass using 1
    dsimp [η]
    ring
  have hc := card_filter_add_card_filter_not (s := B)
    (p := fun n : ℕ => (n : ℝ) < ε * (X : ℝ)/2)
  have hc' : (A.card : ℝ) + (C.card : ℝ) = B.card := by exact_mod_cast hc
  linarith

end
end OrdinaryGoldbachAsymptotic

theorem Conjectures.Cuts.Task60ca7b8128a05ae4557693b2 : (have x1 : ℕ → ℝ := fun (x1 : ℕ) => if Nat.Prime x1 then Real.log (↑x1 : ℝ) else (0 : ℝ); have x2 : ℕ → ℝ := fun (x2 : ℕ) =>   have x3 : ℝ := ∏' (x3 : ℕ), if Nat.Prime x3 ∧ (2 : ℕ) < x3 then (1 : ℝ) - (1 : ℝ) / ((↑x3 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ);   (2 : ℝ) * x3 * ∏ x4 ∈ x2.primeFactors with (2 : ℕ) < x4, ((↑x4 : ℝ) - (1 : ℝ)) / ((↑x4 : ℝ) - (2 : ℝ)); ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → ∀ x8 ⊆ Finset.Icc (4 : ℕ) x6, (∀ x10 ∈ x8, Even x10 ∧ x3 * x2 x10 * (↑x10 : ℝ) < |∑ x12 ∈ Finset.range (x10 + (1 : ℕ)), x1 x12 * x1 (x10 - x12) - x2 x10 * (↑x10 : ℝ)|) → (↑x8.card : ℝ) ≤ x3 * (↑x6 : ℝ)) := by
  exact OrdinaryGoldbachAsymptotic.exceptional_count
