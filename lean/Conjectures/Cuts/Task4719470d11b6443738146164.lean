import Conjectures.Goldbach.B13BilateralVaughanReduction

/- The progression expansion is adapted from the published B13 bilateral Vaughan
reduction, goldbach-proofs PRs #2468 and #5001 (Apache-2.0). -/

open Finset Filter ArithmeticFunction MeasureTheory Asymptotics Topology
open B13BilateralVaughanReductionProof
open DyadicMixedB4Geometric DyadicMixedB4Arithmetic DyadicMixedB4Scale DyadicMixedB4ArcGeometry
open DyadicMixedB4PairIntegral DyadicMixedB4ArcDecomposition
open DyadicMixedB4MoebiusGauss DyadicMixedB4EnergyTail DyadicMixedB4TailScale
open DyadicMixedB4NumericBudgets DyadicMixedB4Finish DyadicMixedB4DivisorGrowth
open scoped Classical

noncomputable section
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace B13MiddleShortSteps

private def upper (n : ℕ) := upperCut n

private def root (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1/2 : ℝ)⌋₊

private def middleWeight (n b : ℕ) : ℝ :=
  if cofactorCap n < b ∧ b ≤ root n ∧ b.Prime ∧ ¬b ∣ n then vonMangoldt b else 0

private def coefficient (n : ℕ) : ℕ → ℝ :=
  bandCoefficient n (cutoffB n) (upper n) (middleWeight n)


set_option maxHeartbeats 1400000 in
private theorem band_as_tails (n lo hi m : ℕ) (weight : ℕ → ℝ) (ordered : lo ≤ hi) :
    bandCoefficient n lo hi weight m =
      upperBandWeight (cutoffU n) lo (fun d => (μ d : ℝ)) weight m -
      upperBandWeight (cutoffU n) hi (fun d => (μ d : ℝ)) weight m := by
  unfold bandCoefficient upperBandWeight
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hl : lo < a
  · by_cases hh : a ≤ hi
    · simp [hl, hh, not_lt_of_ge hh]
    · simp [hl, hh, lt_of_not_ge hh]
  · have nh : ¬hi < a := fun h => hl (ordered.trans_lt h)
    simp [hl, nh]

set_option maxHeartbeats 1400000 in
private theorem ordered (n : ℕ) (hn : 0 < n) : 1 ≤ cutoffB n ∧ cutoffB n ≤ upper n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨Nat.le_floor (Real.one_le_rpow h (by norm_num)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h (by norm_num))⟩

set_option maxHeartbeats 1400000 in
private theorem root_le (n : ℕ) (hn : 0 < n) : root n ≤ n := by
  apply Nat.floor_le_of_le
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num)

set_option maxHeartbeats 1400000 in
private theorem tail_expansion (n lo : ℕ) (hn : 0 < n) (hlo : 1 ≤ lo) (t : ℝ) :
    plainPolynomial n (fun m =>
      (upperBandWeight (R := ℝ) (cutoffU n) lo (fun d => (μ d : ℝ)) (middleWeight n) m : ℂ)) t =
      ∑ b ∈ Ioc (cutoffU n) (root n), ∑ d ∈ Icc 1 (min (cutoffU n) (n/b)),
        (-(μ d : ℂ) * (middleWeight n b : ℂ)) *
          wave (d*b) (lo/d) (n/(d*b)) t := by
  let w (b : ℕ) : ℂ := middleWeight n b
  let f (m : ℕ) : ℂ := phase ((m : ℝ) * t)
  let U := cutoffU n
  have cast (m : ℕ) :
      (↑(upperBandWeight (R := ℝ) U lo (fun d => (μ d : ℝ)) (middleWeight n) m) : ℂ) =
        upperBandWeight (R := ℂ) U lo (fun d => (μ d : ℂ)) w m := by
    unfold upperBandWeight w
    push_cast
    rfl
  have hpoly :
      plainPolynomial n (fun m =>
        (upperBandWeight (R := ℝ) U lo (fun d => (μ d : ℝ)) (middleWeight n) m : ℂ)) t =
        ∑ m ∈ range (n+1), upperBandWeight U lo (fun d => (μ d : ℂ)) w m * f m := by
    exact sum_congr rfl fun m _ => congrArg (fun z : ℂ => z*f m) (cast m)
  change plainPolynomial n (fun m =>
    (upperBandWeight (R := ℝ) U lo (fun d => (μ d : ℝ)) (middleWeight n) m : ℂ)) t = _
  rw [hpoly]
  have hp (a b : ℕ) (ha : lo<a) (hab : a*b≤n) : b ≤ n :=
    (Nat.le_mul_of_pos_left b (by omega)).trans hab
  have hz (a : ℕ) (ha : lo<a) : (∑ d ∈ a.divisors, (μ d : ℂ)) = 0 := by
    have nonunit : a ≠ 1 := by omega
    have hi : (∑ d ∈ a.divisors, μ d) = 0 := by
      rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta, one_apply_ne nonunit]
    exact_mod_cast hi
  rw [upper_band_progressions n U lo n le_rfl hp (fun d => (μ d : ℂ)) w f hz]
  change (∑ b ∈ Ioc U n, ∑ d ∈ Icc 1 (min U (n/b)), (-(μ d : ℂ) * w b) *
    wave (d*b) (lo/d) (n/(d*b)) t) = _
  symm
  refine sum_subset (fun b hb => ?_) (fun b hb hnot => ?_)
  · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1, (mem_Ioc.mp hb).2.trans (root_le n hn)⟩
  · have hlarge : ¬b ≤ root n := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1,h⟩)
    simp [middleWeight, hlarge]

private def indices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc (cutoffU n) (root n)).sigma fun b => Icc 1 (min (cutoffU n) (n / b))

private def step (i : Σ _ : ℕ, ℕ) : ℕ := i.2*i.1

private def weightOf (n : ℕ) (i : Σ _ : ℕ, ℕ) : ℂ :=
  -(μ i.2 : ℂ) * (middleWeight n i.1 : ℂ)

private def shortWaves (n lo : ℕ) : ShortSuffixWaves n (Σ _ : ℕ, ℕ) where
  items := (indices n).filter (fun i => step i ≤ maximumStep n)
  step := step
  lower := fun i => lo / i.2
  weight := weightOf n
  step_range := by
    intro i hi
    obtain ⟨hmem, hstep⟩ := mem_filter.mp hi
    obtain ⟨hb, hd⟩ := mem_sigma.mp hmem
    obtain ⟨hb₀, hb₁⟩ := mem_Ioc.mp hb
    obtain ⟨hd₀, hd₁⟩ := mem_Icc.mp hd
    exact ⟨Nat.mul_pos hd₀ (by omega), hstep⟩

set_option maxHeartbeats 1400000 in
private theorem weight_bound (n lo : ℕ) (hn : 0 < n) {T : ℝ}
    (hT : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (shortWaves n lo).WeightBound (T*logBudget n) := by
  intro u hu
  let cells := (shortWaves n lo).items.filter fun i => step i = u
  have hu₀ := (mem_Icc.mp hu).1
  have hu₁ : u ≤ n := (mem_Icc.mp hu).2.trans (cutoffs_ordered n hn).2.2.2
  have card : cells.card ≤ u.divisors.card := by
    refine card_le_card_of_injOn Sigma.fst ?_ ?_
    · intro i hi
      have hh := (mem_filter.mp (show i∈cells from hi)).2
      exact Nat.mem_divisors.mpr ⟨⟨i.2, hh.symm.trans (Nat.mul_comm ..)⟩, by omega⟩
    · intro i hi j hj hij
      obtain ⟨hi, he₁⟩ := mem_filter.mp (show i∈cells from hi)
      obtain ⟨_, he₂⟩ := mem_filter.mp (show j∈cells from hj)
      rcases i with ⟨b,d⟩
      rcases j with ⟨b',d'⟩
      change b=b' at hij
      subst b'
      have hb : 0 < b := by
        have hmem := (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp hi).1).1).1
        change cutoffU n < b at hmem
        exact (Nat.zero_le _).trans_lt hmem
      have hd : d=d' := Nat.eq_of_mul_eq_mul_right hb (he₁.trans he₂.symm)
      subst d'
      rfl
  change (∑ i ∈ cells, ‖weightOf n i‖) ≤ _
  calc
    _ ≤ ∑ _i ∈ cells, logBudget n := by
      apply sum_le_sum
      intro i hi
      have hlo := (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).1
      have hhi := (mem_Ioc.mp (mem_sigma.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).2
      have hb₀ : 0 < i.1 := by omega
      have hb₁ := hhi.trans (root_le n hn)
      have hlog : ‖(middleWeight n i.1 : ℂ)‖ ≤ logBudget n := by
        unfold middleWeight
        split
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log.trans (log_le_logBudget hb₀ hb₁)
        · exact (by simpa using (one_le_logBudget n).trans' (show (0:ℝ)≤1 by norm_num))
      rw [weightOf, norm_mul, norm_neg]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_moebiusComplex_le_one i.2)).trans hlog
    _ = (cells.card : ℝ)*logBudget n := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast card : (cells.card : ℝ) ≤ u.divisors.card).trans
      (hT u hu₁)) ((one_le_logBudget n).trans' (by norm_num))

private def stepTail (n lo : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  ∑ i ∈ (indices n).filter (fun i => gate (step i)),
    weightOf n i * wave (step i) (lo/i.2) (n/(step i)) t

private def stepPolynomial (n : ℕ) (gate : ℕ → Prop) (t : ℝ) : ℂ :=
  stepTail n (cutoffB n) gate t - stepTail n (upper n) gate t

private def stepIntegral (n : ℕ) (gate : ℕ → Prop) : ℂ :=
  secondPolynomialIntegral n (stepPolynomial n gate)

set_option maxHeartbeats 1400000 in
private theorem middle_step_expansion (n : ℕ) (hn : 0 < n) (t : ℝ) :
    plainPolynomial n (fun m => (coefficient n m : ℂ)) t = stepPolynomial n (fun _ => True) t := by
  have h := ordered n hn
  have tail (lo : ℕ) (hlo : 1 ≤ lo) :
      plainPolynomial n (fun m =>
        (upperBandWeight (R := ℝ) (cutoffU n) lo (fun d => (μ d : ℝ)) (middleWeight n) m : ℂ)) t =
        stepTail n lo (fun _ => True) t := by
    rw [tail_expansion n lo hn hlo t]
    simp [stepTail, indices, sum_sigma, weightOf, step]
  rw [stepPolynomial, ← tail (cutoffB n) h.1, ← tail (upper n) (h.1.trans h.2)]
  simp only [plainPolynomial, coefficient, band_as_tails n _ _ _ (middleWeight n) h.2,
    Complex.ofReal_sub, sub_mul, sum_sub_distrib]

set_option maxHeartbeats 1400000 in
private theorem middle_step_partition (n : ℕ) (hn : 0 < n) (gate : ℕ → Prop) (t : ℝ) :
    plainPolynomial n (fun m => (coefficient n m : ℂ)) t =
      stepPolynomial n gate t + stepPolynomial n (fun v => ¬gate v) t := by
  rw [middle_step_expansion n hn]
  have htail (lo : ℕ) : stepTail n lo (fun _ => True) t =
      stepTail n lo gate t + stepTail n lo (fun v => ¬gate v) t := by
    simpa only [stepTail, filter_true] using
      (sum_filter_add_sum_filter_not (indices n) (fun i => gate (step i))
        (fun i => weightOf n i * wave (step i) (lo/i.2) (n/(step i)) t)).symm
  simp only [stepPolynomial, htail]
  ring

set_option maxHeartbeats 1400000 in
private theorem norm_mixedIntegral_le {n : ℕ} (hn : 2 ≤ n)
    (width : 4 * cutoffH n * maximumStep n ≤ n) {T : ℝ} (hT : 1 ≤ T)
    (hdiv : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    ‖stepIntegral n (fun v => v ≤ maximumStep n)‖ ≤ 2*(totalConstant * finalScale n T) := by
  let base := shortWaves n (cutoffB n)
  let top := shortWaves n (upper n)
  let s := (wide n (cutoffB n) (cutoffH n))ᶜ
  let integrand (g : ℝ → ℂ) := s.indicator (fun t => plainPolynomial n (lowCoefficients n) t *
    g t * phase (-(n : ℝ)*t))
  have hcont (lo : ℕ) : Continuous (shortWaves n lo).polynomial := by
    unfold ShortSuffixWaves.polynomial
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (DyadicMixedB4OffWaveMoment.wave_continuous ..)
  have hint (g : ℝ → ℂ) (hg : Continuous g) : IntervalIntegrable (integrand g) volume 0 1 := by
    apply indicator_intervalIntegrable _ (wide_measurable ..).compl
    unfold plainPolynomial phase
    fun_prop
  have heq : stepIntegral n (fun v => v ≤ maximumStep n) = base.deepIntegral - top.deepIntegral := by
    change (∫ t in (0 : ℝ)..1, integrand (stepPolynomial n (fun v => v ≤ maximumStep n)) t) =
      (∫ t in (0 : ℝ)..1, integrand base.polynomial t)-(∫ t in (0 : ℝ)..1, integrand top.polynomial t)
    rw [← intervalIntegral.integral_sub (hint base.polynomial (hcont _)) (hint top.polynomial (hcont _))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    by_cases ht : t ∈ s
    · simp only [integrand, Set.indicator_of_mem ht, stepPolynomial, stepTail, base, top,
        ShortSuffixWaves.polynomial, shortWaves]
      ring
    · simp only [integrand, Set.indicator_of_notMem ht, sub_self]
  rw [heq]
  have hbase := base.norm_deepIntegral_le hn width hT hdiv (weight_bound n (cutoffB n) (by omega) hdiv)
  have htop := top.norm_deepIntegral_le hn width hT hdiv (weight_bound n (upper n) (by omega) hdiv)
  exact (norm_sub_le ..).trans (by linarith only [hbase, htop])

set_option maxHeartbeats 1400000 in
private theorem divisor_envelope_for_right (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity

set_option maxHeartbeats 1400000 in
private theorem eventually_log_budget_le_for_right (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, logBudget n ≤ (n : ℝ) ^ p := by
  have limit : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ p) atTop (𝓝 0) := by
    have realLimit := (isLittleO_log_rpow_rpow_atTop (1 : ℕ)
      hp).tendsto_div_nhds_zero
    simpa only [Real.rpow_one, Nat.cast_one, Function.comp_def] using
      realLimit.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with n hn small
  have nLower : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have nPositive : (0 : ℝ) < n := by linarith only [nLower]
  have logTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) nLower
  have big : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith only [nLower])
      (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logSquare := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) big
  rw [Real.log_pow] at logSquare
  norm_num at logSquare
  have logBound : logBudget n ≤ 4 * Real.log n := by
    unfold logBudget
    linarith only [logSquare, logTwo, Real.log_two_gt_d9]
  have divided := (div_lt_iff₀ (Real.rpow_pos_of_pos nPositive _)).mp small
  exact logBound.trans (by linarith only [divided])

set_option maxHeartbeats 1400000 in
private theorem right_finalScale_eventually (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ T : ℝ, 1 ≤ T ∧ (∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) ∧
      totalConstant * finalScale n (T^3) ≤ e * (n : ℝ) := by
  obtain ⟨D, D1, divBound⟩ := divisor_envelope_for_right 8192 (by decide)
  let C := totalConstant * D ^ 15
  have limit : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(5 / 4096) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4096)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have scaled : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(5 / 4096) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul limit
  filter_upwards [eventually_ge_atTop 1, eventually_log_budget_le_for_right (1/8192) (by norm_num),
    scaled.eventually_lt_const he] with n hn logSmall small
  let X := (n : ℝ) ^ (1 / 8192 : ℝ)
  let T := D * X
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have nr : (0 : ℝ) < n := zero_lt_one.trans_le nOne
  have T1 : 1 ≤ T := one_le_mul_of_one_le_of_one_le D1 (Real.one_le_rpow nOne (by norm_num))
  refine ⟨T,T1,divBound n,?_⟩
  have eq : X ^ 22 * (n : ℝ) ^ (255 / 256 : ℝ) =
      (n : ℝ) ^ (-(5 / 4096) : ℝ) * (n : ℝ) := by
    unfold X
    rw [← Real.rpow_natCast, ← Real.rpow_mul nr.le, ← Real.rpow_add nr]
    calc
      _ = (n : ℝ) ^ (-(5 / 4096) + 1 : ℝ) := by congr 1; norm_num
      _ = (n : ℝ) ^ (-(5 / 4096) : ℝ) * (n : ℝ) ^ (1 : ℝ) := Real.rpow_add nr _ _
      _ = _ := by rw [Real.rpow_one]
  calc
    _ ≤ totalConstant * ((T^3)^5 * X^7 * (n : ℝ) ^ (255 / 256 : ℝ)) := by
      unfold finalScale
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (one_le_logBudget n)) logSmall 7) (by positivity))
        (by positivity)) totalConstant_nonnegative
    _ = C * (X ^ 22 * (n : ℝ) ^ (255 / 256 : ℝ)) := by unfold C T; ring
    _ = (C * (n : ℝ) ^ (-(5 / 4096) : ℝ)) * (n : ℝ) := by rw [eq]; unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le nr.le

set_option maxHeartbeats 1400000 in
private theorem short_steps_saving : saving (fun n => stepIntegral n (fun v => v ≤ maximumStep n)) := by
  intro ε hε
  have hbound : ∀ᶠ n : ℕ in atTop, ‖stepIntegral n (fun v => v ≤ maximumStep n)‖ ≤ ε*(n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, eventually_small_width,
      right_finalScale_eventually (ε/2) (by positivity)] with n hn hwidth hbudget
    obtain ⟨T, hT, hdiv, hscale⟩ := hbudget
    have hT3 : 1 ≤ T^3 := one_le_pow₀ hT
    have hdiv3 (m : ℕ) (hm : m ≤ n) : (m.divisors.card : ℝ) ≤ T^3 :=
      (hdiv _ hm).trans (by simpa only [pow_one] using pow_le_pow_right₀ hT (show 1 ≤ (3 : ℕ) by decide))
    exact (norm_mixedIntegral_le hn hwidth hT3 hdiv3).trans (by linarith only [hscale])
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  exact ⟨N, fun n hn _ => hN n hn⟩


private def restrictedTail (n lo : ℕ) (gate : ℕ → Prop) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ cutoffU n < m/a),
    (-(∑ d ∈ a.divisors.filter (fun d => d ≤ cutoffU n ∧ gate (d*(m/a))), (μ d : ℝ))) *
      middleWeight n (m/a)

private def restrictedCoefficient (n : ℕ) (gate : ℕ → Prop) (m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => cutoffB n < a ∧ a ≤ upper n ∧ cutoffU n < m/a),
    (-(∑ d ∈ a.divisors.filter (fun d => d ≤ cutoffU n ∧ gate (d*(m/a))), (μ d : ℝ))) *
      middleWeight n (m/a)

set_option maxHeartbeats 1400000 in
private theorem tail_from_restricted (n lo : ℕ) (hn : 0 < n) (gate : ℕ → Prop) (t : ℝ) :
    plainPolynomial n (fun m => (restrictedTail n lo gate m : ℂ)) t = stepTail n lo gate t := by
  let U := cutoffU n
  let w (b : ℕ) : ℂ := middleWeight n b
  let c (m : ℕ) : ℂ := (restrictedTail n lo gate m : ℂ)
  let p (m : ℕ) := phase ((m : ℝ)*t)
  let term (d b k : ℕ) := if gate (d*b) then (-(μ d : ℂ))*w b*p (d*b*k) else 0
  have removeZero : (∑ m ∈ range (n+1), c m*p m) = ∑ m ∈ Icc 1 n, c m*p m := by
    symm
    refine sum_subset (fun m hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)) ?_
    intro m hm hnot
    have h0 : m = 0 := by
      by_contra hne
      exact hnot (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hne, Nat.lt_succ_iff.mp (mem_range.mp hm)⟩)
    simp [h0,c,restrictedTail]
  have restrict : ∀ a b : ℕ, lo < a → a*b ≤ n → b ≤ n := by
    intro a b ha hb
    exact (Nat.le_mul_of_pos_left b (by omega)).trans hb
  change (∑ m ∈ range (n+1), c m*p m) = _
  calc
    _ = ∑ m ∈ Icc 1 n, c m*p m := removeZero
    _ = ∑ m ∈ Icc 1 n, ∑ a ∈ m.divisors,
      if lo < a ∧ U < m/a then
        ∑ d ∈ a.divisors, if d ≤ U then term d (m/a) (a/d) else 0
      else 0 := by
      refine sum_congr rfl fun m _ => ?_
      simp only [c, restrictedTail, Complex.ofReal_sum, sum_filter, sum_mul]
      refine sum_congr rfl fun a ha => ?_
      by_cases hBand : lo < a ∧ cutoffU n < m/a
      · have hBand' : lo < a ∧ U < m/a := hBand
        simp only [hBand,hBand',and_self,ite_true, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_sum, ← sum_neg_distrib, sum_mul]
        refine sum_congr rfl fun d hd => ?_
        have hprod : d*(m/a)*(a/d)=m := by
          calc
            _ = (d*(a/d))*(m/a) := by ac_rfl
            _ = m := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),
              Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
        by_cases hsmall : d ≤ cutoffU n <;> by_cases hgate : gate (d*(m/a)) <;>
          simp [U,hsmall,hgate,hprod,term,w]
      · have hBand' : ¬(lo < a ∧ U < m/a) := hBand
        simp [hBand,hBand']
    _ = ∑ b ∈ Ioc U n, ∑ d ∈ Icc 1 (min U (n/b)),
      ∑ k ∈ Ioc (lo/d) (n/(d*b)), term d b k :=
      finite_divisor_triples n U lo n le_rfl restrict term
    _ = ∑ b ∈ Ioc U (root n), ∑ d ∈ Icc 1 (min U (n/b)),
      ∑ k ∈ Ioc (lo/d) (n/(d*b)), term d b k := by
      symm
      refine sum_subset (fun b hb => ?_) (fun b hb hnot => ?_)
      · exact mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2.trans (root_le n hn)⟩
      · have hlarge : ¬b ≤ root n := fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hb).1,h⟩)
        apply sum_eq_zero fun d _ => sum_eq_zero fun k _ => ?_
        simp [term,w,middleWeight,hlarge]
    _ = _ := by
      unfold stepTail
      rw [sum_filter, indices, sum_sigma]
      refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      simp only [weightOf, step]
      by_cases hg : gate (d*b)
      · simp only [term, hg, ite_true, ← mul_sum]
        rfl
      · simp [term,hg]

set_option maxHeartbeats 1400000 in
private theorem restricted_polynomial_eq (n : ℕ) (hn : 0 < n) (gate : ℕ → Prop) (t : ℝ) :
    plainPolynomial n (fun m => (restrictedCoefficient n gate m : ℂ)) t = stepPolynomial n gate t := by
  have hp (m : ℕ) : restrictedCoefficient n gate m =
      restrictedTail n (cutoffB n) gate m - restrictedTail n (upper n) gate m := by
    simp only [restrictedCoefficient,restrictedTail,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have hLH := (ordered n hn).2
    by_cases hh : upper n < a
    · have hl := hLH.trans_lt hh
      simp [hl,hh,not_le_of_gt hh]
    · simp [hh,le_of_not_gt hh]
  have hd (lo : ℕ) := tail_from_restricted n lo hn gate t
  rw [stepPolynomial, ← hd (cutoffB n), ← hd (upper n)]
  simp only [plainPolynomial, hp, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

set_option maxHeartbeats 1400000 in
private theorem restricted_mixed_eq (n : ℕ) (hn : 0 < n) (gate : ℕ → Prop) :
    mixedIntegral n (restrictedCoefficient n gate) = stepIntegral n gate := by
  unfold mixedIntegral stepIntegral
  rw [show plainPolynomial n (fun m => (restrictedCoefficient n gate m : ℂ)) = stepPolynomial n gate from
    funext (restricted_polynomial_eq n hn gate)]



end B13MiddleShortSteps

end

open Topology
open scoped ComplexConjugate

/- B13 Fourier identities and divisor estimate are adapted from
goldbach-proofs, Conjectures/Goldbach/B13BilateralVaughanReduction.lean,
which attributes the divisor estimate to goldbach-proofs PR #2468,
revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/


namespace B13MiddleShortFinal

open B13MiddleShortSteps

noncomputable section

private def frequency (k : ℤ) : ℂ := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

private def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp (frequency k * (t : ℂ))

set_option maxHeartbeats 1400000 in
private theorem continuous_mode (k : ℤ) : Continuous (mode k) := by
  unfold mode
  fun_prop

set_option maxHeartbeats 1400000 in
private theorem mode_integral (k : ℤ) :
    (∫ t in (0 : ℝ)..1, mode k t) = if k = 0 then 1 else 0 := by
  by_cases zero : k = 0
  · simp [zero, mode, frequency]
  · have kNonzero : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr zero
    have piNonzero : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have frequencyNonzero : frequency k ≠ 0 := by
      exact mul_ne_zero kNonzero (mul_ne_zero (mul_ne_zero (by norm_num) piNonzero) Complex.I_ne_zero)
    change (∫ t in (0 : ℝ)..1, Complex.exp (frequency k * (t : ℂ))) = _
    rw [ite_eq_right zero, integral_exp_mul_complex frequencyNonzero]
    simp [frequency, Complex.exp_int_mul_two_pi_mul_I]

set_option maxHeartbeats 1400000 in
private theorem mode_mul_conj (j k : ℤ) (t : ℝ) :
    mode j t * star (mode k t) = mode (j - k) t := by
  change Complex.exp (frequency j * (t : ℂ)) *
    conj (Complex.exp (frequency k * (t : ℂ))) = _
  rw [← Complex.exp_conj, ← Complex.exp_add]
  unfold mode frequency
  congr 1
  have conjTwo : (starRingEnd ℂ) 2 = 2 := by
    simpa only [Nat.cast_ofNat] using (map_natCast (starRingEnd ℂ) 2)
  simp [map_mul, Complex.conj_I, Int.cast_sub, conjTwo]
  ring

set_option maxHeartbeats 1400000 in
private theorem parseval_finite_modes (limit : ℕ) (coefficient : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1,
      ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ j ∈ range limit, ((‖coefficient j‖ ^ 2 : ℝ) : ℂ) := by
  let entry (j k : ℕ) (t : ℝ) : ℂ :=
    coefficient j * star (coefficient k) * mode ((j : ℤ) - (k : ℤ)) t
  have entryContinuous (j k : ℕ) : Continuous (entry j k) :=
    continuous_const.mul (continuous_mode ((j : ℤ) - (k : ℤ)))
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ range limit, ∑ k ∈ range limit, entry j k t := by
      apply intervalIntegral.integral_congr
      intro t _
      change ((‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      change (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) *
          star (∑ j ∈ range limit, coefficient j * mode (j : ℤ) t) = _
      rw [star_sum, sum_mul_sum]
      refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      rw [star_mul]
      calc
        _ = coefficient j * star (coefficient k) *
            (mode (j : ℤ) t * star (mode (k : ℤ) t)) := by ac_rfl
        _ = _ := by rw [mode_mul_conj]
    _ = ∑ j ∈ range limit, ∑ k ∈ range limit, ∫ t in (0 : ℝ)..1, entry j k t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        exact fun k _ => (entryContinuous j k).intervalIntegrable _ _
      · intro j _
        exact (continuous_finsetSum _ fun k _ => entryContinuous j k).intervalIntegrable _ _
    _ = _ := by
      refine sum_congr rfl fun j jMember => ?_
      rw [sum_eq_single_of_mem j jMember]
      · simp [entry, intervalIntegral.integral_const_mul, mode_integral, Complex.mul_conj']
      · intro k _ different
        have frequencyNonzero : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
        simp [entry, intervalIntegral.integral_const_mul, mode_integral, frequencyNonzero]

set_option maxHeartbeats 1400000 in
private theorem parseval_real (limit : ℕ) (coefficient : ℕ → ℂ) :
    (∫ t in (0 : ℝ)..1, ‖∑ j ∈ range limit, coefficient j * mode (j : ℤ) t‖ ^ 2) =
      ∑ j ∈ range limit, ‖coefficient j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  exact parseval_finite_modes limit coefficient

set_option maxHeartbeats 1400000 in
private theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)


set_option maxHeartbeats 1400000 in
private theorem divisor_envelope_at (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, m ≤ n →
    (m.divisors.card : ℝ) ≤ C * (n : ℝ) ^ (1 / (k : ℝ) : ℝ) := by
  obtain ⟨C, CLower, estimate⟩ := divisorPower k hk
  let p : ℝ := 1 / (k : ℝ)
  have CNonnegative : 0 ≤ C := zero_le_one.trans CLower
  refine ⟨C ^ p, Real.one_le_rpow CLower (by unfold p; positivity), fun n m upper => ?_⟩
  by_cases mPositive : 0 < m
  · have mReal : (m : ℝ) ≤ n := by exact_mod_cast upper
    have standard := (estimate m mPositive).trans (mul_le_mul_of_nonneg_left mReal CNonnegative)
    have powered := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m.divisors.card) k) standard
      (show 0 ≤ p by dsimp [p]; positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m.divisors.card),
      Real.mul_rpow CNonnegative (Nat.cast_nonneg n)] at powered
    have kReal : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have kp : (k : ℝ) * p = 1 := by unfold p; field_simp
    rw [kp, Real.rpow_one] at powered
    exact powered
  · have mZero : m = 0 := by omega
    subst m
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    positivity


private def F (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ)^x⌋₊

private def phase (t : ℝ) : ℂ := Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

private def wide (n : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧
  a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}

private def weight (n l r p q m : ℕ) : ℝ := ∑ a ∈ m.divisors with l<a ∧ a≤r ∧
  max (F n (1/16)) p < m/a ∧ m/a≤q, (∑ d ∈ a.divisors with F n (1/16)<d,
  ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * ArithmeticFunction.vonMangoldt (m/a)

private def poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ m ∈ range (n+1), (u m : ℂ)*phase ((m:ℝ)*t)

private def J (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t

private def trim (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then u m else 0

private def edge (n : ℕ) (u : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ Ioo (F n (63/64)) (n-F n (63/64)) then 0 else u m

set_option maxHeartbeats 1400000 in
private theorem wide_measurable (n : ℕ) : MeasurableSet (wide n) := by
  let A (q a : ℕ) : Set ℝ := {t | 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q ∧
    |t-(a:ℝ)/q| ≤ (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)}
  have ha : wide n = ⋃ q : ℕ, ⋃ a : ℕ, A q a := by ext t; simp [wide, A]
  rw [ha]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro a
  by_cases h : 1 ≤ q ∧ q ≤ F n (1/3) ∧ a ≤ q ∧ a.Coprime q
  · have hA : A q a = {t : ℝ | |t-(a:ℝ)/q| ≤
        (↑(256*F n (1/3)*(Nat.log 2 (n+2))^2 : ℕ):ℝ)/((q:ℝ)*n)} := by
      ext t
      obtain ⟨h1, h2, h3, h4⟩ := h
      simp only [A, Set.mem_ofPred_eq, h1, h2, h3, true_and]
      exact and_iff_right h4
    rw [hA]
    exact (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const).measurableSet
  · have hA : A q a = ∅ := by
      ext t
      simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      tauto
    rw [hA]
    exact MeasurableSet.empty

set_option maxHeartbeats 1400000 in
private theorem weight_bound (n l r p q m : ℕ) (hm : m ≤ n) (hn : 0 < n) :
    |weight n l r p q m| ≤ (m.divisors.card : ℝ)^2 * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  unfold weight
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ m.divisors.filter (fun a => l < a ∧ a ≤ r ∧
          max (F n (1/16)) p < m/a ∧ m/a≤q), (m.divisors.card : ℝ)*Real.log n := by
      apply sum_le_sum
      intro a ha
      have ha' := (mem_filter.mp ha).1
      have hm0 : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha')
      have haq : 0 < m/a := Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors ha'))
        (Nat.pos_of_mem_divisors ha')
      have hMangoldt : ArithmeticFunction.vonMangoldt (m/a) ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast haq)
          (by exact_mod_cast (Nat.div_le_self m a).trans hm))
      have hμ : ‖∑ d ∈ a.divisors with F n (1/16) < d,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ)‖ ≤ (m.divisors.card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _d ∈ a.divisors with F n (1/16)<_d, (1:ℝ) := by
            apply sum_le_sum
            intro d _
            rw [Real.norm_eq_abs]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          _ ≤ ∑ _d ∈ m.divisors, (1:ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd
              have hd' := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
              exact Nat.mem_divisors.mpr ⟨hd'.trans (Nat.dvd_of_mem_divisors ha'), hm0.ne'⟩
            · intros; norm_num
          _ = _ := by simp
      rw [norm_mul, Real.norm_eq_abs (ArithmeticFunction.vonMangoldt _),
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul hμ hMangoldt ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ ≤ ∑ _a ∈ m.divisors, (m.divisors.card : ℝ)*Real.log n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hlog)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 1400000 in
private theorem eventually_weight_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ l r p q m : ℕ, m ≤ n → |weight n l r p q m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
  obtain ⟨C, hc, hC⟩ := divisor_envelope_at 4096 (by decide)
  refine ⟨C^(2:ℕ), by positivity, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1/2048:ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2048)).bound
        (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1, hlog] with n hn hlog
  intro l r p q m hm
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hlog0,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
  refine (weight_bound n l r p q m hm (by omega)).trans ?_
  calc
    _ ≤ (C*(n:ℝ)^(1/4096:ℝ))^(2:ℕ) * (n:ℝ)^(1/2048:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hC n m hm) 2) hlog hlog0 (by positivity)
    _ = _ := by
      rw [mul_pow, pow_two ((n:ℝ)^(1/4096:ℝ)), ← Real.rpow_add (show 0 < (n:ℝ) by positivity), mul_assoc,
        ← Real.rpow_add (show 0 < (n:ℝ) by positivity)]
      norm_num

set_option maxHeartbeats 1400000 in
private theorem poly_continuous (n : ℕ) (u : ℕ → ℝ) : Continuous (poly n u) := by
  unfold poly phase
  fun_prop

set_option maxHeartbeats 1400000 in
private theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

set_option maxHeartbeats 1400000 in
private theorem J_integrable (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ) :
    IntervalIntegrable (D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : Continuous (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) := by
    apply ((poly_continuous n u).mul (poly_continuous n v)).mul
    unfold phase
    fun_prop
  exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hD

set_option maxHeartbeats 1400000 in
private theorem J_add_right (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
    J n D u (v+w) = J n D u v + J n D u w := by
  unfold J
  rw [← intervalIntegral.integral_add (J_integrable n D hD u v) (J_integrable n D hD u w)]
  apply intervalIntegral.integral_congr
  intro t _
  have hs : poly n (v+w) t = poly n v t + poly n w t := by
    simp [poly, Pi.add_apply, add_mul, sum_add_distrib]
  by_cases ht : t ∈ D <;> simp [ht, hs, mul_add, add_mul]

set_option maxHeartbeats 1400000 in
private theorem J_comm (n : ℕ) (D : Set ℝ) (u v : ℕ → ℝ) : J n D u v = J n D v u := by
  simp only [J, mul_comm (poly n u _) (poly n v _)]

set_option maxHeartbeats 1400000 in
private theorem J_add_left (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v w : ℕ → ℝ) :
    J n D (u+v) w = J n D u w + J n D v w := by
  rw [J_comm n D (u+v), J_add_right n D hD, J_comm n D w u, J_comm n D w v]

set_option maxHeartbeats 1400000 in
private theorem square_integral (n : ℕ) (u : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖poly n u t‖^2) = ∑ m ∈ range (n+1), |u m|^2 := by
  have eq (m : ℕ) (t : ℝ) : phase ((m:ℝ)*t) = mode (m:ℤ) t := by
    unfold phase mode frequency
    congr 1
    push_cast
    ring
  simpa only [poly, eq, Complex.norm_real, Real.norm_eq_abs] using
    (parseval_real (n+1) (fun m => (u m : ℂ)))

set_option maxHeartbeats 1400000 in
private theorem J_norm_le (n : ℕ) (D : Set ℝ) (hD : MeasurableSet D) (u v : ℕ → ℝ)
    (a : ℝ) (ha : 0 < a) :
    ‖J n D u v‖ ≤ (a*(∑ m ∈ range (n+1), |u m|^2)+a⁻¹*(∑ m ∈ range (n+1), |v m|^2))/2 := by
  let major (t : ℝ) := (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)/2
  have hmajor : Continuous major := by
    unfold major
    exact ((continuous_const.mul ((poly_continuous n u).norm.pow 2)).add
      (continuous_const.mul ((poly_continuous n v).norm.pow 2))).div_const _
  have hpoint (t : ℝ) : ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ ≤ major t := by
    by_cases ht : t∈D
    · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, phase_norm, mul_one]
      unfold major
      have hs := sq_nonneg (a*‖poly n u t‖-‖poly n v t‖)
      have hh : 2*(‖poly n u t‖*‖poly n v t‖)*a ≤
          (a*‖poly n u t‖^2+a⁻¹*‖poly n v t‖^2)*a := by
        have hcancel : a⁻¹*‖poly n v t‖^2*a = ‖poly n v t‖^2 := by
          calc
            _ = (a⁻¹*a)*‖poly n v t‖^2 := by ring
            _ = _ := by rw [inv_mul_cancel₀ ha.ne', one_mul]
        rw [add_mul, hcancel]
        nlinarith only [hs]
      have hc := le_of_mul_le_mul_right hh ha
      linarith only [hc]
    · rw [Set.indicator_of_notMem ht, norm_zero]
      dsimp [major]
      positivity
  calc
    _ ≤ ∫ t in (0 : ℝ)..1,
        ‖D.indicator (fun x => poly n u x * poly n v x * phase (-(n:ℝ)*x)) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, major t :=
      intervalIntegral.integral_mono_on zero_le_one (J_integrable n D hD u v).norm
        (hmajor.intervalIntegrable _ _) (fun t _ => hpoint t)
    _ = _ := by
      unfold major
      have c1 : Continuous (fun t => a*‖poly n u t‖^2) :=
        continuous_const.mul ((poly_continuous n u).norm.pow 2)
      have c2 : Continuous (fun t => a⁻¹*‖poly n v t‖^2) :=
        continuous_const.mul ((poly_continuous n v).norm.pow 2)
      have h1 := c1.intervalIntegrable (μ := volume) (0:ℝ) 1
      have h2 := c2.intervalIntegrable (μ := volume) (0:ℝ) 1
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, square_integral, square_integral]

set_option maxHeartbeats 1400000 in
private theorem sum_sq_full {n : ℕ} {C : ℝ} (v : ℕ → ℝ) (hv : ∀ m ≤ n, |v m| ≤ C) :
    (∑ m ∈ range (n+1), |v m|^2) ≤ ((n:ℝ)+1)*C^2 := by
  calc
    _ ≤ ∑ _m ∈ range (n+1), C^2 := sum_le_sum fun m hm =>
      pow_le_pow_left₀ (abs_nonneg _) (hv m (Nat.lt_succ_iff.mp (mem_range.mp hm))) 2
    _ = _ := by simp

set_option maxHeartbeats 1400000 in
private theorem sum_sq_trim {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
    (∑ m ∈ range (n+1), |trim n u m|^2) ≤ ((n:ℝ)+1)*C^2 := by
  refine sum_sq_full _ fun m hm => ?_
  have hc := (abs_nonneg _).trans (hu m hm)
  unfold trim
  split <;> simp [hu m hm, hc]

set_option maxHeartbeats 1400000 in
private theorem sum_sq_edge {n : ℕ} {C : ℝ} (u : ℕ → ℝ) (hu : ∀ m ≤ n, |u m| ≤ C) :
    (∑ m ∈ range (n+1), |edge n u m|^2) ≤ 2*((F n (63/64):ℝ)+1)*C^2 := by
  let E := F n (63/64)
  let boundary := Icc 0 E ∪ Icc (n-E) n
  have hc : 0 ≤ C := (abs_nonneg _).trans (hu 0 (Nat.zero_le n))
  have hsub : ((range (n+1)).filter (fun m => m ∉ Ioo E (n-E))) ⊆ boundary := by
    intro m hm
    obtain ⟨hb, hs⟩ := mem_filter.mp hm
    simp only [mem_range, mem_Ioo, not_and_or, not_lt] at hb hs
    rcases hs with hs | hs
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.zero_le _, hs⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨hs, by omega⟩)
  have hcard : boundary.card ≤ 2*(E+1) := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  calc
    _ = ∑ m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), |u m|^2 := by
      rw [sum_filter]
      refine sum_congr rfl fun m _ => ?_
      change |(if m∈Ioo E (n-E) then 0 else u m)|^2 = _
      by_cases hm : m∈Ioo E (n-E) <;> simp [hm]
    _ ≤ ∑ _m ∈ (range (n+1)).filter (fun m => m ∉ Ioo E (n-E)), C^2 := by
      exact sum_le_sum fun m hm => pow_le_pow_left₀ (abs_nonneg _) (hu m (by have := mem_range.mp (mem_filter.mp hm).1; omega)) 2
    _ ≤ ∑ _m ∈ boundary, C^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

set_option maxHeartbeats 1400000 in
private theorem trim_add_edge (n : ℕ) (u : ℕ → ℝ) : trim n u + edge n u = u := by
  ext m
  simp only [Pi.add_apply, trim, edge]
  by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64)) <;> simp [hm]

set_option maxHeartbeats 1400000 in
private theorem trim_poly (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    poly n (trim n u) t = ∑ m ∈ Ioo (F n (63/64)) (n-F n (63/64)), (u m:ℂ)*phase ((m:ℝ)*t) := by
  have hset : (range (n+1)).filter (fun m => m∈Ioo (F n (63/64)) (n-F n (63/64))) =
      Ioo (F n (63/64)) (n-F n (63/64)) := by
    ext m
    simp only [mem_filter, mem_range, mem_Ioo]
    omega
  unfold poly
  rw [← hset, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : m∈Ioo (F n (63/64)) (n-F n (63/64))
  · simp only [trim, ite_eq_left hm]
  · simp only [trim, ite_eq_right hm, Complex.ofReal_zero, zero_mul]

set_option maxHeartbeats 1400000 in
private theorem weight_low_high (n l r k m : ℕ) (hkn : k ≤ n) :
    weight n l r 0 n m = weight n l r 0 k m + weight n l r k n m := by
  unfold weight
  simp only [sum_filter, ← sum_add_distrib, max_eq_left (Nat.zero_le (F n (1/16))), max_lt_iff]
  apply sum_congr rfl
  intro a ha
  by_cases h : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ n
  · by_cases hk : m/a ≤ k
    · have hlow : l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k := by omega
      have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
      simp only [if_pos h, if_pos hlow, if_neg hhi, add_zero]
    · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
      have hhi : l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n := by omega
      simp only [if_pos h, if_neg hlow, if_pos hhi, zero_add]
  · have hlow : ¬(l < a ∧ a ≤ r ∧ F n (1/16) < m/a ∧ m/a ≤ k) := by omega
    have hhi : ¬(l < a ∧ a ≤ r ∧ (F n (1/16) < m/a ∧ k < m/a) ∧ m/a ≤ n) := by omega
    simp only [if_neg h, if_neg hlow, if_neg hhi, add_zero]

set_option maxHeartbeats 1400000 in
private theorem trim_add (n : ℕ) (u v : ℕ → ℝ) : trim n (u+v) = trim n u + trim n v := by
  ext m
  by_cases hm : m ∈ Ioo (F n (63/64)) (n-F n (63/64))
  · simp only [trim, Pi.add_apply, ite_eq_left hm]
  · simp only [trim, Pi.add_apply, ite_eq_right hm, zero_add]

set_option maxHeartbeats 1400000 in
private theorem F_le (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : x ≤ 1) : F n x ≤ n := by
  have hnr : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hb : (n:ℝ)^x ≤ (n:ℝ) := (Real.rpow_le_rpow_of_exponent_le hnr hx).trans_eq (Real.rpow_one _)
  exact Nat.floor_le_of_le hb

set_option maxHeartbeats 1400000 in
private theorem pair_edge_bound (n : ℕ) (hn : 1 ≤ n) (D : Set ℝ) (hD : MeasurableSet D)
    (u v : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ))
    (hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ)) :
    ‖J n D (edge n u) v‖ ≤ 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  let A : ℝ := (n:ℝ)^(1/128:ℝ)
  let B : ℝ := C*(n:ℝ)^(1/1024:ℝ)
  let E := F n (63/64)
  have ha : 0 < A := Real.rpow_pos_of_pos hn0 _
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hE : (E:ℝ)+1 ≤ 2*(n:ℝ)^(63/64:ℝ) := by
    have hf : (E:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Nat.floor_le (by positivity)
    have hg : (1:ℝ) ≤ (n:ℝ)^(63/64:ℝ) := Real.one_le_rpow hnr (by norm_num)
    linarith
  have hN : (n:ℝ)+1 ≤ 2*(n:ℝ) := by linarith
  have hpow : (n:ℝ)^(127/128:ℝ)*((n:ℝ)^(1/1024:ℝ))^(2:ℕ) = (n:ℝ)^(1-3/512:ℝ) := by
    rw [pow_two, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
    norm_num
  have hAE : A*(n:ℝ)^(63/64:ℝ) = (n:ℝ)^(127/128:ℝ) := by
    dsimp [A]
    rw [← Real.rpow_add hn0]
    norm_num
  have hAN : A⁻¹*(n:ℝ) = (n:ℝ)^(127/128:ℝ) := by
    dsimp [A]
    calc
      _ = (n:ℝ)^(-(1/128):ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_neg hn0.le, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
  refine (J_norm_le n D hD (edge n u) v A ha).trans ?_
  calc
    _ ≤ (A*(2*((E:ℝ)+1)*B^2)+A⁻¹*(((n:ℝ)+1)*B^2))/2 := by
      gcongr
      · exact sum_sq_edge u hu
      · exact sum_sq_full v hv
    _ ≤ (A*(2*(2*(n:ℝ)^(63/64:ℝ))*B^2)+A⁻¹*((2*(n:ℝ))*B^2))/2 := by gcongr
    _ = 3*C^2*(n:ℝ)^(1-3/512:ℝ) := by
      calc
        _ = (2*(A*(n:ℝ)^(63/64:ℝ))+A⁻¹*(n:ℝ))*B^2 := by ring
        _ = _ := by
          rw [hAE, hAN]
          dsimp [B]
          linear_combination 3*C^(2:ℕ)*hpow

set_option maxHeartbeats 1400000 in
private theorem trim_error (l₁ r₁ l₃ r₃ : ℕ → ℕ) (D : ℕ → Set ℝ)
    (hD : ∀ n, MeasurableSet (D n)) (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
    ‖J n (D n) (weight n (l₁ n) (r₁ n) 0 n) (weight n (l₃ n) (r₃ n) 0 n) -
      J n (D n) (trim n (weight n (l₁ n) (r₁ n) 0 n))
        (trim n (weight n (l₃ n) (r₃ n) 0 n))‖ ≤ e*(n:ℝ) := by
  obtain ⟨C, hC, hW⟩ := eventually_weight_bound
  have hs : Tendsto (fun n : ℕ => 6*C^2*(n:ℝ)^(-(3/512):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/512)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6*C^2)
  filter_upwards [eventually_ge_atTop 1, hW, hs.eventually_le_const he] with n hn hW hs
  let u := weight n (l₁ n) (r₁ n) 0 n
  let v := weight n (l₃ n) (r₃ n) 0 n
  let d := D n
  have hu : ∀ m ≤ n, |u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
  have hv : ∀ m ≤ n, |v m| ≤ C*(n:ℝ)^(1/1024:ℝ) := fun m hm => hW _ _ _ _ m hm
  have hu' : ∀ m ≤ n, |trim n u m| ≤ C*(n:ℝ)^(1/1024:ℝ) := by
    intro m hm
    by_cases hc : m∈Ioo (F n (63/64)) (n-F n (63/64))
    · simpa only [trim, ite_eq_left hc] using hu m hm
    · simp only [trim, ite_eq_right hc, abs_zero]
      positivity
  have hdecomp : J n d u v - J n d (trim n u) (trim n v) =
      J n d (edge n u) v + J n d (trim n u) (edge n v) := by
    calc
      J n d u v - J n d (trim n u) (trim n v) =
          (J n d (trim n u) v + J n d (edge n u) v) - J n d (trim n u) (trim n v) := by
        rw [← J_add_left n d (hD n), trim_add_edge]
      _ = _ := by
        have heq : J n d (trim n u) v =
            J n d (trim n u) (trim n v) + J n d (trim n u) (edge n v) := by
          rw [← J_add_right n d (hD n), trim_add_edge]
        rw [heq]
        ring
  have hr : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  change ‖J n d u v - J n d (trim n u) (trim n v)‖ ≤ _
  rw [hdecomp]
  calc
    _ ≤ ‖J n d (edge n u) v‖ + ‖J n d (trim n u) (edge n v)‖ := norm_add_le _ _
    _ ≤ (3*C^2*(n:ℝ)^(1-3/512:ℝ))+(3*C^2*(n:ℝ)^(1-3/512:ℝ)) := by
      rw [J_comm n d (trim n u)]
      exact add_le_add (pair_edge_bound n hn d (hD n) u v C hC.le hu hv)
        (pair_edge_bound n hn d (hD n) v (trim n u) C hC.le hv hu')
    _ = (6*C^2*(n:ℝ)^(-(3/512):ℝ))*(n:ℝ) := by
      rw [show (1-3/512:ℝ) = -(3/512)+1 by norm_num, Real.rpow_add hr, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

private def rawWeight (n l r m : ℕ) : ℝ := ∑ a ∈ m.divisors with l < a ∧ a ≤ r ∧ F n (1/16) < m / a,
  (∑ d ∈ a.divisors with F n (1/16) < d, ((ArithmeticFunction.moebius d : ℤ):ℝ)) *
    ArithmeticFunction.vonMangoldt (m/a)

set_option maxHeartbeats 1400000 in
private theorem rawWeight_eq (n l r m : ℕ) (hm : m ≤ n) : rawWeight n l r m = weight n l r 0 n m := by
  have hq (a : ℕ) : m/a ≤ n := (Nat.div_le_self m a).trans hm
  simp only [rawWeight, weight, max_eq_left (Nat.zero_le (F n (1/16))), hq, and_true]

set_option maxHeartbeats 1400000 in
private theorem rawJ_eq (n l r L R : ℕ) (D : Set ℝ) :
    J n D (rawWeight n l r) (rawWeight n L R) = J n D (weight n l r 0 n) (weight n L R 0 n) := by
  have hpoly (l r : ℕ) (t : ℝ) : poly n (rawWeight n l r) t = poly n (weight n l r 0 n) t := by
    unfold poly
    apply sum_congr rfl
    intro m hm
    rw [rawWeight_eq n l r m (Nat.lt_succ_iff.mp (mem_range.mp hm))]
  simp only [J, hpoly]

set_option maxHeartbeats 1400000 in
private theorem J_trim_split (n l r L R k : ℕ) (hk : k ≤ n) (D : Set ℝ) (hD : MeasurableSet D) :
    J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 n)) =
      J n D (trim n (weight n l r 0 n)) (trim n (weight n L R 0 k)) +
        J n D (trim n (weight n l r 0 n)) (trim n (weight n L R k n)) := by
  rw [← J_add_right n D hD, ← trim_add]
  congr 2
  ext m
  exact weight_low_high n L R k m hk

private def shortCoefficient (n : ℕ) := restrictedCoefficient n (fun v => v ≤ maximumStep n)

set_option maxHeartbeats 1400000 in
private theorem right_weight_bound (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    |shortCoefficient n m| ≤ (m.divisors.card : ℝ)^2 * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  unfold shortCoefficient restrictedCoefficient
  rw [← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ m.divisors.filter (fun a => cutoffB n < a ∧ a ≤ upper n ∧ cutoffU n < m/a),
          (m.divisors.card : ℝ) * Real.log n := by
      apply sum_le_sum
      intro a ha
      have ha' := (mem_filter.mp ha).1
      have hm₀ : 0 < m := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha')
      have haq : 0 < m/a :=
        Nat.div_pos (Nat.le_of_dvd hm₀ (Nat.dvd_of_mem_divisors ha')) (Nat.pos_of_mem_divisors ha')
      have hright : ‖middleWeight n (m/a)‖ ≤ Real.log n := by
        unfold middleWeight
        split
        · rw [Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast haq)
            (by exact_mod_cast (Nat.div_le_self m a).trans hm))
        · simpa using hlog
      have hμ {S : Finset ℕ} (hS : S ⊆ a.divisors) :
          ‖-(∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ))‖ ≤ (m.divisors.card : ℝ) := by
        rw [norm_neg]
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ d ∈ S, (1 : ℝ) := by
            refine sum_le_sum fun d _ => ?_
            rw [Real.norm_eq_abs]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_le_card (hS.trans (Nat.divisors_subset_of_dvd hm₀.ne' (Nat.dvd_of_mem_divisors ha')))
      rw [norm_mul]
      have hfilter := @Finset.filter_subset ℕ
        (fun d => d ≤ cutoffU n ∧ d*(m/a) ≤ maximumStep n)
        (fun d => @instDecidableAnd _ _ (Nat.decLe d (cutoffU n))
          (Classical.propDecidable (d*(m/a) ≤ maximumStep n))) a.divisors
      exact mul_le_mul (hμ hfilter) hright (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ ∑ _a ∈ m.divisors, (m.divisors.card : ℝ)*Real.log n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => mul_nonneg (by positivity) hlog)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 1400000 in
private theorem short_coefficient_exact (n : ℕ) (hn : 1 ≤ n) (m : ℕ) : shortCoefficient n m =
    ∑ a ∈ m.divisors with F n (1/3) < a ∧ a ≤ F n (2/3) ∧
      F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧ (m / a).Prime ∧ ¬(m / a ∣ n) ∧
      (F n (111/256) < m / a ∧ m / a ≤ F n (1/2)),
      (-(∑ d ∈ a.divisors with d ≤ F n (1/16) ∧ d*(m/a) ≤ F n (1/16)*F n (111/256),
        (ArithmeticFunction.moebius d : ℝ))) * ArithmeticFunction.vonMangoldt (m / a) := by
  have hK : F n (1/2) ≤ F n (33/64) := by
    apply Nat.floor_mono
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  unfold shortCoefficient restrictedCoefficient
  simp only [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have hgate :
      (F n (1/3) < a ∧ a ≤ F n (2/3) ∧ F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧
        (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ m / a ≤ F n (1/2))) ↔
      ((cutoffB n < a ∧ a ≤ upper n ∧ cutoffU n < m / a) ∧
        cofactorCap n < m / a ∧ m / a ≤ root n ∧ (m / a).Prime ∧ ¬(m / a ∣ n)) := by
    change (F n (1/3) < a ∧ a ≤ F n (2/3) ∧ F n (1/16) < m / a ∧ m / a ≤ F n (33/64) ∧
        (m / a).Prime ∧ ¬(m / a ∣ n) ∧ (F n (111/256) < m / a ∧ m / a ≤ F n (1/2))) ↔
      ((F n (1/3) < a ∧ a ≤ F n (2/3) ∧ F n (1/16) < m / a) ∧
        F n (111/256) < m / a ∧ m / a ≤ F n (1/2) ∧ (m / a).Prime ∧ ¬(m / a ∣ n))
    constructor
    · rintro ⟨ha,ha',hu,_,hp,hd,hl,hh⟩
      exact ⟨⟨ha,ha',hu⟩,hl,hh,hp,hd⟩
    · rintro ⟨⟨ha,ha',hu⟩,hl,hh,hp,hd⟩
      exact ⟨ha,ha',hu,hh.trans hK,hp,hd,hl,hh⟩
  simp only [middleWeight,hgate,← ite_and,mul_ite,mul_zero]
  rfl

private def leftWeight (n : ℕ) := weight n (F n (1/16)) (F n (1/4)) 0 n

set_option maxHeartbeats 1400000 in
private theorem mixedIntegral_eq (n : ℕ) :
    mixedIntegral n (shortCoefficient n) =
      J n (wide n)ᶜ (leftWeight n) (shortCoefficient n) := by
  have hl (m : ℕ) (hm : m ≤ n) : lowCoefficients n m = (leftWeight n m : ℂ) := by
    have hb (a : ℕ) : m/a ≤ n := (Nat.div_le_self m a).trans hm
    simp only [lowCoefficients, DyadicMixedB4LowBand.lowBandCoefficient,
      DyadicMixedB4LowBand.lowMoebiusWeight, leftWeight, weight, cutoffU, lowCut, F,
      max_eq_left (Nat.zero_le _), hb, and_true]
    rfl
  have hp (t : ℝ) : plainPolynomial n (lowCoefficients n) t = poly n (leftWeight n) t := by
    unfold plainPolynomial poly phase DyadicMixedB4Geometric.phase
    exact sum_congr rfl fun m hm => congrArg (fun z : ℂ => z * Complex.exp
      ((↑(2 * Real.pi * ((m : ℝ) * t)) : ℂ) * Complex.I)) (hl m (Nat.lt_succ_iff.mp (mem_range.mp hm)))
  unfold mixedIntegral secondPolynomialIntegral J
  simp only [hp]
  rfl

set_option maxHeartbeats 1400000 in
private theorem trim_specialized (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ‖J n (wide n)ᶜ (leftWeight n) (shortCoefficient n) -
      J n (wide n)ᶜ (trim n (leftWeight n)) (trim n (shortCoefficient n))‖ ≤ ε*(n : ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := divisor_envelope_at 4096 (by decide)
  have hlog : ∀ᶠ n : ℕ in atTop, ‖Real.log (n : ℝ) ^ (1 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1/2048:ℝ)‖ :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ) < 1/2048)).bound
        (by norm_num : (0:ℝ)<1))
  let C' := C^2
  have hC' : 0 ≤ C' := by positivity
  have hs : Tendsto (fun n : ℕ => 6*C'^2*(n:ℝ)^(-(3/512):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/512)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (6*C'^2)
  filter_upwards [eventually_ge_atTop 1, hlog, hs.eventually_le_const hε] with n hn hlog hs
  have hn₀ : 0 < n := by omega
  have hr : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hlog₀ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg hlog₀,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hlog
  have hbudget (m : ℕ) (hm : m ≤ n) : (m.divisors.card : ℝ)^2 * Real.log n ≤ C'*(n:ℝ)^(1/1024:ℝ) := by
    calc
      _ ≤ (C*(n:ℝ)^(1/4096:ℝ))^2 * (n:ℝ)^(1/2048:ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv n m hm) 2) hlog hlog₀ (by positivity)
      _ = _ := by
        rw [mul_pow, pow_two ((n:ℝ)^(1/4096:ℝ)), ← Real.rpow_add hr, mul_assoc, ← Real.rpow_add hr]
        norm_num [C']
  let u := leftWeight n
  let v := shortCoefficient n
  let D := (wide n)ᶜ
  have hD : MeasurableSet D := (wide_measurable n).compl
  have hu : ∀ m ≤ n, |u m| ≤ C'*(n:ℝ)^(1/1024:ℝ) :=
    fun m hm => (weight_bound n _ _ _ _ m hm hn₀).trans (hbudget m hm)
  have hv : ∀ m ≤ n, |v m| ≤ C'*(n:ℝ)^(1/1024:ℝ) :=
    fun m hm => (right_weight_bound n m hn₀ hm).trans (hbudget m hm)
  have hu' : ∀ m ≤ n, |trim n u m| ≤ C'*(n:ℝ)^(1/1024:ℝ) := by
    intro m hm
    by_cases hc : m ∈ Ioo (F n (63/64)) (n-F n (63/64))
    · simpa only [trim, ite_eq_left hc] using hu m hm
    · simp only [trim, ite_eq_right hc, abs_zero]; positivity
  have hdecomp : J n D u v - J n D (trim n u) (trim n v) =
      J n D (edge n u) v + J n D (trim n u) (edge n v) := by
    have ht : J n D (trim n u) v = J n D (trim n u) (trim n v) + J n D (trim n u) (edge n v) := by
      rw [← J_add_right n D hD, trim_add_edge]
    have hu' : J n D u v = J n D (trim n u) v + J n D (edge n u) v := by
      rw [← J_add_left n D hD, trim_add_edge]
    rw [hu', ht]
    ring
  change ‖J n D u v - J n D (trim n u) (trim n v)‖ ≤ _
  rw [hdecomp]
  calc
    _ ≤ ‖J n D (edge n u) v‖ + ‖J n D (trim n u) (edge n v)‖ := norm_add_le _ _
    _ ≤ 3*C'^2*(n:ℝ)^(1-3/512:ℝ)+3*C'^2*(n:ℝ)^(1-3/512:ℝ) := by
      rw [J_comm n D (trim n u)]
      exact add_le_add (pair_edge_bound n hn D hD u v C' hC' hu hv)
        (pair_edge_bound n hn D hD v (trim n u) C' hC' hv hu')
    _ = (6*C'^2*(n:ℝ)^(-(3/512):ℝ))*(n:ℝ) := by
      rw [show (1-3/512:ℝ) = -(3/512)+1 by norm_num, Real.rpow_add hr, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hr.le

set_option maxHeartbeats 1400000 in
private theorem frozen_short : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ x5.divisors with x2 x4 (1 / 16 : ℝ) < x6 ∧ x6 ≤ x2 x4 (1 / 4 : ℝ) ∧ Max.max (x2 x4 (1 / 16 : ℝ)) (0 : ℕ) < x5 / x6 ∧ x5 / x6 ≤ x4, (∑ x7 ∈ x6.divisors with x2 x4 (1 / 16 : ℝ) < x7, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x7) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x5 / x6); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x5 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x5 (2 / 3 : ℝ) ∧ x2 x5 (1 / 16 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (33 / 64 : ℝ) ∧ Nat.Prime (x6 / x7) ∧ ¬x6 / x7 ∣ x5 ∧ x2 x5 (111 / 256 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (1 / 2 : ℝ), (-∑ x8 ∈ x7.divisors with x8 ≤ x2 x5 (1 / 16 : ℝ) ∧ x8 * (x6 / x7) ≤ x2 x5 (1 / 16 : ℝ) * x2 x5 (111 / 256 : ℝ), (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.Ioo (x2 x6 (63 / 64 : ℝ)) (x6 - x2 x6 (63 / 64 : ℝ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x6 x10 (x4 x10) x14 * x6 x10 (x5 x10) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := by
  dsimp only
  intro ε hε
  obtain ⟨N,hN⟩ := short_steps_saving (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (trim_specialized (ε/2) (by positivity))
  refine ⟨max 1 (max N M), fun n hn he => ?_⟩
  have hN₁ := hN n (by omega) he
  change ‖stepIntegral n (fun v => v ≤ maximumStep n)‖ ≤ _ at hN₁
  rw [← restricted_mixed_eq n (by omega)] at hN₁
  change ‖mixedIntegral n (shortCoefficient n)‖ ≤ _ at hN₁
  rw [mixedIntegral_eq] at hN₁
  have hM₁ := hM n (by omega)
  let untrimmed := J n (wide n)ᶜ (leftWeight n) (shortCoefficient n)
  let trimmed := J n (wide n)ᶜ (trim n (leftWeight n)) (trim n (shortCoefficient n))
  have hbnd : ‖trimmed‖ ≤ ε*(n:ℝ) := by
    have htri : ‖trimmed‖ ≤ ‖untrimmed-trimmed‖+‖untrimmed‖ := by
      rw [norm_sub_rev untrimmed trimmed]
      simpa only [sub_add_cancel] using norm_add_le (trimmed-untrimmed) untrimmed
    exact htri.trans (by linarith only [hM₁,hN₁])
  have hre := (Complex.abs_re_le_norm trimmed).trans hbnd
  change @LE.le ℝ Real.instLE |trimmed.re| (ε*(n:ℝ)) at hre
  simp only [trimmed,J,leftWeight,trim_poly,short_coefficient_exact n (by omega),wide,weight,F,phase] at hre
  first
  | exact hre
  | convert hre using 1 <;> congr!

end

end B13MiddleShortFinal

set_option maxHeartbeats 1500000 in
theorem Conjectures.Cuts.Task4719470d11b6443738146164 : (have x1 : ℝ → ℂ := fun (x1 : ℝ) => Complex.exp ((↑((2 : ℝ) * Real.pi * x1) : ℂ) * Complex.I); have x2 : ℕ → ℝ → ℕ := fun (x2 : ℕ) (x3 : ℝ) => ⌊(↑x2 : ℝ) ^ x3⌋₊; have x3 : ℕ → Set ℝ := fun (x3 : ℕ) => {x4 : ℝ | ∃ (x5 : ℕ) (x6 : ℕ), (1 : ℕ) ≤ x5 ∧ x5 ≤ x2 x3 (1 / 3 : ℝ) ∧ x6 ≤ x5 ∧ x6.Coprime x5 ∧ |x4 - (↑x6 : ℝ) / (↑x5 : ℝ)| ≤ (↑((256 : ℕ) * x2 x3 (1 / 3 : ℝ) * Nat.log (2 : ℕ) (x3 + (2 : ℕ)) ^ (2 : ℕ)) : ℝ) / ((↑x5 : ℝ) * (↑x3 : ℝ))}; have x4 : ℕ → ℕ → ℝ := fun (x4 x5 : ℕ) => ∑ x6 ∈ x5.divisors with x2 x4 (1 / 16 : ℝ) < x6 ∧ x6 ≤ x2 x4 (1 / 4 : ℝ) ∧ Max.max (x2 x4 (1 / 16 : ℝ)) (0 : ℕ) < x5 / x6 ∧ x5 / x6 ≤ x4, (∑ x7 ∈ x6.divisors with x2 x4 (1 / 16 : ℝ) < x7, (↑((ArithmeticFunction.moebius : ℕ → ℤ) x7) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x5 / x6); have x5 : ℕ → ℕ → ℝ := fun (x5 x6 : ℕ) => ∑ x7 ∈ x6.divisors with x2 x5 (1 / 3 : ℝ) < x7 ∧ x7 ≤ x2 x5 (2 / 3 : ℝ) ∧ x2 x5 (1 / 16 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (33 / 64 : ℝ) ∧ Nat.Prime (x6 / x7) ∧ ¬x6 / x7 ∣ x5 ∧ x2 x5 (111 / 256 : ℝ) < x6 / x7 ∧ x6 / x7 ≤ x2 x5 (1 / 2 : ℝ), (-∑ x8 ∈ x7.divisors with x8 ≤ x2 x5 (1 / 16 : ℝ) ∧ x8 * (x6 / x7) ≤ x2 x5 (1 / 16 : ℝ) * x2 x5 (111 / 256 : ℝ), (↑((ArithmeticFunction.moebius : ℕ → ℤ) x8) : ℝ)) * (ArithmeticFunction.vonMangoldt : ℕ → ℝ) (x6 / x7); have x6 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x6 : ℕ) (x7 : ℕ → ℝ) (x8 : ℝ) => ∑ x9 ∈ Finset.Ioo (x2 x6 (63 / 64 : ℝ)) (x6 - x2 x6 (63 / 64 : ℝ)), (↑(x7 x9) : ℂ) * x1 ((↑x9 : ℝ) * x8); ∀ (x7 : ℝ), (0 : ℝ) < x7 → ∃ (x9 : ℕ), ∀ (x10 : ℕ), x9 ≤ x10 → Even x10 → |(∫ (x13 : ℝ) in (0 : ℝ)..(1 : ℝ), (x3 x10)ᶜ.indicator (fun (x14 : ℝ) => x6 x10 (x4 x10) x14 * x6 x10 (x5 x10) x14 * x1 (-(↑x10 : ℝ) * x14)) x13).re| ≤ x7 * (↑x10 : ℝ)) := B13MiddleShortFinal.frozen_short
