import GBLinnikBudget

open Finset MeasureTheory
namespace GBLinnikMinor
open GBLinnikCircle GBLinnikFourier GBLinnikSlabs GBLinnikBudget GBLinnikWeights

noncomputable def fejer (z : ℂ) : ℂ := (z + z^2 + z^4) / 3

theorem fejer_disk_of_unit {z : ℂ} (hz : ‖z‖ = 1) : ‖fejer z - (1/5:ℂ)‖ ≤ (4/5:ℝ) := by
  have hn : z.re^2 + z.im^2 = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz] at h
    simpa only [Complex.normSq_apply, pow_two, one_mul] using h
  have hx : z.re ≤ 1 := by
    have h := Complex.abs_re_le_norm z
    rw [hz] at h
    exact (le_abs_self _).trans h
  have hpoly :
      (4/5:ℝ)^2 - ‖fejer z - (1/5:ℂ)‖^2 =
      2/45*(1-z.re)*(24*(1-z.re)*(z.re+5/8)^2+2*(z.re+27/32)^2+103/512) := by
    rw [← Complex.normSq_eq_norm_sq]
    unfold fejer
    simp [Complex.normSq_apply, pow_succ, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.div_re, Complex.div_im]
    linear_combination
      (-z.re^6/9 - z.re^4/3 - 2*z.re^3/9 - 62*z.re^2/45 + 4*z.re/9
        - z.im^6/9 + z.im^4*(1/9-z.re^2/3) +
          z.im^2*(-z.re^4/3-2*z.re^2/9+2*z.re/3+2/15)-1/9) * hn
  have hp : 0 ≤ 2/45*(1-z.re)*(24*(1-z.re)*(z.re+5/8)^2+2*(z.re+27/32)^2+103/512) := by
    have h : 0 ≤ 1-z.re := sub_nonneg.mpr hx
    positivity
  nlinarith [norm_nonneg (fejer z - (1/5:ℂ))]

theorem norm_wave (k : ℤ) (t : ℝ) : ‖wave k t‖ = 1 := by
  unfold wave
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem poly_bound {d : ℕ} (hd : d ≤ 10) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (hdisc : ‖(z - 1/5)/(4/5:ℂ)‖ ≤ 1) :
    ‖shiftedPolynomial d z‖ ≤ ‖z‖^2 := by
  unfold shiftedPolynomial
  rw [norm_mul, norm_pow, norm_pow]
  have hp : ‖(z - 1/5)/(4/5:ℂ)‖^d ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) hdisc
  calc
    _ ≤ ‖z‖^(12-d) * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ ‖z‖^2 := by
      rw [mul_one]
      exact pow_le_pow_of_le_one (norm_nonneg _) hz (by omega)

theorem norm_shift (L : ℕ) (hL : 4 ≤ L) (t : ℝ) : ‖shiftSpectrum L t‖ ≤ 1 := by
  unfold shiftSpectrum GBLinnikCircle.spectrum
  calc
    _ ≤ ∑ i : Fin L, ‖(weight L i : ℂ) * wave (↑(2^(i.val+1):ℕ)) t‖ :=
      norm_sum_le _ _
    _ = 1 := by
      simpa [norm_mul, norm_wave, Complex.norm_real,
        Real.norm_of_nonneg (weight_nonneg L _)] using weight_sum_one L hL


private theorem window_sum (L : ℕ) (hL : 4 ≤ L) (f : ℕ → ℂ) :
    (∑ i ∈ range (L-2), (f i + f (i+1) + f (i+2))/3) =
      ∑ i ∈ range L, (wf L (i+1):ℂ)*f i := by
  have h0 : (∑ i ∈ range (L-2), f i) =
      ∑ i ∈ range L, if i < L-2 then f i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp
    omega
  have h1 : (∑ i ∈ range (L-2), f (i+1)) =
      ∑ i ∈ range L, if 1 ≤ i ∧ i < L-1 then f i else 0 := by
    rw [← sum_filter]
    have he : (range L).filter (fun i => 1 ≤ i ∧ i < L-1) = Ico 1 (L-1) := by
      ext i
      simp
      omega
    rw [he,sum_Ico_eq_sum_range]
    simp [show L-1-1=L-2 by omega,Nat.add_comm]
  have h2 : (∑ i ∈ range (L-2), f (i+2)) =
      ∑ i ∈ range L, if 2 ≤ i then f i else 0 := by
    rw [← sum_filter]
    have he : (range L).filter (fun i => 2 ≤ i) = Ico 2 L := by
      ext i
      simp [and_comm]
    rw [he,sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [← sum_div, sum_add_distrib, sum_add_distrib,h0,h1,h2,← sum_add_distrib,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold wf
  split_ifs <;> push_cast <;> first | omega | ring

private theorem shift_eq_fejer (L : ℕ) (hL : 4 ≤ L) (t : ℝ) :
    shiftSpectrum L t =
      (∑ i ∈ range (L-2), fejer (wave (↑(2^(i+1):ℕ)) t)) / ((L-2:ℕ):ℂ) := by
  let f : ℕ → ℂ := fun i => wave (↑(2^(i+1):ℕ)) t
  have h2 (i : ℕ) : f (i+1) = f i ^ 2 := by
    unfold f
    rw [pow_two,← wave_add]
    congr 1
    push_cast
    rw [show i+1+1 = (i+1)+1 by rfl,pow_succ]
    ring
  have h4 (i : ℕ) : f (i+2) = f i ^ 4 := by
    rw [show i+2 = (i+1)+1 by omega,h2,h2,← pow_mul]
  have hfej (i : ℕ) : fejer (f i) = (f i + f (i+1) + f (i+2))/3 := by
    rw [h2,h4]
    rfl
  change shiftSpectrum L t = (∑ i ∈ range (L-2), fejer (f i)) / ((L-2:ℕ):ℂ)
  simp_rw [hfej]
  rw [window_sum L hL f,sum_div]
  unfold shiftSpectrum GBLinnikCircle.spectrum weight
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((wf L (i+1) / ((L-2:ℕ):ℝ):ℝ):ℂ) * f i) L]
  apply sum_congr rfl
  intro i hi
  try simp [f]
  ring

theorem shift_disk (L : ℕ) (hL : 4 ≤ L) (t : ℝ) :
    ‖(shiftSpectrum L t - 1/5)/(4/5:ℂ)‖ ≤ 1 := by
  rw [shift_eq_fejer L hL t,norm_div]
  have hn : (0:ℝ) < ((L-2:ℕ):ℝ) := by exact_mod_cast (show 0<L-2 by omega)
  have hnc : (((L-2:ℕ):ℂ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hsub :
      (∑ i ∈ range (L-2), fejer (wave (↑(2^(i+1):ℕ)) t))/((L-2:ℕ):ℂ) - 1/5 =
      (∑ i ∈ range (L-2), (fejer (wave (↑(2^(i+1):ℕ)) t)-1/5))/((L-2:ℕ):ℂ) := by
    rw [sum_sub_distrib]
    simp
    field_simp
  rw [hsub,norm_div,Complex.norm_natCast]
  have hb :
      ‖∑ i ∈ range (L-2), (fejer (wave (↑(2^(i+1):ℕ)) t)-1/5)‖ ≤ ((L-2:ℕ):ℝ)*(4/5) := calc
    _ ≤ ∑ i ∈ range (L-2), ‖fejer (wave (↑(2^(i+1):ℕ)) t)-1/5‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range (L-2), (4/5:ℝ) := sum_le_sum (fun i _ => fejer_disk_of_unit (norm_wave _ _))
    _ = _ := by simp
  norm_num [norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4/5)).mpr
  simp only [one_mul]
  exact (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hb)


noncomputable def energy (N : ℕ) (s : Set ℝ) : ℝ :=
  ∫ t in s, ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    ‖shiftSpectrum (slab N) t‖^2 ∂unitMeasure

theorem minor_lower_of_envelope (N d : ℕ) {s : Set ℝ} (hs : MeasurableSet s)
    (H : ℝ) (hbound : ∀ t ∈ s, ‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ ≤
       H * ‖shiftSpectrum (slab N) t‖ ^ 2) :
    -(H * energy N s) ≤ side N d s := by
  let F : ℝ → ℂ := integrand N d
  let A : ℝ → ℝ := fun t => ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    ‖shiftSpectrum (slab N) t‖^2
  have hA : Continuous A := by
    dsimp only [A]
    have hs1 := primeSpectrum_cont N ArithmeticFunction.vonMangoldt
    have hs2 := shiftSpectrum_cont (slab N)
    fun_prop
  have hFi : Integrable F unitMeasure := ((integrand_cont N d).intervalIntegrable 0 1).1
  have hAi : Integrable A unitMeasure := (hA.intervalIntegrable 0 1).1
  have hFi' : Integrable F (unitMeasure.restrict s) := hFi.integrableOn
  have hAi' : Integrable A (unitMeasure.restrict s) := hAi.integrableOn
  have hnorm : ∫ t in s, ‖F t‖ ∂unitMeasure ≤ ∫ t in s, H * A t ∂unitMeasure := by
    apply integral_mono_ae hFi'.norm (hAi'.const_mul H)
    change ∀ᵐ t ∂unitMeasure.restrict s, ‖F t‖ ≤ H * A t
    rw [ae_restrict_iff' hs]
    refine ae_of_all _ (fun t ht => ?_)
    dsimp only [F, integrand, A]
    rw [norm_mul, norm_mul, norm_pow, norm_wave, mul_one]
    calc
      _ ≤ ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
          (H * ‖shiftSpectrum (slab N) t‖^2) :=
          mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
      _ = _ := by ring
  rw [integral_const_mul] at hnorm
  have hnorm2 := norm_integral_le_integral_norm (μ := unitMeasure.restrict s) F
  have h := (Complex.abs_re_le_norm (∫ t in s, F t ∂unitMeasure)).trans
    (hnorm2.trans hnorm)
  exact (abs_le.mp h).1

theorem minor_lower (N d : ℕ) (hL : 4 ≤ slab N) (hd : d ≤ 10)
    {s : Set ℝ} (hs : MeasurableSet s) :
    -energy N s ≤ side N d s := by
  simpa using minor_lower_of_envelope N d hs 1 (fun t _ => by
    simpa using poly_bound hd (norm_shift (slab N) hL t) (shift_disk (slab N) hL t))


noncomputable def excess (N d : ℕ) (H : ℝ) (t : ℝ) : ℝ :=
  max 0 (‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ -
    H * ‖shiftSpectrum (slab N) t‖^2)

noncomputable def excessEnergy (N d : ℕ) (H : ℝ) (s : Set ℝ) : ℝ :=
  ∫ t in s, ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    excess N d H t ∂unitMeasure

theorem minor_lower_with_excess (N d : ℕ) {s : Set ℝ} (H : ℝ) :
    -(H * energy N s + excessEnergy N d H s) ≤ side N d s := by
  let F : ℝ → ℂ := integrand N d
  let A : ℝ → ℝ := fun t => ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    ‖shiftSpectrum (slab N) t‖^2
  let B : ℝ → ℝ := fun t => ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    excess N d H t
  have hs1 := primeSpectrum_cont N ArithmeticFunction.vonMangoldt
  have hs2 := shiftSpectrum_cont (slab N)
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hB : Continuous B := by dsimp only [B,excess,shiftedPolynomial]; fun_prop
  have hFi : Integrable F (unitMeasure.restrict s) :=
    (((integrand_cont N d).intervalIntegrable 0 1).1 : Integrable F unitMeasure).integrableOn
  have hAi : Integrable A (unitMeasure.restrict s) :=
    ((hA.intervalIntegrable 0 1).1 : Integrable A unitMeasure).integrableOn
  have hBi : Integrable B (unitMeasure.restrict s) :=
    ((hB.intervalIntegrable 0 1).1 : Integrable B unitMeasure).integrableOn
  have hnorm : ∫ t in s, ‖F t‖ ∂unitMeasure ≤ ∫ t in s, H*A t+B t ∂unitMeasure := by
    apply integral_mono hFi.norm ((hAi.const_mul H).add hBi)
    intro t
    dsimp only [F, integrand, A, B, excess,Pi.add_apply]
    rw [norm_mul, norm_mul, norm_pow, norm_wave, mul_one]
    have hp :
      ‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ ≤
        H * ‖shiftSpectrum (slab N) t‖^2 +
          max 0 (‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ -
            H * ‖shiftSpectrum (slab N) t‖^2) := by
      linarith [le_max_right (0:ℝ) (‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ -
            H * ‖shiftSpectrum (slab N) t‖^2)]
    calc
      _ ≤ ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 * _ :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  rw [integral_add (hAi.const_mul H) hBi,integral_const_mul] at hnorm
  have hnorm2 := norm_integral_le_integral_norm (μ := unitMeasure.restrict s) F
  have h := (Complex.abs_re_le_norm (∫ t in s, F t ∂unitMeasure)).trans
    (hnorm2.trans hnorm)
  exact (abs_le.mp h).1

/-- Shellwise excess bound for the finite layer-cake decomposition. -/
theorem excess_le_of_shell (N d : ℕ) (t H R K : ℝ)
    (hK : 0 ≤ K)
    (hR : ‖shiftSpectrum (slab N) t‖ ≤ R)
    (hP : ‖shiftedPolynomial d (shiftSpectrum (slab N) t)‖ ≤
      (H+K) * ‖shiftSpectrum (slab N) t‖^2) :
    excess N d H t ≤ R^2 * K := by
  have hR2 : ‖shiftSpectrum (slab N) t‖^2 ≤ R^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hR 2
  unfold excess
  apply max_le (mul_nonneg (by positivity) hK)
  have hmul := mul_le_mul_of_nonneg_right hR2 hK
  linarith


/-- A finite layer-cake inequality: pointwise majorization by a finite sum of indicators
transfers to a sum of exceptional-set measures. `delta` is the successive increase in
the excess envelope; `bad` is the complement of a nested polygon in the application. -/
theorem finite_layer_cake {ι : Type*} (N d : ℕ) (H : ℝ) {s : Set ℝ}
    (layers : Finset ι) (bad : ι → Set ℝ) (delta eps : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hbad : ∀ i ∈ layers, MeasurableSet (bad i))
    (hdelta : ∀ i ∈ layers, 0 ≤ delta i)
    (hsup : ∀ t ∈ s, ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 ≤ B)
    (hcover : ∀ t ∈ s, excess N d H t ≤
      ∑ i ∈ layers, (bad i).indicator (fun _ => delta i) t)
    (hmeasure : ∀ i ∈ layers, ((unitMeasure.restrict s) (bad i)).toReal ≤ eps i)
    (hs : MeasurableSet s) :
    excessEnergy N d H s ≤ B * ∑ i ∈ layers, delta i * eps i := by
  classical
  let μ := unitMeasure.restrict s
  have hmass : IsFiniteMeasure μ := by
    dsimp only [μ, unitMeasure]
    infer_instance
  let I : ι → ℝ → ℝ := fun i t => (bad i).indicator (fun _ => delta i) t
  let F : ℝ → ℝ := fun t => ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 *
    excess N d H t
  have hfc : Continuous F := by
    dsimp only [F, excess, shiftedPolynomial]
    have hs1 := primeSpectrum_cont N ArithmeticFunction.vonMangoldt
    have hs2 := shiftSpectrum_cont (slab N)
    fun_prop
  have hfi : Integrable F μ :=
    ((hfc.intervalIntegrable 0 1).1 : Integrable F unitMeasure).integrableOn
  have hi : ∀ i ∈ layers, Integrable (I i) μ := fun i hi =>
    (integrable_const (delta i)).indicator (hbad i hi)
  have hi0 (i : ι) (hi : i ∈ layers) (t : ℝ) : 0 ≤ I i t := by
    dsimp only [I]
    rw [Set.indicator_apply]
    split_ifs <;> simp [hdelta i hi]
  have hint : (∫ t, F t ∂μ) ≤ ∫ t, B * ∑ i ∈ layers, I i t ∂μ := by
    apply integral_mono_ae hfi ((integrable_finsetSum layers hi).const_mul B)
    change ∀ᵐ t ∂unitMeasure.restrict s, F t ≤ B * ∑ i ∈ layers, I i t
    rw [ae_restrict_iff' hs]
    refine ae_of_all _ (fun t ht => ?_)
    have hx : 0 ≤ excess N d H t := le_max_left _ _
    exact mul_le_mul (hsup t ht) (hcover t ht) hx hB
  rw [integral_const_mul, integral_finsetSum layers hi] at hint
  have he : (∑ i ∈ layers, ∫ t, I i t ∂μ) ≤ ∑ i ∈ layers, delta i * eps i := by
    apply sum_le_sum
    intro i hi'
    dsimp only [I]
    rw [integral_indicator (hbad i hi'),setIntegral_const]
    simp only [smul_eq_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmeasure i hi') (hdelta i hi')
  exact hint.trans (mul_le_mul_of_nonneg_left he hB)


/-- Successive increments of a monotone envelope give the pointwise indicator
majorant, by taking the first layer that contains the point. -/
theorem layer_cake_pointwise {x : ℝ} (bad : ℕ → Set ℝ) (E : ℕ → ℝ) (n : ℕ)
    (hstart : E 0 = 0) (hmono : Monotone E)
    (htop : x ∉ bad n) {bound : ℝ}
    (hshell : ∀ j ≤ n, x ∉ bad j → bound ≤ E j) :
    bound ≤ ∑ i ∈ range n, (bad i).indicator (fun _ => E (i+1)-E i) x := by
  classical
  let hExists : ∃ j : ℕ, x ∉ bad j := ⟨n,htop⟩
  let j := Nat.find hExists
  have hj : j ≤ n := Nat.find_min' hExists htop
  have hgood : x ∉ bad j := Nat.find_spec hExists
  have hprev (i : ℕ) (hi : i<j) : x ∈ bad i := by
    by_contra! hi'
    exact Nat.find_min hExists hi hi'
  have htelescope (k : ℕ) : (∑ i ∈ range k, (E (i+1) - E i)) = E k - E 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih]; ring
  calc
    bound ≤ E j := hshell j hj hgood
    _ = ∑ i ∈ range j, (E (i+1) - E i) := by rw [htelescope,hstart,sub_zero]
    _ = ∑ i ∈ range j, (bad i).indicator (fun _ => E (i+1)-E i) x := by
      apply sum_congr rfl
      intro i hi
      rw [Set.indicator_of_mem (hprev i (mem_range.mp hi))]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hj)
      intro i _ _
      rw [Set.indicator_apply]
      split_ifs <;> simp [sub_nonneg.mpr (hmono (Nat.le_succ _))]


/-- Localized minor-arc bound in the same form as the manuscript: baseline
energy plus a supremum times the Abel sum of exceptional-set masses. -/
theorem minor_lower_from_layers (N d : ℕ) (H : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (n : ℕ) (bad : ℕ → Set ℝ) (E eps : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hstart : E 0 = 0) (hmono : Monotone E)
    (hbad : ∀ i < n, MeasurableSet (bad i))
    (htop : ∀ t ∈ s, t ∉ bad n)
    (hshell : ∀ t ∈ s, ∀ j ≤ n, t ∉ bad j → excess N d H t ≤ E j)
    (hsup : ∀ t ∈ s, ‖primeSpectrum N ArithmeticFunction.vonMangoldt t‖^2 ≤ B)
    (hmeasure : ∀ i < n, ((unitMeasure.restrict s) (bad i)).toReal ≤ eps i) :
    -(H * energy N s + B * ∑ i ∈ range n, (E (i+1)-E i)*eps i) ≤ side N d s := by
  have h₁ := minor_lower_with_excess N d (s := s) H
  have h₂ := finite_layer_cake N d H (s := s) (range n) bad (fun i => E (i+1)-E i) eps hB
    (fun i hi => hbad i (mem_range.mp hi))
    (fun i _ => sub_nonneg.mpr (hmono (Nat.le_succ i))) hsup
    (fun t ht => layer_cake_pointwise bad E n hstart hmono (htop t ht) (hshell t ht))
    (fun i hi => hmeasure i (mem_range.mp hi)) hs
  linarith

end GBLinnikMinor
#print axioms GBLinnikMinor.shift_disk
#print axioms GBLinnikMinor.minor_lower
#print axioms GBLinnikMinor.minor_lower_with_excess
#print axioms GBLinnikMinor.excess_le_of_shell
#print axioms GBLinnikMinor.finite_layer_cake
#print axioms GBLinnikMinor.layer_cake_pointwise
#print axioms GBLinnikMinor.minor_lower_from_layers
