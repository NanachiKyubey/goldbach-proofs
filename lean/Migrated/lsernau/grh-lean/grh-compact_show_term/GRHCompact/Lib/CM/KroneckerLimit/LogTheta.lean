import GRHCompact.Lib.ClassField.Places.UnramifiedCharacters
import GRHCompact.Lib.CM.LocalHeight.IsogenyIntegrality

/-! Known result: Kronecker's first limit formula. It is stated here with the discriminant, as a
real limit from the right for any lattice. Rows are compared with integrals by the mean value
theorem where the known proof shifts contours. Source: C. L. Siegel, Advanced Analytic Number Theory
(1961), I Thm 1; for a proof of this shape, F. Chamizo, A simple evaluation of a theta value, the
Kronecker limit formula and a formula of Ramanujan, Ramanujan J. (2022), Prop. 3.1.

Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
(known result; see Lib.CM.LocalHeight.IntegralParameter).

This file: Kronecker's first limit formula for any lattice, as a one-sided real limit. Teichmüller
roots of unity with their norms are p-adic limits from quadratic integers. Logarithm of theta:
second derivative, integrality of constant and of limit dilation quotients. -/

open Complex Set ComplexConjugate Equiv Function IsLocalRing QuadField ModularForm NumberField
  PadicInt PowerSeries Real intervalIntegral Periodic WithPiTopology

private theorem etaSumAtOne (z : ℂ) (y : 0 < z.im)
    (D : ℕ+ × ℤ → ℝ) (hD : Summable D)
    (R : ∀ m : ℕ+, HasSum (fun x : ℤ ↦ ‖(m : ℕ) * z + x‖ ^ (-(2 * (1 : ℝ))))
      ((∑' b : ℤ, D (m, b)) + √π * Real.Gamma (1 - 1 / 2) / Real.Gamma 1 *
        ((m : ℝ) ^ (1 - 2 * (1 : ℝ)) * z.im ^ (1 - 2 * (1 : ℝ)))))
    (hp : ∀ {k : ℕ}, ‖eta_q k z‖ < 1)
    (hs : Summable (uncurry fun m k : ℕ ↦ eta_q m z ^ k.succ / ofReal m.succ)) : (∑' p, D p) = 2 * π / z.im * (∑' m : ℕ, ∑' k : ℕ, eta_q m z ^ k.succ / ofReal m.succ).re :=
    hD.tsum_prod ▸ (pnatEquivNat.symm.hasSum_iff.1
    (((hasSum_re hs.prod.hasSum).mul_left (2 * π / z.im)).congr_fun fun m ↦ by
    have hz := UpperHalfPlane.coe_mem_integerComplement ⟨m.succ * z, by simpa [-Nat.cast_add]⟩
    have := cot_series_rep' hz ▸ im_tsum (summable_cotTerm hz) ▸
      ((((hasSum_nat_add_iff' 1).2 (R m.succPNat).nat_add_neg).mul_left (-m.succ * z.im)
      ).congr_fun (by simp [Complex.sq_norm, normSq]; grind)).tsum_eq
    have hz0 : z ≠ 0 := by intro he; simp [he] at y
    have hm0 : (↑m + 1 : ℝ) ≠ 0 := by positivity
    have hhalf : (1 : ℝ) - 2⁻¹ = 1 / 2 := by norm_num
    simp [hhalf, Real.Gamma_one_half_eq, Real.Gamma_one, Real.sqrt_mul_self pi_pos.le,
      rpow_neg_one, hz0, hm0, y.ne', ↓pi_mul_cot_pi_q_exp, ← mul_assoc, ← eta_q_eq_cexp, normSq_eq_norm_sq,
      tsum_div_const, geom_series_succ, ↓hp, -ofReal_add] at this ⊢
    norm_num [Real.Gamma_one_half_eq, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      rpow_neg_one, Real.sqrt_mul_self pi_pos.le, abs_of_pos (show (0 : ℝ) < ↑m + 1 by positivity)] at this
    generalize (∑' b : ℤ, D (m.succPNat, b)) = total at this ⊢
    field_simp [hz0, hm0, y.ne'] at this ⊢
    apply mul_left_cancel₀ (mul_ne_zero hm0 (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz0)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm0))))
    rw [Real.sq_sqrt pi_pos.le] at this
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (show (0 : ℝ) ≤ ↑m + 1 by positivity)] at this ⊢
    generalize ‖z‖ = normZ at this ⊢
    generalize (∑' n : ℕ, eta_q m z ^ n).re = series at this ⊢
    linear_combination (norm := skip) this
    ring_nf
    )).tsum_eq

private theorem etaProductFromLog (z : ℂ) (y : 0 < z.im)
    (hp : ∀ {k : ℕ}, ‖eta_q k z‖ < 1)
    (hs : Summable (uncurry fun m k : ℕ ↦ eta_q m z ^ k.succ / ofReal m.succ)) :
    (∏' m : ℕ, (1 - eta_q m z)) =
      Complex.exp (-(∑' m : ℕ, ∑' k : ℕ, eta_q m z ^ k.succ / ofReal m.succ)) := by
  apply (hasProd_of_hasSum_log (one_sub_eta_q_ne_zero · y) ?_).tprod_eq
  refine (hs.tsum_comm ▸ hs.prod_symm.prod.hasSum.neg).congr_fun ?_
  intro m
  simp [(hasSum_taylorSeries_neg_log' (@hp m)).tsum_eq, pow_right_comm]



private theorem kroneckerAuxContinuous {S G : ℝ → ℝ}
    (hSum : ContinuousWithinAt S (Icc 1 2) 1) (hG : ContinuousAt G 1) :
    ContinuousWithinAt (fun s : ℝ ↦ 2 * (S s + (2 * s - 1)⁻¹ +
      (riemannZeta₀ (2 * (s : ℂ))).re + G s * (riemannZeta₀ (2 * (s : ℂ) - 1)).re))
      (Icc 1 2) 1 := by
    have hLinear : Continuous (fun s : ℝ ↦ 2 * s - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hZeta : Continuous (fun z : ℂ ↦ (riemannZeta₀ z).re) :=
      Complex.continuous_re.comp differentiable_riemannZeta₀.continuous
    have hTwice : Continuous (fun s : ℝ ↦ 2 * (s : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    have hShift : Continuous (fun s : ℝ ↦ 2 * (s : ℂ) - 1) :=
      hTwice.sub continuous_const
    have hInv : ContinuousAt (fun s : ℝ ↦ (2 * s - 1)⁻¹) 1 :=
      hLinear.continuousAt.inv₀ (by norm_num)
    exact continuousWithinAt_const.mul (((hSum.add hInv.continuousWithinAt).add
      (hZeta.comp hTwice).continuousWithinAt).add
      (hG.continuousWithinAt.mul (hZeta.comp hShift).continuousWithinAt))


/-- Kronecker's first limit formula: for a lattice of area A and discriminant Δ = g₂³ − 27g₃²,
and k > 0, the function F(s) = (s−1)∑_{l≠0}(|l|²/kA)^{−s} on 1 < s < 2, with F(1) = πk, has
right derivative πk(2γ − log(A/kπ²) − ⅙log|Δ|) at 1.

Known result: Kronecker's first limit formula. -/
lemma kronecker_limit L k (hk : 0 < k) :
    ∃ F, F 1 = π * k ∧ HasDerivWithinAt F (F 1 * (2 * eulerMascheroniConstant -
    (PeriodPair.area L / k / π ^ 2).log - ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖.log / 6)) (Ioi 1) 1 ∧ ∀ s ∈ Ioo
    1 2, HasSum (fun l : L.lattice ↦ (s - 1) * (‖l.1‖ ^ 2 / k / L.area) ^ (-s)) (F s) := by
  obtain ⟨⟨a, ⟨z, y⟩, e, H, ⟨⟩⟩, hT, hZ⟩ := exists_lattice_eq_mul_tau L,
    ZLattice.summable_norm_rpow L.lattice, fun
    s ↦ hasSum_re ∘ hasSum_pnat_iff.2 ∘ (sub_add_cancel ..).substr ∘ @LSeriesHasSum_one (ofReal s)
  simp +contextual [riemannZeta_eq_inv_sub_add, ne_of_gt, ← rpow_neg, comp_def, *, cpow_ofReal,
    normSq, ← e.summable_iff, summable_mul_left_iff, mul_rpow, rpow_eq_zero_iff_of_nonneg] at hZ hT
  let w (p : ℕ+ × ℤ) u := ‖p.1 * z + (ofReal u + p.2)‖
  have hle p u : 0 < w p u := (im_le_norm _).trans_lt' (by simpa)
  have S : Summable fun p ↦ (w p 0 / 2) ^ (-3 : ℝ) := by simpa [w, ↓div_rpow] using ((hT (-3) (by
    grind)).comp_injective ((Nat.cast_injective.comp @PNat.eq).prodMap injective_id)).mul_right _
  let F p s u := (w p u).rpow (-2 * s); let D p s := ∫ u in 0..1, F p s 0 - F p s u
  have hC {p} : Continuous (F p).uncurry := by
    change Continuous (fun x : ℝ × ℝ ↦ (w p x.2).rpow (-2 * x.1))
    exact (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).add
      continuous_const)).norm.rpow (continuous_const.mul continuous_fst)
      (fun x ↦ Or.inl (hle p x.2).ne')
  have hU := tendstoUniformlyOn_tsum_of_cofinite_eventually (f := D) (s := Icc 1 2) ((S.mul_left
    4).mul_right _) ((S.tendsto_cofinite_zero.eventually_lt_const one_pos).mono fun p _ s _ ↦
    norm_integral_le_of_norm_le_const fun u _ ↦ (fun b ↦ le_trans (by
      apply (convex_Ici (w p 0 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le fun _ _ ↦
        (hasDerivAt_rpow_const ?_).hasDerivWithinAt
      intros; grw [norm_eq_abs, abs_mul, abs_rpow_of_nonneg, rpow_le_rpow_of_nonpos,
        rpow_le_rpow_of_exponent_le]; gcongr; repeat grind [rpow_lt_one_iff])
    (mul_le_of_le_one_right (by bound) b)) ((abs_norm_sub_norm_le ..).trans (by simp; grind)))
  have hD s (h := by grind) : Summable (D · s) := ⟨_, hU.tendsto_at h⟩
  let G s := √π * .Gamma (s - 1 / 2) / .Gamma s * z.im ^ (1 - 2 * s); let T s := 2 * (tsum (D · s)
    + (2 * s - 1)⁻¹ + (riemannZeta₀ (2 * s)).re + G s * (riemannZeta₀ (2 * s - 1)).re)
  have hG : HasDerivAt G .. := .mul (.div (.const_mul _ (.comp_sub_const _ _ ((sub_half _).substr
    Real.hasDerivAt_Gamma_one_half))) hasDerivAt_Gamma_one (by simp)) (((hasDerivAt_const_mul
    _).const_sub _).const_rpow y)
  have R s m (h := by grind) (a := (hD s h).prod_factor m) (b := one_half_lt_one.trans_le h.1) := by
    have h := by simpa (disch := positivity) [mul_rpow, -one_div] using (lintegral_norm_add_rpow
      (m * z) (by simpa) b ▸ MeasureTheory.integral_toReal (by fun_prop) (by simp) :)
    exact (a.hasSum.add (h ▸ (MeasureTheory.Integrable.of_integral_ne_zero (h.trans_ne (by
      positivity))).hasSum_intervalIntegral_comp_add_int)).congr_fun (by
      simp_intro +zetaDelta _ [↓integral_sub _ ((hC.uncurry_left _).intervalIntegrable ..)]; rfl)
  obtain E := @tsum_int_eq_zero_add_two_mul_tsum_pnat, pi_pos,
    Real.Gamma_one_half_eq, rpow_neg_one, hG.continuousAt
  have hDContinuous (p : ℕ+ × ℤ) : Continuous (D p) := by
    exact continuous_parametric_intervalIntegral_of_continuous'
      ((hC (p := p)).comp (continuous_fst.prodMk continuous_const) |>.sub (hC (p := p))) 0 1
  have hp {k} : ‖eta_q k z‖ < 1 := by simp [pow_lt_one₀, norm_qParam_lt_one, *]
  have hs : Summable (uncurry fun m k ↦ eta_q m _ ^ Nat.succ k / ofReal m.succ) :=
    .of_norm_bounded ((pnatEquivNat.prodCongr pnatEquivNat).symm.summable_iff.2
    (summable_prod_mul_pow 0 (@hp 0)).norm) (by simp [pow_mul, -Nat.cast_add, field, qParam])
  have hZetaContinuous := differentiable_riemannZeta₀.continuous
  have hEtaProduct := etaProductFromLog z y (@hp) hs
  have hEtaSum := etaSumAtOne z y (D · 1) (hD 1 (by simp))
    (fun m ↦ R 1 m (by simp)) (@hp) hs
  have hSum := (hU.continuousOn (.of_forall (fun t ↦
    (continuous_finsetSum t fun p _ ↦ hDContinuous p).continuousOn))) 1 (by simp)
  have hTCont : ContinuousWithinAt T (Icc 1 2) 1 := kroneckerAuxContinuous hSum hG.continuousAt
  refine ⟨_, ?_, ((((hasDerivWithinAt_iff_tendsto_slope' ?_).2 (tendsto_nhdsWithin_congr
    (fun x (h : x ∈ Ioi (1 : ℝ)) ↦ (slope_sub_smul T (ne_of_lt h)).symm) (continuousWithinAt_Ioi_iff_Ici.2 (by simpa only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (1 : ℝ) < 2)] using hTCont)))).add hG.hasDerivWithinAt).fun_mul ((hasDerivWithinAt_id
    ..).const_rpow (mul_pos hk y))).congr_deriv ?_, ?_⟩
  · simp [G, sub_half, Real.Gamma_one_half_eq, rpow_neg_one, y.ne', Real.sq_sqrt pi_pos.le]
    field_simp
    norm_num [Real.Gamma_one_half_eq, rpow_neg_one, y.ne', Real.mul_self_sqrt pi_pos.le]
  case refine_2 => simp
  case refine_3 =>
    have hg1 : (Complex.Gamma (↑(1 : ℝ))).re = 1 := by simp
    have hhalf : (Complex.Gamma (↑((1 : ℝ) - 1 / 2))).re = √π := by
      change Real.Gamma (1 - 1 / 2) = √π
      rw [sub_half, Real.Gamma_one_half_eq]
    have hrp : (Complex.ofReal z.im ^ (↑(1 - 2 * 1 : ℝ) : ℂ)).re = z.im⁻¹ := by
      change z.im ^ (1 - 2 * 1 : ℝ) = z.im⁻¹
      norm_num [rpow_neg_one]
    have hmul : (⟨(√π).cauchy * (√π).cauchy⟩ : ℝ) = π :=
      Real.mul_self_sqrt pi_pos.le
    have hdiv : (⟨(√π).cauchy * (√π).cauchy * (Real.cauchy 1)⁻¹⟩ : ℝ) = π := by
      change √π * √π * (1 : ℝ)⁻¹ = π
      simpa using Real.mul_self_sqrt pi_pos.le
    simp only [hg1, hhalf, hrp]
    norm_num [T, G, *, riemannZeta₀, riemannZeta_two, Real.log_mul,
      discriminant, ModularForm.eta, ↓g₂_g₃_eq_eisenstein H, qParam, sq, log_div, ne_of_gt]
    simp only [Real.mul_self_sqrt pi_pos.le]
    field_simp [y.ne'] <;> ring_nf <;> rw [Real.sq_sqrt pi_pos.le] <;> ring
  case refine_4 =>
    intro s hS
    apply e.hasSum_iff.1
    specialize hT (-2 * s) (by grind)
    convert! (hT.hasSum.mul_left (s - 1)).mul_right ((k * z.im) ^ s) using 2
    simp [*, mul_pow, div_rpow, mul_rpow, rpow_neg, rpow_mul, le_of_lt, field]
    rw [hT.tsum_prod, E (fun _ ↦ (tsum_comp_neg _).symm.trans (by simp [norm_neg_add])) hT.prod,
      (((hD s).prod.hasSum.add ((hZ (_ - 1) _).mul_left (G s))).congr_fun (by
      simp [(R s _).tsum_eq, field])).tsum_eq, E (by simp_intro _) (hT.prod_factor _)]
    simp [(hZ (2 * s) (by grind)).tsum_eq]; repeat grind [(hD s).tsum_prod, zero_rpow]

variable {p : ℕ} [hp :
  Fact p.Prime] [PadicPlace p] (d) [PrimeSevenModEight d] {p' : ℕ} [Fact p'.Prime]

instance : CharP (ResidueField (valRingCp p)) p :=
  .of_eq_zero hp.1 (residue_eq_iff_valuation_sub_lt_one.2 (by simpa using! norm_p_lt_one (F := ℂ_[p]) (p := p)))

omit [PrimeSevenModEight d] in
lemma map_sqrt_neg_sq : ιₚ (I * √d) ^ 2 = -d := by simpa using congr(ιₚ $(sqrtNegD_sq d))

/-- The closure in ℂ_p × ℂ_p of the set of pairs (ι(a), ι(a ā)), for a in ℤ[(1 + √−d)/2]. -/
noncomputable def normPairClosure := closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

lemma sqrt_neg_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

omit [PadicPlace p] in
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k} [Field k] [CharP k p]
  (φ : 𝓞 (QuadField d) →+* k) z (h : z ^ primeNorm d p = z) :
  ∃ a, φ a = z ∧ φ (star a) = z ^ p := have E x := mem_bot_iff_intCast p k (x := x).1
  by rcases (eq_map_c₀_pow_iff · φ 1 (φ (star (c₀ d)))),
       (legendreSym_eq_pow_of_sq_eq_neg · (map_sqrtNegDInt_sq φ))
     refine (E ((z - z ^ p) / φ (sqrtNegDInt d)) ?_).elim fun n _ ↦ (E (z - n * φ (c₀ d)) ?_).imp'
       (↑· + n * c₀ d) ?_ <;> simp_all [Subfield.mem_bot_iff_pow_eq_self _ p, map_ofNat, sq,
       pow_mul, ← frobenius_def] <;> split at h <;> simp_all <;>
       grind [hp.1.one_lt, zero_pow, chiK_two]

lemma mem_normPairClosure_of_pow_eq {ζ} (N : ‖ζ‖ = 1) (h : ζ ^ primeNorm d p = ζ) :
  (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  have ⟨a, e, f⟩ := exists_map_eq_and_map_star_eq_pow d ((residue _).comp (.codRestrict (.comp _ _)
    (valRingCp p) (norm_ringOfIntegers_le (ιₚ.domRestrict _)))) ⟦⟨ζ, N.le⟩⟧ congr(⟦⟨$h, _⟩⟧)
  set q := primeNorm d p
  have T {x y} (e : residue (valRingCp p) x = ⟦y⟧) (N : ‖y.1‖ = 1) :=
    (((@continuousAddCharEquiv_of_norm_mul p _ ℂ_[p] _ (.compHom _ Coe.ringHom)
    ⟨(dist_smul_pair ·.1), (dist_pair_smul ·.1 ·.1)⟩).2 ⟨(x - y) / y, by
    simpa [N] using! residue_eq_iff_valuation_sub_lt_one.1 e⟩).2.seqContinuous
    (@tendsto_pow_atTop_nhds_zero_of_norm_lt_one _ _
    ↑q (by simp [q, apply_ite, ↓norm_natCast_lt_one_iff]))).mul_const y.1
  use mem_closure_iff_seq_limit.2 ⟨_, (⟨_, ⟨a ^ q ^ ·, rfl⟩,
    rfl⟩), by simpa [pow_right_comm _ p, *,
    (by simpa using @iterate_fixed _ (· ^ q) _ h), AddChar.map_nsmul_eq_pow, smul_pow, add_div',
    ← nsmul_one, -nsmul_eq_mul, norm_pos_iff.1, RingHom.codRestrict, div_pow,
    pow_succ'] using ((T e N).prodMk_nhds ((T e N).mul (T f (by simp [N]))))⟩

attribute [-simp] RingHom.mem_range map_smul

@[simp] lemma mv_constantCoeff_eq (g : ℂ_[p']⟦X⟧) : MvPowerSeries.constantCoeff g =
  constantCoeff g := rfl

attribute [local simp ←] CMLattice.derivative_taylorVia subst_pow expSubst_add mul_assoc

attribute [local simp] derivative_exp derivative_subst rescale_subst

/-- In ℂ_p, θ = exp(−L) with L = O(z²), L″ = L₂ + ξ and √−d·L₂ integral. For each limit (a, N)
of pairs (ιδ, ι(δδ̄)), δ ∈ 𝓞_K, the series φ(az), exp(NL − L(az)) and (NL − L(az))′ lie in
𝔬[[φ]]. -/
lemma CMLattice.exists_log_theta {p : ℕ} {d} [Fact p.Prime] [PrimeSevenModEight d] (C :
  CMLattice d) [PadicPlace p] : ∃ L L₂, L.constantCoeff = 0 ∧ coeff 1 L = 0 ∧ taylorVia ιₚ C.θ =
  expSubst (-L) ∧ d⁄dX (d⁄dX L) = .C L₂
  + taylorVia ιₚ C.translatedWp ∧ ‖ιₚ (.I * √d) * L₂‖ ≤ 1 ∧ ∀ x ∈ normPairClosure d, rescale x.1
  (taylorVia ιₚ C.translatedWpDeriv) ∈ C.phiSeriesRing ∧ expSubst (x.2 • L) * rescale x.1
  (taylorVia ιₚ C.θ) ∈ C.phiSeriesRing ∧ d⁄dX (x.2 • L - rescale x.1 L) ∈ C.phiSeriesRing := by
  let θ := taylorVia ιₚ C.θ
  obtain ⟨h, t, ⟨Z⟩, i, L, hL0, e⟩ := fun z h ↦ congr(deriv (deriv $(funext
    (@C.theta_add_mul_theta_sub _ z h)) ·) 0), by simpa [self_eq_neg] using deriv_comp_neg C.θ 0,
    C.isSeriesGenerator_translatedWpDeriv.exists_subst_inverse, θ.inv_mul_cancel
    (by aesop), ((⟨.mk fun n ↦ coeff n.pred · / n, by simp, PowerSeries.ext (by simp [field,
    coeff_derivative])⟩) : ∀ f : ℂ_[p]⟦X⟧, ∃ L, L.constantCoeff = 0 ∧ d⁄dX L = f)
    (-d⁄dX θ * θ⁻¹)
  simp (disch := fun_prop) [deriv_comp_const_add, deriv_comp_const_sub] at h
  ring_nf at h
  refine have hθ := by apply inv_unique i (derivative.ext ..) <;>
      simp [*, θ, -MvPowerSeries.inv_pow]; ring
    have hDD := by simp_all [sub_eq_sub_iff_add_eq_add, ← add_mul,
      -MvPowerSeries.inv_pow]; grind [by
      simpa (disch := fun_prop) using congr(map ιₚ $(C.taylorAtZero_congr h))]
    have H (x : ℂ_[p] × ℂ_[p]) (hx : x ∈ normPairClosure d) :
        rescale x.1 (taylorVia ιₚ C.translatedWpDeriv) ∈ C.phiSeriesRing ∧
        expSubst (x.2 • L) * rescale x.1 θ ∈ C.phiSeriesRing ∧
        d⁄dX (x.2 • L - rescale x.1 L) ∈ C.phiSeriesRing := by
      have hm : rescale x.1 (taylorVia ιₚ C.translatedWpDeriv) ∈ C.phiSeriesRing ∧
          expSubst (x.2 • L) * rescale x.1 θ ∈ C.phiSeriesRing := by
        refine closure_minimal (t := {y : ℂ_[p] × ℂ_[p] |
          rescale y.1 (taylorVia ιₚ C.translatedWpDeriv) ∈ C.phiSeriesRing ∧
          expSubst (y.2 • L) * rescale y.1 θ ∈ C.phiSeriesRing}) ?_ ?_ hx
        · rintro _ ⟨a, k, ⟨⟩⟩
          obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (C.5 k)
          obtain ⟨hφ, f, hf, hEq⟩ := C.rescale_translatedWpDeriv_mem hN
          refine ⟨hφ, ?_⟩
          rw [hEq]
          have hCancel : expSubst (ιₚ (a * conj a) • L) * taylorVia ιₚ C.θ ^ N = 1 := by
            have hArea : (C.periodPair.area : ℂ) ≠ 0 := by
              exact_mod_cast (area_pos C.periodPair).ne'
            have hNorm : a * conj a = (N : ℂ) := mul_right_cancel₀ hArea hN.2
            rw [hθ, hNorm, map_natCast]
            simp [← subst_pow, exp_pow_eq_rescale_exp, subst_rescale_eq_subst_smul,
              ← expSubst_add, smul_neg, subst_zero_eq_C_constantCoeff, *]
          rw [← mul_assoc, hCancel, one_mul]
          exact hf
        · simp [← subst_rescale_eq_subst_smul, *, mem_range_seriesToCp, ← Pi.le_def, rescale,
            ← Prod.mk_le_mk]
          apply isClosed_le <;> fun_prop (disch := simp [*]) [PowerSeries.mk, coeff]
      refine ⟨hm.1, hm.2, ?_⟩
      have hθ' : θ = expSubst (-L) := hθ
      obtain ⟨u, hu, heq⟩ := C.isSeriesGenerator_translatedWpDeriv.exists_mul_eq_one hm.2 (by rw [hθ']; simp [hL0])
      let g := x.2 • L - rescale x.1 L
      have hg : g.constantCoeff = 0 := by simp [g, hL0]
      have hExp : expSubst (x.2 • L) * rescale x.1 θ = expSubst g := by
        rw [hθ']
        simp [g, sub_eq_add_neg, rescale_subst, ← expSubst_add, hL0]
      have hDeriv : d⁄dX (expSubst g) = expSubst g * d⁄dX g := by
        rw [derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero hg), derivative_exp]
      have hm' := mul_mem (C.deriv_mem_phiSeriesRing hm.2) hu
      rw [hExp, hDeriv, mul_right_comm, ← hExp, heq, one_mul] at hm'
      exact hm' 
    ⟨L, -ιₚ (deriv (deriv C.θ) 0), hL0, by simpa [t, hL0] using congr(coeff 1 $hθ), hθ, hDD, ?_, H⟩
  have {a} k := C.deriv_mem_phiSeriesRing (H _ (subset_closure ⟨a, k, rfl⟩)).2.2
  convert (C.isSeriesGenerator_translatedWpDeriv.norm_coeff_le_one (sub_mem (this (conj_mem_quadInt
    quadGen_mem_quadInt)) (this quadGen_mem_quadInt))).1
  simp [quadGen, map_ofNat, hDD, translatedWp, rescale_eq_subst]; ring
