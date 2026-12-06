import Goldbach.DoubleSieveTwistSides

/-! Truncated Perron and its contour identity for the twisted character
coefficients. The only possible pole is the principal pole. -/

open Complex DirichletCharacter Filter Finset MeasureTheory Set Topology

namespace Goldbach.DS5Perron

/-- The Euler density of the units at level `q`. -/
noncomputable def density (q : ℕ) : ℂ := (((q.totient : ℝ) / q : ℝ) : ℂ)

theorem density_eq_prod (q : ℕ) [NeZero q] :
    density q = ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℂ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  unfold density
  push_cast
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))).mpr
  rw [mul_comm]
  exact h

/-- The power in the Mellin twist, with the sign convention `n^(it)`. -/
noncomputable def powerTwist (t u : ℝ) : ℂ := (u : ℂ) ^ ((t : ℂ) * I)

theorem norm_powerTwist {t u : ℝ} (hu : 0 < u) : ‖powerTwist t u‖ = 1 := by
  rw [powerTwist, norm_cpow_eq_rpow_re_of_pos hu, mul_I_re, ofReal_im, neg_zero, Real.rpow_zero]

/-- Remove the (n=1) term and halve the coefficients to bring them within
the `log n` hypothesis of the existing truncated Perron theorem. -/
noncomputable def perronCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (χ (n : ZMod q) * powerTwist t n - (if n = 1 then 1 else 0)) / 2

private theorem norm_perronCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    (n : ℕ) : ‖perronCoeff χ t n‖ ≤ 1 / 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [perronCoeff]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [perronCoeff, powerTwist, one_cpow]
  rw [perronCoeff, if_neg hn, if_neg hn1, sub_zero, _root_.norm_div, norm_mul,
    norm_powerTwist (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), mul_one, Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by norm_num)

private theorem norm_perronCoeff_le_log {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) : ‖perronCoeff χ t n‖ ≤ Real.log n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [perronCoeff]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [perronCoeff, powerTwist, one_cpow]
  exact (norm_perronCoeff χ t n).trans
    (GlobalTheory.PerronPsi.half_le_log (by exact_mod_cast (show 2 ≤ n by omega)))

private theorem perronCoeff_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (perronCoeff χ t) s = (LFunction χ (s - (t : ℂ) * I) - 1) / 2 := by
  have hs' : 1 < (s - (t : ℂ) * I).re := by simpa using hs
  have hterm (n : ℕ) :
      LSeries.term (perronCoeff χ t) s n =
        (LSeries.term (fun k : ℕ => χ (k : ZMod q)) (s - (t : ℂ) * I) n -
          (if n = 1 then 1 else 0)) / 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [perronCoeff, powerTwist, one_cpow, LSeries.term_of_ne_zero]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, perronCoeff, if_neg hn, if_neg hn1,
      sub_zero, sub_zero, powerTwist, ofReal_natCast, cpow_sub _ _ hn']
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [LFunction_eq_LSeries χ hs', LSeries, LSeries]
  simp_rw [hterm]
  rw [tsum_div_const, (χ.LSeriesSummable_of_one_lt_re hs').tsum_sub (hasSum_ite_eq 1 1).summable,
    tsum_ite_eq]

/-- The truncated Perron integral is taken in the usual variable `s`;
the L-function is evaluated at `s - it`. -/
noncomputable def kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t u : ℝ) (s : ℂ) : ℂ :=
  (LFunction χ (s - (t : ℂ) * I) - 1) * (u : ℂ) ^ s / s

noncomputable def prefixSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod q) * powerTwist t n

/-- Truncated Perron with the unit term restored. -/
theorem truncated_prefix : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t u T : ℝ), 2 ≤ u → 2 ≤ T →
    ‖prefixSum χ t u - 1 -
      (1 / (2 * Real.pi) : ℂ) *
        ∫ y in (-T)..T, kernel χ t u (((1 + 1 / Real.log u : ℝ) : ℂ) + y * I)‖
      ≤ C * (u * Real.log u ^ 2 / T + Real.log u) := by
  obtain ⟨C, hC, H⟩ := DSTwist.perron_general
  refine ⟨2 * C, by positivity, fun q _ χ t u T hu hT => ?_⟩
  let c : ℝ := 1 + 1 / Real.log u
  have hc : 1 < c := lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos (by linarith)))
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, perronCoeff χ t n = (prefixSum χ t u - 1) / 2 := by
    have hmem : (1 : ℕ) ∈ Finset.Icc 1 ⌊u⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)⟩
    calc
      _ = ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
          (χ (n : ZMod q) * powerTwist t n - (if n = 1 then 1 else 0)) / 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [perronCoeff, if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)]
      _ = _ := by rw [prefixSum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hmem]
  have hint : ∫ y in (-T)..T, LSeries (perronCoeff χ t) ((c : ℂ) + y * I) *
      (u : ℂ) ^ ((c : ℂ) + y * I) / ((c : ℂ) + y * I) =
      (∫ y in (-T)..T, kernel χ t u ((c : ℂ) + y * I)) / 2 := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [perronCoeff_series χ t (by simpa using hc), kernel]
    ring
  have hsumable : LSeriesSummable (perronCoeff χ t) (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_perronCoeff χ t n) (by simpa using hc)
  have hper := H (perronCoeff χ t) u T (norm_perronCoeff_le_log χ t) hT hu hsumable
  change ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, perronCoeff χ t n) -
    (1 / (2 * Real.pi) : ℂ) * ∫ y in (-T)..T, LSeries (perronCoeff χ t) ((c : ℂ) + y * I) *
      (u : ℂ) ^ ((c : ℂ) + y * I) / ((c : ℂ) + y * I)‖ ≤ _ at hper
  rw [hsum, hint, ← mul_div_assoc, ← sub_div, _root_.norm_div, Complex.norm_ofNat] at hper
  change ‖prefixSum χ t u - 1 - (1 / (2 * Real.pi) : ℂ) *
    ∫ y in (-T)..T, kernel χ t u ((c : ℂ) + y * I)‖ ≤ _
  calc
    _ ≤ C * (u * Real.log u ^ 2 / T + Real.log u) * 2 := (div_le_iff₀ (by norm_num)).mp hper
    _ = _ := by ring

/-- The primitive for the continuous part of the Mellin twist. -/
noncomputable def densityPrimitive (t u : ℝ) : ℂ :=
  (u : ℂ) ^ (1 + (t : ℂ) * I) / (1 + (t : ℂ) * I)

private theorem principal_pole_expansion {q : ℕ} [NeZero q] {u t : ℝ} (hu : 0 < u) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (1 + (t : ℂ) * I) ∧
      ∀ᶠ z in 𝓝[≠] (1 + (t : ℂ) * I),
        kernel (1 : DirichletCharacter ℂ q) t u z =
          (density q * densityPrimitive t u) / (z - (1 + (t : ℂ) * I)) + g z := by
  let p : ℂ := 1 + (t : ℂ) * I
  let W (z : ℂ) := (u : ℂ) ^ z / z
  let F (z : ℂ) := (LFunctionTrivChar₁ q (z - (t : ℂ) * I) - (z - p)) * W z
  have hp : p ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [p] at this
  have hWp : AnalyticAt ℂ W p :=
    (analyticAt_const.cpow analyticAt_id (Complex.ofReal_mem_slitPlane.mpr hu)).div analyticAt_id hp
  have hFa : AnalyticAt ℂ F p := by
    have hshift : AnalyticAt ℂ (fun z : ℂ => z - (t : ℂ) * I) p := analyticAt_id.sub analyticAt_const
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt _).comp hshift).sub
      (analyticAt_id.sub analyticAt_const) |>.mul hWp
  have hFp : F p = density q * densityPrimitive t u := by
    have hp1 : p - (t : ℂ) * I = 1 := by dsimp [p]; ring
    simp [F, hp1, LFunctionTrivChar₁, density_eq_prod q, densityPrimitive, W, p]
  refine ⟨dslope F p, GlobalTheory.ExplicitRect.analyticAt_dslope hFa, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ p := hz
  have hz1 : z - (t : ℂ) * I ≠ 1 := fun h =>
    hz' (by dsimp [p]; linear_combination h)
  have hFz : F z = (z - p) * kernel (1 : DirichletCharacter ℂ q) t u z := by
    dsimp [F, LFunctionTrivChar₁, W, kernel, p]
    rw [Function.update_of_ne hz1]
    ring
  have hexp := GlobalTheory.ExplicitRect.eq_add_dslope F p z
  rw [hFz, hFp] at hexp
  change kernel (1 : DirichletCharacter ℂ q) t u z =
    (density q * densityPrimitive t u) / (z - p) + dslope F p z
  field_simp [sub_ne_zero.mpr hz']
  linear_combination hexp

theorem differentiableAt_kernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t u : ℝ} {z : ℂ} (hu : 0 < u) (hz : 0 < z.re)
    (hp : z - (t : ℂ) * I ≠ 1 ∨ χ ≠ 1) : DifferentiableAt ℂ (kernel χ t u) z := by
  have hz0 : z ≠ 0 := fun he => by rw [he, zero_re] at hz; linarith
  have hL := differentiableAt_LFunction χ (z - (t : ℂ) * I) hp
  exact (((hL.comp z (differentiableAt_id.sub_const _)).sub_const 1).mul
    (analyticAt_const.cpow analyticAt_id (Complex.ofReal_mem_slitPlane.mpr hu)).differentiableAt).div
      differentiableAt_id hz0

/-- The four sides of the shifted Perron rectangle enclose exactly the
principal pole when the character is principal. -/
theorem contour_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {t u a c T : ℝ} (hu : 0 < u) (ha : 0 < a) (ha1 : a < 1) (hc : 1 < c)
    (hT : |t| < T) :
    (∫ x in a..c, kernel χ t u ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x in a..c, kernel χ t u ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y in (-T)..T, kernel χ t u ((c : ℂ) + y * I)) -
      I * (∫ y in (-T)..T, kernel χ t u ((a : ℂ) + y * I)) =
      2 * Real.pi * I * (if χ = 1 then density q * densityPrimitive t u else 0) := by
  classical
  let p : ℂ := 1 + (t : ℂ) * I
  let P : Finset ℂ := if χ = 1 then {p} else ∅
  let r : ℂ → ℂ := fun _ => density q * densityPrimitive t u
  have hP (z : ℂ) : z ∈ P ↔ χ = 1 ∧ z = p := by
    by_cases h : χ = 1 <;> simp [P, h]
  have hT0 : 0 < T := (abs_nonneg _).trans_lt hT
  have hdiff : DifferentiableOn ℂ (kernel χ t u)
      ((Icc a c ×ℂ Icc (-T) T) \ ↑P) := by
    intro z hz
    have hzre : a ≤ z.re := (Complex.mem_reProdIm.mp hz.1).1.1
    have hsing : z - (t : ℂ) * I ≠ 1 ∨ χ ≠ 1 := by
      by_contra! h
      exact hz.2 ((hP z).mpr ⟨h.2, by dsimp [p]; linear_combination h.1⟩)
    exact (differentiableAt_kernel χ hu (ha.trans_le hzre) hsing).differentiableWithinAt
  have hinside (z : ℂ) (hz : z ∈ P) : a < z.re ∧ z.re < c ∧ -T < z.im ∧ z.im < T := by
    obtain ⟨_, rfl⟩ := (hP z).mp hz
    simpa [p] using ⟨ha1, hc, (abs_lt.mp hT).1, (abs_lt.mp hT).2⟩
  have hexp (z : ℂ) (hz : z ∈ P) :
      ∃ (b : ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g z ∧
        ∀ᶠ s in 𝓝[≠] z, kernel χ t u s = b / (s - z) ^ 2 + r z / (s - z) + g s := by
    obtain ⟨hχ, rfl⟩ := (hP z).mp hz
    obtain ⟨g, hg, h⟩ := principal_pole_expansion (q := q) (t := t) hu
    refine ⟨0, g, hg, ?_⟩
    rw [hχ]
    simpa [r, p] using h
  have h := GlobalTheory.ResRect.residue_rectangle (kernel χ t u) ⟨a, -T⟩ ⟨c, T⟩ P r
    (by dsimp; linarith : (⟨a, -T⟩ : ℂ).re < (⟨c, T⟩ : ℂ).re)
    (by dsimp; linarith : (⟨a, -T⟩ : ℂ).im < (⟨c, T⟩ : ℂ).im) hinside hdiff hexp
  have hres : ∑ z ∈ P, r z = if χ = 1 then density q * densityPrimitive t u else 0 := by
    by_cases hχ : χ = 1 <;> simp [P, hχ, r]
  exact h.trans (by rw [hres])

end Goldbach.DS5Perron
