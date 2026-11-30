import Conjectures.Goldbach.BinaryShiftExceptionUnion
import Mathlib

/-!
Power-saving exceptional sets for reflected rough semiprimes whose least
prime factors differ by at most a factor of two
(`L-goldbach-farey-matched-semiprime-cofactors`).

Proof architecture:
- Dyadic least-factor shell decomposition inspired by GitHub Discussions #5796
  and #3819, summing bilinear estimates over disjoint dyadic scales P = 2^k
  with X^(3/8) <= P <= X^(7/16).
- Section 1 combines the 3-4-1 Landau bound in FixedModulusZeroClassSquare
  with the real-zero gap in FrontierNoSiegelZero to obtain a full classical
  zero-free region for every primitive Dirichlet character.
- Section 2 applies the weighted explicit formula, log-free zero-density
  estimates, and high-ordinate tail bounds from BinaryShiftExceptionUnion to
  approximate the smoothed inner prime exponential sum uniformly on major arcs.
- Section 3 establishes upper and lower prime-band bounds for p1 in (P, 1.02 P].
- Section 4 bounds the smoothed bilinear shell profiles via Plancherel and
  gives a uniform lower bound for the principal pole convolution.
- Section 5 bounds the truncated ordinary singular series from below using
  TwistedGoldbachSingularSeries.
- Section 6 assembles the major arcs with no exceptional targets.
- Section 7 bounds minor arcs and major-arc skirts via elementary
  Cauchy-Schwarz and Dirichlet approximation, then applies Bessel inequality
  and Parseval for a power-saving exceptional set per shell.
- Section 8 combines all disjoint dyadic shells and sub-intervals to prove
  Conjectures.Goldbach.FareyMatchedSemiprimeCofactors.
-/

noncomputable section

namespace FareyMatchedProof

open Finset Filter Complex MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate Interval FourierTransform ContDiff

private theorem nominal_cutoff_bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
    let x := ((4 * X : ℕ) : ℝ)
    let y := x ^ (41 / 200 : ℝ)
    x ^ (203 / 1000 : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ (⌊y⌋₊ : ℝ) ∧ (⌊y⌋₊ : ℝ) ≤ y := by
  intro x y
  have hXr : (2 : ℝ) ^ 200 ≤ x := by
    change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
    exact_mod_cast hX
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ (2 : ℝ) ^ 200 by norm_num).trans hXr
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have ha := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 200) hXr
    (by norm_num : (0 : ℝ) ≤ 1 / 200)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at ha
  norm_num at ha
  have hm : 2 * x ^ (1 / 5 : ℝ) ≤ y := calc
    _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = y := by rw [← Real.rpow_add hx0]; norm_num [y]
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0.le _
  have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hfloor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hpow : x ^ (203 / 1000 : ℝ) ≤ y := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  refine ⟨hpow.trans ?_, ?_, Nat.floor_le hy0⟩
  · linarith only [hfloor, hm, h1]
  · linarith only [hfloor, hm, h1]

noncomputable local instance : GoldbachMajorCutoff where
  value X := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  lower X hX := (nominal_cutoff_bounds X hX).1
  principalLower X hX := (nominal_cutoff_bounds X hX).2.1
  upper X hX := (nominal_cutoff_bounds X hX).2.2

/-! ### Section 1: Full Classical Zero-Free Region for Primitive Characters -/

section ZeroFree

open Goldbach GoldbachZeroFree GoldbachSmoothing

private theorem quadratic_char_real {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hsq : χ ^ 2 = 1) (a : ZMod q) : star (χ a) = χ a := by
  by_cases hu : IsUnit a
  · have h2 : (χ a) ^ 2 = 1 := by
      have h := congrArg (fun f : DirichletCharacter ℂ q => f a) hsq
      rw [MulChar.pow_apply' χ two_ne_zero, MulChar.one_apply hu] at h
      exact h
    rcases sq_eq_one_iff.mp h2 with h1 | hm1
    · rw [h1, star_one]
    · rw [hm1, star_neg, star_one]
  · rw [MulChar.map_nonunit χ hu, star_zero]

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {z d : ℂ}
    (hf : HasDerivAt f d (star z)) :
    HasDerivAt (fun w : ℂ => star (f (star w))) (star d) z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hstar_tend : Tendsto (fun t : ℂ => star t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (star : ℂ → ℂ) := continuous_star
      simpa only [star_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact star_ne_zero.mpr ht
  have hcomp := (continuous_star.tendsto d).comp (hf.comp hstar_tend)
  refine hcomp.congr (fun t => ?_)
  simp [Function.comp_apply, smul_eq_mul]

private theorem lfunction_conj_eq_of_sq_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (star s) = star (χ.LFunction s) := by
  let g : ℂ → ℂ := fun z => star (χ.LFunction (star z))
  have hdiffL : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hdiffG : Differentiable ℂ g := fun z =>
    (hasDerivAt_conj_comp_conj (hdiffL (star z)).hasDerivAt).differentiableAt
  have heq_right : ∀ z : ℂ, 1 < z.re → g z = χ.LFunction z := by
    intro z hz
    have hz' : 1 < (star z).re := by simpa only [Complex.star_def, Complex.conj_re] using hz
    dsimp only [g]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      DirichletCharacter.LFunction_eq_LSeries χ hz']
    have hsum := χ.LSeriesSummable_of_one_lt_re hz'
    have hmap := hsum.hasSum.map Complex.conjCLE (Complex.conjCLE.continuous)
    have htsum : star (LSeries (fun n => χ (n : ZMod q)) (star z)) =
        ∑' n : ℕ, star (LSeries.term (fun n => χ (n : ZMod q)) (star z) n) :=
      hmap.tsum_eq.symm
    rw [htsum]
    change ∑' n : ℕ, star (LSeries.term (fun n => χ (n : ZMod q)) (star z) n) =
      ∑' n : ℕ, LSeries.term (fun n => χ (n : ZMod q)) z n
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, star_div₀,
        quadratic_char_real hsq]
      congr 1
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC]
      change star (Complex.exp (Complex.log (n : ℂ) * star z)) = _
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hpos.le, Complex.conj_ofReal, starRingEnd_self_apply]
  have hev : g =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact heq_right z hz
  have hall : EqOn g χ.LFunction univ :=
    (hdiffG.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      (hdiffL.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (mem_univ (2 : ℂ)) hev
  have hgs := hall (mem_univ s)
  have h1 := congrArg star hgs
  simpa only [g, star_star] using h1

private theorem regularizedL_conj_zero_of_sq_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {ρ : ℂ}
    (hρ : regularizedL χ ρ = 0) : regularizedL χ (star ρ) = 0 := by
  simp only [regularizedL, hχ, ite_false] at hρ ⊢
  rw [lfunction_conj_eq_of_sq_one hχ hsq, hρ, star_zero]

private theorem logDerivative_two_nonneg_of_sq_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (_hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re +
      (-logDeriv χ.LFunction (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa only [Complex.ofReal_re] using hσ
  have h1 := (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have h2 := χ.LSeriesSummable_twist_vonMangoldt hs
  change LSeriesSummable (twistedCoefficient (1 : DirichletCharacter ℂ q)) (σ : ℂ) at h1
  change LSeriesSummable (twistedCoefficient χ) (σ : ℂ) at h2
  have hs1 : HasSum (fun n => (LSeries.term (twistedCoefficient (1 : DirichletCharacter ℂ q)) (σ : ℂ) n).re)
      (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (σ : ℂ)).re := by
    rw [← LSeries_twistedCoefficient_eq (1 : DirichletCharacter ℂ q) hs]
    exact Complex.hasSum_re h1.hasSum
  have hs2 : HasSum (fun n => (LSeries.term (twistedCoefficient χ) (σ : ℂ) n).re)
      (-logDeriv χ.LFunction (σ : ℂ)).re := by
    rw [← LSeries_twistedCoefficient_eq χ hs]
    exact Complex.hasSum_re h2.hasSum
  rw [← (hs1.add hs2).tsum_eq]
  apply tsum_nonneg
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hpow]
    simp only [twistedCoefficient, Pi.mul_apply]
    have hrew (ψ : DirichletCharacter ℂ q) :
        (ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ * (ψ (n : ZMod q)).re := by
      rw [show ψ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * ψ (n : ZMod q) by
          push_cast; ring]
      simp [Complex.mul_re]
    rw [hrew (1 : DirichletCharacter ℂ q), hrew χ, ← mul_add]
    apply mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hpos.le _))
    by_cases hu : IsUnit (n : ZMod q)
    · rw [MulChar.one_apply hu, Complex.one_re]
      have hre : -1 ≤ (χ (n : ZMod q)).re := by
        have hle := (abs_le.mp (Complex.abs_re_le_norm (χ (n : ZMod q)))).1
        have hnorm := χ.norm_le_one (n : ZMod q)
        linarith
      linarith
    · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hu, MulChar.map_nonunit χ hu]
      simp

private theorem re_recip_sub_eq (s ρ : ℂ) :
    ((1 : ℂ) / (s - ρ)).re = (s.re - ρ.re) / ((s.re - ρ.re) ^ 2 + (s.im - ρ.im) ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem pole_re_at_zero_le {q : ℕ} (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : 0 < δ) :
    (principalFlag χ / (line (1 + δ) 0 - 1)).re ≤ 1 / δ := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [principalFlag, ite_eq_left rfl, re_recip_sub_eq]
    change (1 + δ - 1) / ((1 + δ - 1) ^ 2 + (0 - 0) ^ 2) ≤ 1 / δ
    have h : (1 + δ - 1) / ((1 + δ - 1) ^ 2 + (0 - 0) ^ 2) = 1 / δ := by
      field_simp [hδ.ne']
      ring
    exact h.le
  · rw [principalFlag, ite_eq_right hχ, zero_div, Complex.zero_re]
    positivity

private theorem pole_re_half_le {q : ℕ} (χ : DirichletCharacter ℂ q) {δ t : ℝ}
    (hδ : 0 < δ) (ht : δ ≤ |t|) :
    (principalFlag χ / (line (1 + δ) t - 1)).re ≤ 1 / (2 * δ) := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [principalFlag, ite_eq_left rfl, re_recip_sub_eq]
    change (1 + δ - 1) / ((1 + δ - 1) ^ 2 + (t - 0) ^ 2) ≤ 1 / (2 * δ)
    have hsq : δ ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg t] : -|t| ≤ δ) ht
    have hden : 0 < δ ^ 2 + t ^ 2 := by positivity
    have hsimp : (1 + δ - 1) / ((1 + δ - 1) ^ 2 + (t - 0) ^ 2) = δ / (δ ^ 2 + t ^ 2) := by
      ring
    rw [hsimp, div_le_div_iff₀ hden (by positivity)]
    nlinarith
  · rw [principalFlag, ite_eq_right hχ, zero_div, Complex.zero_re]
    positivity

private theorem same_height_disk_le {ρ : ℂ} (hρ0 : 1 / 2 ≤ ρ.re) (hρ1 : ρ.re ≤ 1) :
    ‖ρ - line 2 ρ.im‖ ≤ 3 / 2 := by
  have hsub : ρ - line 2 ρ.im = ((ρ.re - 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [line]
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

private theorem near_real_disk_of_close {ρ : ℂ} (hρ0 : 7 / 8 ≤ ρ.re) (hρ1 : ρ.re ≤ 1)
    {δ : ℝ} (hδ : δ ≤ 1 / 10) (him : |ρ.im| ≤ δ / 2) :
    ‖ρ - line 2 0‖ ≤ 3 / 2 := by
  have h1 : ‖ρ - line 2 0‖ ^ 2 = (ρ.re - 2) ^ 2 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [line]
    ring
  have him2 : ρ.im ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    have ha : |ρ.im| ≤ 1 / 20 := by linarith
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ρ.im]) ha
  have h3 : (ρ.re - 2) ^ 2 + ρ.im ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith
  have h4 : ‖ρ - line 2 0‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := h1.trans_le h3
  nlinarith [norm_nonneg (ρ - line 2 0)]

/-- Full unconditional classical zero-free region for every primitive
Dirichlet character, combining the 3-4-1 Landau inequality with the
verified real-zero gap FrontierNoSiegelZero. -/
theorem primitive_dirichlet_zero_free :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ ρ : ℂ, 1 - c / logHeight q ρ.im < ρ.re →
        regularizedL χ ρ ≠ 0 := by
  obtain ⟨A, hA, hLandau⟩ := neg_logDeriv_upper_with_zeros
  obtain ⟨c₁, hc₁, hPrinc⟩ := principal_logarithmic_zero_free
  obtain ⟨c₂, hc₂, hReal⟩ := Conjectures.Goldbach.FrontierNoSiegelZero
  let c : ℝ := min c₁ (min c₂ (1 / (16000 * (A + 1))))
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro q hq χ hprim ρ hnear hzero
  by_cases hβ1 : 1 ≤ ρ.re
  · exact regularizedL_ne_zero_ge_one χ hβ1 hzero
  have hβ1' : ρ.re < 1 := lt_of_not_ge hβ1
  by_cases hχ1 : χ = 1
  · have hcond : q = 1 := by
      have hp : χ.conductor = q := hprim
      rw [hχ1, DirichletCharacter.conductor_one] at hp
      exact hp.symm
    subst hcond
    subst hχ1
    have hc_le : c ≤ c₁ := min_le_left _ _
    have hH : 0 < logHeight 1 ρ.im := zero_lt_one.trans_le (logHeight_ge_one 1 ρ.im)
    have hnear1 : 1 - c₁ / logHeight 1 ρ.im < ρ.re := by
      have hdiv : c / logHeight 1 ρ.im ≤ c₁ / logHeight 1 ρ.im :=
        div_le_div_of_nonneg_right hc_le hH.le
      linarith
    exact hPrinc ρ hnear1 hzero
  let H := logHeight q ρ.im
  have hH1 : 1 ≤ H := logHeight_ge_one q ρ.im
  have hH0 : 0 < H := zero_lt_one.trans_le hH1
  let δ : ℝ := 1 / (1000 * (A + 1) * H)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ ≤ 1 / 10 := by
    have hden : 10 ≤ 1000 * (A + 1) * H := by nlinarith
    rw [show δ = 1 / (1000 * (A + 1) * H) from rfl]
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hδle1 : δ ≤ 1 := by linarith
  have hcA : c ≤ 1 / (16000 * (A + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hgap : 1 - ρ.re ≤ δ / 16 := by
    have hcH : c / H ≤ δ / 16 := by
      rw [show δ / 16 = 1 / (16000 * (A + 1)) / H by dsimp only [δ]; field_simp; ring]
      exact div_le_div_of_nonneg_right hcA hH0.le
    linarith
  have hsmall : A * H * δ ≤ 1 / 1000 := by
    have h1 : A * H * δ = A / (1000 * (A + 1)) := by
      dsimp only [δ]; field_simp [hH0.ne', (show A + 1 ≠ 0 by linarith)]
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hβ78 : 7 / 8 ≤ ρ.re := by linarith
  have hβhalf : 1 / 2 ≤ ρ.re := by linarith
  have hrec : (16 / 17 : ℝ) / δ ≤ ((1 : ℂ) / (line (1 + δ) ρ.im - ρ)).re := by
    rw [re_recip_sub_eq]
    change (16 / 17 : ℝ) / δ ≤ (1 + δ - ρ.re) / ((1 + δ - ρ.re) ^ 2 + (ρ.im - ρ.im) ^ 2)
    have hx : 0 < 1 + δ - ρ.re := by linarith
    have heq : (1 + δ - ρ.re) / ((1 + δ - ρ.re) ^ 2 + (ρ.im - ρ.im) ^ 2) = 1 / (1 + δ - ρ.re) := by
      rw [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp [hx.ne']
    rw [heq, div_le_div_iff₀ hδ hx]
    linarith
  have hlog0 : A * logHeight q 0 ≤ A * H :=
    mul_le_mul_of_nonneg_left (logHeight_zero_le ρ.im) hA.le
  have hlog2 : A * logHeight q (2 * ρ.im) ≤ 2 * (A * H) := by
    have := mul_le_mul_of_nonneg_left (logHeight_two_mul_le (q := q) ρ.im) hA.le
    linarith
  by_cases hsq : χ ^ 2 = 1
  · by_cases him : δ / 2 ≤ |ρ.im|
    · have hpos := logDerivative_three_nonneg χ (by linarith : 1 < 1 + δ) ρ.im
      have h0 := hLandau q (1 : DirichletCharacter ℂ q) (t := 0) hδ hδle1 ∅ (by simp)
      have h1 := hLandau q χ (t := ρ.im) hδ hδle1 {ρ} (by
        intro z hz; rw [mem_singleton.mp hz]; exact ⟨hzero, same_height_disk_le hβhalf hβ1'.le⟩)
      have h2 := hLandau q (χ ^ 2) (t := 2 * ρ.im) hδ hδle1 ∅ (by simp)
      simp only [sum_empty, sub_zero, sum_singleton] at h0 h1 h2
      have hp0 := pole_re_at_zero_le (1 : DirichletCharacter ℂ q) hδ
      have hp1 : (principalFlag χ / (line (1 + δ) ρ.im - 1)).re = 0 := by
        simp [principalFlag, hχ1]
      have hp2 := pole_re_half_le (χ ^ 2) (t := 2 * ρ.im) hδ (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      have hsum : 0 ≤ 9 * (A * H) + 3 * (1 / δ) + 1 / (2 * δ) - 4 * ((16 / 17 : ℝ) / δ) := by
        change 0 ≤ 3 * (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (line (1 + δ) 0)).re +
          4 * (-logDeriv χ.LFunction (line (1 + δ) ρ.im)).re +
          (-logDeriv (χ ^ 2).LFunction (line (1 + δ) (2 * ρ.im))).re at hpos
        change (-logDeriv χ.LFunction (line (1 + δ) ρ.im)).re ≤
          A * H + (principalFlag χ / (line (1 + δ) ρ.im - 1)).re -
          (1 / (line (1 + δ) ρ.im - ρ)).re at h1
        linarith only [hpos, h0, h1, h2, hp0, hp1, hp2, hlog0, hlog2, hrec]
      have hmul : (9 * (A * H) + 3 * (1 / δ) + 1 / (2 * δ) - 4 * ((16 / 17 : ℝ) / δ)) * δ =
          9 * (A * H * δ) + 3 + 1 / 2 - 4 * (16 / 17) := by
        field_simp [hδ.ne']
      nlinarith only [mul_nonneg hsum hδ.le, hmul, hsmall]
    · push_neg at him
      by_cases him0 : ρ.im = 0
      · have hρeq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simpa using him0)
        have hqpos : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
        have hlogq : Real.log ((q : ℝ) + 2) ≤ H := by
          dsimp only [H, logHeight]
          apply Real.log_le_log (by positivity)
          have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
          have habs : 0 ≤ |ρ.im| := abs_nonneg _
          nlinarith
        have hlogq_pos : 0 < Real.log ((q : ℝ) + 2) := by
          have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
          exact Real.log_pos (by linarith)
        have hc2_le : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
        have hnearR : 1 - c₂ / Real.log ((q : ℝ) + 2) < ρ.re := by
          have h1 : c / H ≤ c₂ / Real.log ((q : ℝ) + 2) := calc
            c / H ≤ c₂ / H := div_le_div_of_nonneg_right hc2_le hH0.le
            _ ≤ c₂ / Real.log ((q : ℝ) + 2) := div_le_div_of_nonneg_left hc₂.le hlogq_pos hlogq
          linarith
        have hL0 : χ.LFunction (ρ.re : ℂ) = 0 := by
          simp only [regularizedL, hχ1, ite_false] at hzero
          rwa [hρeq] at hzero
        exact hReal q χ ρ.re hsq hnearR hβ1' hL0
      · have hne : star ρ ≠ ρ := by
          intro h
          have hi := congrArg Complex.im h
          simp only [Complex.star_def, Complex.conj_im] at hi
          exact him0 (by linarith)
        have hzero_conj : regularizedL χ (star ρ) = 0 :=
          regularizedL_conj_zero_of_sq_one hχ1 hsq hzero
        have hdisk1 : ‖ρ - line 2 0‖ ≤ 3 / 2 :=
          near_real_disk_of_close hβ78 hβ1'.le hδ1 him.le
        have hdisk2 : ‖star ρ - line 2 0‖ ≤ 3 / 2 := by
          apply near_real_disk_of_close
          · simpa only [Complex.star_def, Complex.conj_re] using hβ78
          · simpa only [Complex.star_def, Complex.conj_re] using hβ1'.le
          · exact hδ1
          · simpa only [Complex.star_def, Complex.conj_im, abs_neg] using him.le
        have hpos := logDerivative_two_nonneg_of_sq_one hsq (by linarith : 1 < 1 + δ)
        have h0 := hLandau q (1 : DirichletCharacter ℂ q) (t := 0) hδ hδle1 ∅ (by simp)
        have h1 := hLandau q χ (t := 0) hδ hδle1 ({ρ, star ρ} : Finset ℂ) (by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact ⟨hzero, hdisk1⟩
          · rw [mem_singleton.mp hz']; exact ⟨hzero_conj, hdisk2⟩)
        simp only [sum_empty, sub_zero, sum_pair hne.symm] at h0 h1
        have hp0 := pole_re_at_zero_le (1 : DirichletCharacter ℂ q) hδ
        have hp1 : (principalFlag χ / (line (1 + δ) 0 - 1)).re = 0 := by
          simp [principalFlag, hχ1]
        have hline_real : line (1 + δ) 0 = ((1 + δ : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [line]
        rw [hline_real] at h0 h1 hp0 hp1
        have hrec_pair (z : ℂ) (hz_re : z.re = ρ.re) (hz_im : |z.im| ≤ δ / 2) :
            (256 / 353 : ℝ) / δ ≤ ((1 : ℂ) / (((1 + δ : ℝ) : ℂ) - z)).re := by
          rw [re_recip_sub_eq]
          simp only [Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_sq, hz_re]
          have hnum : δ ≤ 1 + δ - ρ.re := by linarith only [hβ1']
          have hnum_up : 1 + δ - ρ.re ≤ (17 / 16 : ℝ) * δ := by linarith only [hgap]
          have him_sq : z.im ^ 2 ≤ (δ / 2) ^ 2 := by
            simpa only [sq_abs] using sq_le_sq' (by linarith only [abs_nonneg z.im, hz_im]) hz_im
          have hden_pos : 0 < (1 + δ - ρ.re) ^ 2 + z.im ^ 2 := by nlinarith only [hnum, hδ]
          have hden_up : (1 + δ - ρ.re) ^ 2 + z.im ^ 2 ≤ (353 / 256 : ℝ) * δ ^ 2 := by
            nlinarith only [hnum, hnum_up, him_sq, hδ]
          rw [div_le_div_iff₀ hδ hden_pos]
          nlinarith only [hnum, hden_up, hδ]
        have hr1 := hrec_pair ρ rfl him.le
        have hr2 := hrec_pair (star ρ) (by simp) (by simpa only [Complex.star_def, Complex.conj_im, abs_neg] using him.le)
        have hsum : 0 ≤ 2 * (A * H) + 1 / δ - 2 * ((256 / 353 : ℝ) / δ) := by
          linarith only [hpos, h0, h1, hp0, hp1, hlog0, hr1, hr2]
        have hmul : (2 * (A * H) + 1 / δ - 2 * ((256 / 353 : ℝ) / δ)) * δ =
            2 * (A * H * δ) + 1 - 512 / 353 := by
          field_simp [hδ.ne']; ring
        nlinarith only [mul_nonneg hsum hδ.le, hmul, hsmall]
  · have hpos := logDerivative_three_nonneg χ (by linarith : 1 < 1 + δ) ρ.im
    have h0 := hLandau q (1 : DirichletCharacter ℂ q) (t := 0) hδ hδle1 ∅ (by simp)
    have h1 := hLandau q χ (t := ρ.im) hδ hδle1 {ρ} (by
      intro z hz; rw [mem_singleton.mp hz]; exact ⟨hzero, same_height_disk_le hβhalf hβ1'.le⟩)
    have h2 := hLandau q (χ ^ 2) (t := 2 * ρ.im) hδ hδle1 ∅ (by simp)
    simp only [sum_empty, sub_zero, sum_singleton] at h0 h1 h2
    have hp0 := pole_re_at_zero_le (1 : DirichletCharacter ℂ q) hδ
    have hp1 : (principalFlag χ / (line (1 + δ) ρ.im - 1)).re = 0 := by
      simp [principalFlag, hχ1]
    have hp2 : (principalFlag (χ ^ 2) / (line (1 + δ) (2 * ρ.im) - 1)).re = 0 := by
      simp [principalFlag, hsq]
    have hsum : 0 ≤ 9 * (A * H) + 3 * (1 / δ) - 4 * ((16 / 17 : ℝ) / δ) := by
      change 0 ≤ 3 * (-logDeriv (1 : DirichletCharacter ℂ q).LFunction (line (1 + δ) 0)).re +
        4 * (-logDeriv χ.LFunction (line (1 + δ) ρ.im)).re +
        (-logDeriv (χ ^ 2).LFunction (line (1 + δ) (2 * ρ.im))).re at hpos
      change (-logDeriv χ.LFunction (line (1 + δ) ρ.im)).re ≤
        A * H + (principalFlag χ / (line (1 + δ) ρ.im - 1)).re -
        (1 / (line (1 + δ) ρ.im - ρ)).re at h1
      linarith only [hpos, h0, h1, h2, hp0, hp1, hp2, hlog0, hlog2, hrec]
    have hmul : (9 * (A * H) + 3 * (1 / δ) - 4 * ((16 / 17 : ℝ) / δ)) * δ =
        9 * (A * H * δ) + 3 - 4 * (16 / 17) := by
      field_simp [hδ.ne']
    nlinarith only [mul_nonneg hsum hδ.le, hmul, hsmall]

end ZeroFree

/-! ### Section 2: Uniform Zero-Weight Tails and Smoothed Prime Sum Explicit Approximation -/

section ExplicitAndZeroTail

open Goldbach GoldbachZeroFree GoldbachSmoothing GoldbachTwistedMellin
open GoldbachSmoothWindow GoldbachSmoothMellin GoldbachZeroStrip
open GoldbachCorrectionBands GoldbachDensitySlices GoldbachTypeII
open GoldbachPintzScales GoldbachPintzFamily GoldbachPrincipalPintz
open GoldbachPrincipalDensity

private noncomputable def nearZeros {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) : Finset ℂ :=
  densityZeros χ (1 - loss) T

private theorem logHeight_le_of_bounds {q : ℕ} {t Q T : ℝ}
    (hq : (q : ℝ) ≤ Q) (ht : |t| ≤ T) (hQ : 1 ≤ Q) (hT : 1 ≤ T) :
    logHeight q t ≤ Real.log (6 * Q * T) := by
  unfold logHeight
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.log_zero]
    exact Real.log_nonneg (by nlinarith)
  · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    apply Real.log_le_log (by positivity)
    nlinarith

set_option maxHeartbeats 800000 in
private theorem principal_zero_tail_small {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 1000000 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ᶠ M : ℝ in atTop,
        (∑ z ∈ nearZeros (1 : DirichletCharacter ℂ 1) (M ^ (12 * η)),
          (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) *
            M ^ (z.re - 1)) ≤ ε := by
  obtain ⟨c₁, hc₁, hPrinc⟩ := principal_logarithmic_zero_free
  obtain ⟨D, H₀, hD, hTail⟩ := principal_first_power_eventually (K := 5000) (by norm_num)
  obtain ⟨C, hC, hDens⟩ := zeta_selected_density_scale_thirteen
  let Lneed : ℝ := max 1 (-(12500 / 77 : ℝ) * Real.log (ε / (4 * D)))
  have hLneed : 0 < Lneed := zero_lt_one.trans_le (le_max_left _ _)
  let η₀ : ℝ := min (1 / 1000000) (c₁ / (20 * Lneed))
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity
  refine ⟨η₀, hη₀, min_le_left _ _, ?_⟩
  intro η hη hηle
  have hη_small : η ≤ 1 / 1000000 := hηle.trans (min_le_left _ _)
  have hη_L : Lneed ≤ c₁ / (20 * η) := by
    have h1 : η ≤ c₁ / (20 * Lneed) := hηle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hTailBound : D * Real.exp (-((77 / 12500 : ℝ) * (c₁ / (20 * η)))) ≤ ε / 2 := by
    have hL1 : -(12500 / 77 : ℝ) * Real.log (ε / (4 * D)) ≤ c₁ / (20 * η) :=
      (le_max_right _ _).trans hη_L
    have hexp : -((77 / 12500 : ℝ) * (c₁ / (20 * η))) ≤ Real.log (ε / (4 * D)) := by
      linarith
    calc
      D * Real.exp (-((77 / 12500 : ℝ) * (c₁ / (20 * η))))
          ≤ D * Real.exp (Real.log (ε / (4 * D))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hD.le
      _ = D * (ε / (4 * D)) := by rw [Real.exp_log (by positivity)]
      _ = ε / 4 := by field_simp [hD.ne']
      _ ≤ ε / 2 := by linarith
  have hT_gt : ∀ᶠ M : ℝ in atTop, max 1 H₀ ≤ M ^ (12 * η) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 12 * η)).eventually_ge_atTop (max 1 H₀)
  have hM_six : ∀ᶠ M : ℝ in atTop, (6 : ℝ) ≤ M ^ (8 * η) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 8 * η)).eventually_ge_atTop 6
  have hLogRatio : ∀ᶠ M : ℝ in atTop,
      (C * Real.exp 1 / (1 - Real.exp (-(3 / 500 : ℝ)))) *
        (1 + Real.log M) ^ 13 * (Real.log M) ^ (-(30 : ℝ)) ≤ ε / 2 := by
    have hlim : Tendsto (fun u : ℝ => (1 + u) ^ 13 * u ^ (-(30 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (2 : ℝ) ^ 13 * u ^ (-(17 : ℝ))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 17)).const_mul ((2 : ℝ) ^ 13)
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := zero_lt_one.trans_le hu
        have hle : (1 + u) ^ 13 ≤ (2 * u) ^ 13 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 13
        calc
          (1 + u) ^ 13 * u ^ (-(30 : ℝ))
              ≤ (2 * u) ^ 13 * u ^ (-(30 : ℝ)) :=
                mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu0.le _)
          _ = (2 : ℝ) ^ 13 * (u ^ (13 : ℝ) * u ^ (-(30 : ℝ))) := by
                rw [mul_pow, ← Real.rpow_natCast u 13]; ring
          _ = (2 : ℝ) ^ 13 * u ^ (-(17 : ℝ)) := by
                rw [← Real.rpow_add hu0]; norm_num
    have hlim2 := (hlim.const_mul (C * Real.exp 1 / (1 - Real.exp (-(3 / 500 : ℝ))))).comp
      Real.tendsto_log_atTop
    rw [mul_zero] at hlim2
    filter_upwards [hlim2.eventually (gt_mem_nhds (half_pos hε))] with M hM
    simpa only [Function.comp_apply, mul_assoc] using hM.le
  filter_upwards [hTail, hT_gt, hM_six, hLogRatio, eventually_ge_atTop (Real.exp (Real.exp 4))]
    with M hTmain hTge hMsix hLsmall hMbig
  have he4 : (4 : ℝ) < Real.exp 4 := by
    have := Real.add_one_lt_exp (show (4 : ℝ) ≠ 0 by norm_num)
    linarith
  have hMgt4 : (4 : ℝ) < M := by
    have h1 := Real.add_one_lt_exp (show Real.exp 4 ≠ 0 by positivity)
    linarith
  have hM1 : (1 : ℝ) < M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogM_ge : (4 : ℝ) ≤ Real.log M := by
    have h1 : Real.log (Real.exp (Real.exp 4)) ≤ Real.log M :=
      Real.log_le_log (Real.exp_pos _) hMbig
    rw [Real.log_exp] at h1
    linarith
  have hlogM0 : 0 < Real.log M := by linarith
  have hllM : (1 : ℝ) ≤ Real.log (Real.log M) := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log (Real.log M) :=
      Real.log_le_log (Real.exp_pos 1) (by
        have := Real.exp_one_lt_d9
        linarith)
    rwa [Real.log_exp] at h1
  let T₀ : ℝ := M ^ (12 * η)
  have hT1 : 1 ≤ T₀ := (le_max_left 1 H₀).trans hTge
  have hTH₀ : H₀ ≤ T₀ + 1 := by linarith [(le_max_right 1 H₀).trans hTge]
  have hT_le_M : T₀ + 1 ≤ M := by
    have hpow : T₀ ≤ M ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
    have hsq : M ^ (1 / 2 : ℝ) + 1 ≤ M := by
      have hr : Real.sqrt M ≤ M / 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith
      rw [← Real.sqrt_eq_rpow]
      linarith
    linarith
  have hT4 : (T₀ + 1) ^ 4 ≤ (2 : ℝ) ^ 32 * M ^ (123 / 125 : ℝ) := by
    have h1 : T₀ + 1 ≤ 2 * T₀ := by linarith
    have h2 : (T₀ + 1) ^ 4 ≤ 16 * M ^ (48 * η) := by
      calc
        (T₀ + 1) ^ 4 ≤ (2 * T₀) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = 16 * (M ^ (12 * η)) ^ 4 := by ring
        _ = 16 * M ^ (48 * η) := by
            rw [← Real.rpow_mul_natCast hM0.le]; congr 2; ring
    have h3 : M ^ (48 * η) ≤ M ^ (123 / 125 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    nlinarith [Real.rpow_nonneg hM0.le (123 / 125 : ℝ)]
  let Z := nearZeros (1 : DirichletCharacter ℂ 1) T₀
  let Pnear (ρ : ℂ) : Prop := 1 - ρ.re < 5000 * Real.log (Real.log M) / Real.log M
  let Za := Z.filter Pnear
  let Zb := Z.filter (fun ρ => ¬ Pnear ρ)
  have hsplit : (∑ z ∈ Z, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) * M ^ (z.re - 1)) =
      (∑ z ∈ Za, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) * M ^ (z.re - 1)) +
      (∑ z ∈ Zb, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) * M ^ (z.re - 1)) :=
    (sum_filter_add_sum_filter_not Z Pnear _).symm
  rw [hsplit]
  have hZa_bound : (∑ z ∈ Za, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) * M ^ (z.re - 1)) ≤ ε / 2 := by
    let L : ℝ := c₁ / (20 * η)
    have hL0 : 0 ≤ L := by dsimp only [L]; positivity
    have hZa_filt : Za.filter (fun ρ => L ≤ (1 - ρ.re) * Real.log M) = Za := by
      apply filter_eq_self.mpr
      intro ρ hρ
      have hmem := mem_densityZeros.mp (mem_filter.mp hρ).1
      have hlogH : logHeight 1 ρ.im ≤ 20 * η * Real.log M := by
        have h1 : logHeight 1 ρ.im ≤ Real.log (6 * 1 * T₀) :=
          logHeight_le_of_bounds le_rfl hmem.2.2.1 le_rfl hT1
        have h2 : 6 * 1 * T₀ ≤ M ^ (20 * η) := by
          calc
            6 * 1 * T₀ = 6 * M ^ (12 * η) := by ring
            _ ≤ M ^ (8 * η) * M ^ (12 * η) := mul_le_mul_of_nonneg_right hMsix (by positivity)
            _ = M ^ (20 * η) := by rw [← Real.rpow_add hM0]; congr 1; ring
        calc
          logHeight 1 ρ.im ≤ Real.log (6 * 1 * T₀) := h1
          _ ≤ Real.log (M ^ (20 * η)) := Real.log_le_log (by positivity) h2
          _ = 20 * η * Real.log M := Real.log_rpow hM0 _
      have hgap : c₁ / logHeight 1 ρ.im ≤ 1 - ρ.re := by
        by_contra hlt
        push_neg at hlt
        exact hPrinc ρ (by linarith) hmem.2.2.2
      have hHpos : 0 < logHeight 1 ρ.im := zero_lt_one.trans_le (logHeight_ge_one 1 ρ.im)
      have hdiv : c₁ / (20 * η * Real.log M) ≤ c₁ / logHeight 1 ρ.im :=
        div_le_div_of_nonneg_left hc₁.le hHpos hlogH
      have h1 : c₁ / (20 * η * Real.log M) ≤ 1 - ρ.re := hdiv.trans hgap
      have h2 := (div_le_iff₀ (by positivity : 0 < 20 * η * Real.log M)).mp h1
      rw [show L = c₁ / (20 * η) from rfl, div_le_iff₀ (by positivity)]
      linarith
    rw [← hZa_filt]
    refine (hTmain hT1 hL0 hTH₀ hT_le_M hT4 Za (fun ρ hρ => ?_)).trans hTailBound
    have h1 := mem_filter.mp hρ
    have h2 := mem_densityZeros.mp h1.1
    exact ⟨h2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
  have hZb_bound : (∑ z ∈ Zb, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℝ) * M ^ (z.re - 1)) ≤ ε / 2 := by
    let Xd : ℝ := M ^ (1 / 2 : ℝ)
    have hXd_pos : 0 < Xd := Real.rpow_pos_of_pos hM0 _
    have hXd2 : (2 : ℝ) ≤ Xd := by
      rw [show Xd = Real.sqrt M by exact (Real.sqrt_eq_rpow M).symm]
      exact (Real.le_sqrt (by norm_num) hM0.le).mpr (by linarith)
    have hT_Xd : T₀ + 1 ≤ 1024 * Xd ^ (497 / 1000 : ℝ) := by
      have h1 : T₀ + 1 ≤ 2 * M ^ (12 * η) := by linarith
      have h2 : M ^ (12 * η) ≤ M ^ (497 / 2000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
      have h3 : Xd ^ (497 / 1000 : ℝ) = M ^ (497 / 2000 : ℝ) := by
        dsimp only [Xd]; rw [← Real.rpow_mul hM0.le]; norm_num
      rw [h3]
      nlinarith [Real.rpow_nonneg hM0.le (497 / 2000 : ℝ)]
    let bkt (ρ : ℂ) : ℕ := ⌊(1 - ρ.re) * Real.log M⌋₊
    let k₀ : ℕ := ⌊5000 * Real.log (Real.log M)⌋₊
    let Kmax : ℕ := ⌈loss * Real.log M⌉₊ + 1
    have hmaps : (Zb : Set ℂ).MapsTo bkt (Finset.Ico k₀ Kmax) := by
      intro ρ hρ
      have h1 := mem_filter.mp hρ
      have h2 := mem_densityZeros.mp h1.1
      have hnot : 5000 * Real.log (Real.log M) / Real.log M ≤ 1 - ρ.re := not_lt.mp h1.2
      have hlo : 5000 * Real.log (Real.log M) ≤ (1 - ρ.re) * Real.log M :=
        (div_le_iff₀ hlogM0).mp hnot
      have hhi : (1 - ρ.re) * Real.log M ≤ loss * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith [h2.1]) hlogM0.le
      refine Finset.mem_Ico.mpr ⟨Nat.floor_mono hlo, ?_⟩
      have hfl : (bkt ρ : ℝ) ≤ loss * Real.log M :=
        (Nat.floor_le (mul_nonneg (by linarith [h2.2.1]) hlogM0.le)).trans hhi
      have hceil : loss * Real.log M ≤ (⌈loss * Real.log M⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : (bkt ρ : ℝ) < (Kmax : ℝ) := by
        dsimp only [Kmax]; push_cast; linarith
      exact_mod_cast hlt
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep (k : ℕ) (hk : k ∈ Finset.Ico k₀ Kmax) :
        (∑ ρ ∈ Zb.filter (fun ρ => bkt ρ = k),
          (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ) * M ^ (ρ.re - 1)) ≤
        C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 * Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) := by
      let S := Zb.filter (fun ρ => bkt ρ = k)
      by_cases hSne : S = ∅
      · change (∑ ρ ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ) *
            M ^ (ρ.re - 1)) ≤ _
        rw [hSne, sum_empty]; positivity
      have hpow_le (ρ : ℂ) (hρ : ρ ∈ S) : M ^ (ρ.re - 1) ≤ Real.exp (-(k : ℝ)) := by
        have hfl : (k : ℝ) ≤ (1 - ρ.re) * Real.log M := by
          rw [← (mem_filter.mp hρ).2]
          exact Nat.floor_le (mul_nonneg (by linarith [(mem_densityZeros.mp (mem_filter.mp (mem_filter.mp hρ).1).1).2.1]) hlogM0.le)
        rw [Real.rpow_def_of_pos hM0]
        exact Real.exp_le_exp.mpr (by linarith)
      let σ : ℝ := max (3 / 4 : ℝ) (1 - ((k : ℝ) + 1) / Real.log M)
      have hσ_lo : (3 / 4 : ℝ) ≤ σ := le_max_left _ _
      have hσ_hi : σ ≤ 1 := max_le (by norm_num) (by
        have : 0 ≤ ((k : ℝ) + 1) / Real.log M := by positivity
        linarith)
      have hS_cond (ρ : ℂ) (hρ : ρ ∈ S) :
          σ ≤ ρ.re ∧ |ρ.im| ≤ T₀ ∧ regularizedL (1 : DirichletCharacter ℂ 1) ρ = 0 := by
        have hm := mem_densityZeros.mp (mem_filter.mp (mem_filter.mp hρ).1).1
        refine ⟨?_, hm.2.2.1, hm.2.2.2⟩
        apply max_le
        · unfold loss at hm; linarith [hm.1]
        · have hlt : (1 - ρ.re) * Real.log M < (k : ℝ) + 1 := by
            rw [← (mem_filter.mp hρ).2]
            exact Nat.lt_floor_add_one _
          have hdiv := (lt_div_iff₀ hlogM0).mpr hlt
          linarith
      have hcnt := hDens hXd2 (by positivity) hT_Xd hσ_lo hσ_hi S hS_cond
      have h1mσ : 1 - σ ≤ ((k : ℝ) + 1) / Real.log M := by
        have : 1 - ((k : ℝ) + 1) / Real.log M ≤ σ := le_max_right _ _
        linarith
      have hlogXd : Real.log Xd ≤ Real.log M := by
        dsimp only [Xd]; rw [Real.log_rpow hM0]; linarith
      have hXd_pow : Xd ^ (2 * (497 / 500 : ℝ) * (1 - σ)) ≤
          Real.exp (497 / 500 : ℝ) * Real.exp ((497 / 500 : ℝ) * (k : ℝ)) := by
        dsimp only [Xd]
        rw [← Real.rpow_mul hM0.le, Real.rpow_def_of_pos hM0, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul : (1 - σ) * Real.log M ≤ (k : ℝ) + 1 := (le_div_iff₀ hlogM0).mp h1mσ
        nlinarith
      calc
        (∑ ρ ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ) * M ^ (ρ.re - 1))
            ≤ ∑ ρ ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ) * Real.exp (-(k : ℝ)) :=
              sum_le_sum (fun ρ hρ => mul_le_mul_of_nonneg_left (hpow_le ρ hρ) (Nat.cast_nonneg _))
        _ = (∑ ρ ∈ S, (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ)) * Real.exp (-(k : ℝ)) :=
              (sum_mul _ _ _).symm
        _ ≤ (C * (1 + Real.log Xd) ^ 13 * Xd ^ (2 * (497 / 500 : ℝ) * (1 - σ))) * Real.exp (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Real.exp_pos _).le
        _ ≤ (C * (1 + Real.log M) ^ 13 * (Real.exp (497 / 500 : ℝ) * Real.exp ((497 / 500 : ℝ) * (k : ℝ)))) *
              Real.exp (-(k : ℝ)) := by
              have h1logXd : 0 ≤ 1 + Real.log Xd := by
                have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ Xd)
                linarith
              gcongr
        _ = C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 * Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) := by
              have hexp : Real.exp ((497 / 500 : ℝ) * (k : ℝ)) * Real.exp (-(k : ℝ)) =
                  Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc
                _ = C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 *
                      (Real.exp ((497 / 500 : ℝ) * (k : ℝ)) * Real.exp (-(k : ℝ))) := by ring
                _ = _ := by rw [hexp]
    have hgeom : (∑ k ∈ Finset.Ico k₀ Kmax, Real.exp (-(3 / 500 : ℝ) * (k : ℝ))) ≤
        Real.exp (-(3 / 500 : ℝ) * (k₀ : ℝ)) / (1 - Real.exp (-(3 / 500 : ℝ))) := by
      let r : ℝ := Real.exp (-(3 / 500 : ℝ))
      have hr0 : 0 < r := Real.exp_pos _
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hterm (k : ℕ) : Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) = r ^ k := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      simp_rw [hterm]
      by_cases hle : k₀ ≤ Kmax
      · have heq : Finset.Ico k₀ Kmax = (Finset.range (Kmax - k₀)).map (addLeftEmbedding k₀) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨x - k₀, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [heq, Finset.sum_map]
        simp only [addLeftEmbedding_apply, pow_add, ← Finset.mul_sum]
        have hgs := geom_sum_eq hr1.ne (Kmax - k₀)
        have hsum_le : (∑ j ∈ Finset.range (Kmax - k₀), r ^ j) ≤ 1 / (1 - r) := by
          rw [hgs]
          have hnum : 1 - r ^ (Kmax - k₀) ≤ 1 := by linarith [pow_nonneg hr0.le (Kmax - k₀)]
          have h1mr : 0 < 1 - r := sub_pos.mpr hr1
          rw [show (r ^ (Kmax - k₀) - 1) / (r - 1) = (1 - r ^ (Kmax - k₀)) / (1 - r) by
            field_simp [h1mr.ne', (show r - 1 ≠ 0 by linarith)]; ring]
          exact div_le_div_of_nonneg_right hnum h1mr.le
        calc
          r ^ k₀ * ∑ j ∈ Finset.range (Kmax - k₀), r ^ j
              ≤ r ^ k₀ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hr0.le _)
          _ = r ^ k₀ / (1 - r) := by ring
      · have hempty : Finset.Ico k₀ Kmax = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, sum_empty]
        exact div_nonneg (pow_nonneg hr0.le _) (sub_pos.mpr hr1).le
    have hk0_pow : Real.exp (-(3 / 500 : ℝ) * (k₀ : ℝ)) ≤
        Real.exp (3 / 500 : ℝ) * (Real.log M) ^ (-(30 : ℝ)) := by
      have hk0_ge : 5000 * Real.log (Real.log M) - 1 ≤ (k₀ : ℝ) := by
        have := Nat.lt_floor_add_one (5000 * Real.log (Real.log M))
        dsimp only [k₀]; linarith
      rw [Real.rpow_def_of_pos hlogM0, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hden_pos : 0 < 1 - Real.exp (-(3 / 500 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    calc
      (∑ k ∈ Finset.Ico k₀ Kmax, ∑ ρ ∈ Zb.filter (fun ρ => bkt ρ = k),
          (analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) ρ : ℝ) * M ^ (ρ.re - 1))
          ≤ ∑ k ∈ Finset.Ico k₀ Kmax,
              C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 * Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) :=
            sum_le_sum hstep
      _ = C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 *
            ∑ k ∈ Finset.Ico k₀ Kmax, Real.exp (-(3 / 500 : ℝ) * (k : ℝ)) := by
            rw [← mul_sum]
      _ ≤ C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 *
            (Real.exp (-(3 / 500 : ℝ) * (k₀ : ℝ)) / (1 - Real.exp (-(3 / 500 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ C * Real.exp (497 / 500 : ℝ) * (1 + Real.log M) ^ 13 *
            (Real.exp (3 / 500 : ℝ) * (Real.log M) ^ (-(30 : ℝ)) / (1 - Real.exp (-(3 / 500 : ℝ)))) := by
            gcongr
      _ = (C * Real.exp 1 / (1 - Real.exp (-(3 / 500 : ℝ)))) *
            (1 + Real.log M) ^ 13 * (Real.log M) ^ (-(30 : ℝ)) := by
            have hexp1 : Real.exp (497 / 500 : ℝ) * Real.exp (3 / 500 : ℝ) = Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            calc
              _ = (C * (Real.exp (497 / 500 : ℝ) * Real.exp (3 / 500 : ℝ)) /
                    (1 - Real.exp (-(3 / 500 : ℝ)))) *
                    (1 + Real.log M) ^ 13 * (Real.log M) ^ (-(30 : ℝ)) := by ring
              _ = _ := by rw [hexp1]
      _ ≤ ε / 2 := hLsmall
  linarith

private theorem nonprincipal_zero_tail_small {ε : ℝ} (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 1000000 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ᶠ M : ℝ in atTop,
        (∑ r ∈ familyZeroTags ⌊M ^ (2 * η)⌋₊ (1 - loss) (M ^ (12 * η)),
          (order r : ℝ) * M ^ (r.2.re - 1)) ≤ ε := by
  obtain ⟨c₀, hc₀, hZF⟩ := primitive_dirichlet_zero_free
  obtain ⟨C, hC, hCount⟩ := nonprincipal_logfree_density
  obtain ⟨D, hD, hTail⟩ := nonprincipal_first_power_tail_of_density hC hCount
  let Lneed : ℝ := max 1 (-(12500 / 77 : ℝ) * Real.log (ε / (2 * D)))
  have hLneed : 0 < Lneed := zero_lt_one.trans_le (le_max_left _ _)
  let η₀ : ℝ := min (1 / 1000000) (c₀ / (20 * Lneed))
  have hη₀ : 0 < η₀ := by dsimp only [η₀]; positivity
  refine ⟨η₀, hη₀, min_le_left _ _, ?_⟩
  intro η hη hηle
  have hη_small : η ≤ 1 / 1000000 := hηle.trans (min_le_left _ _)
  have hη_L : Lneed ≤ c₀ / (20 * η) := by
    have h1 : η ≤ c₀ / (20 * Lneed) := hηle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hTailBound : D * Real.exp (-((77 / 12500 : ℝ) * (c₀ / (20 * η)))) ≤ ε := by
    have hL1 : -(12500 / 77 : ℝ) * Real.log (ε / (2 * D)) ≤ c₀ / (20 * η) :=
      (le_max_right _ _).trans hη_L
    have hexp : -((77 / 12500 : ℝ) * (c₀ / (20 * η))) ≤ Real.log (ε / (2 * D)) := by linarith
    calc
      D * Real.exp (-((77 / 12500 : ℝ) * (c₀ / (20 * η))))
          ≤ D * Real.exp (Real.log (ε / (2 * D))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hD.le
      _ = D * (ε / (2 * D)) := by rw [Real.exp_log (by positivity)]
      _ = ε / 2 := by field_simp [hD.ne']
      _ ≤ ε := by linarith
  have hQ_ge : ∀ᶠ M : ℝ in atTop, (6 : ℝ) ≤ M ^ (2 * η) :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 2 * η)).eventually_ge_atTop 6
  filter_upwards [hQ_ge, eventually_ge_atTop (16 : ℝ)] with M hQge hM16
  have hM1 : (1 : ℝ) < M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  let Q : ℕ := ⌊M ^ (2 * η)⌋₊
  let T₀ : ℝ := M ^ (12 * η)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ M ^ (2 * η) := by linarith
    exact Nat.le_floor this
  have hQR : (Q : ℝ) ≤ M ^ (2 * η) := Nat.floor_le (by positivity)
  have hT1 : 1 ≤ T₀ := Real.one_le_rpow hM1.le (by positivity)
  have hBase : (Q : ℝ) ^ 3 * (T₀ + 1) ^ 4 ≤ (2 : ℝ) ^ 32 * M ^ (123 / 125 : ℝ) := by
    have h1 : (Q : ℝ) ^ 3 ≤ M ^ (6 * η) := by
      calc
        (Q : ℝ) ^ 3 ≤ (M ^ (2 * η)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQR 3
        _ = M ^ (6 * η) := by rw [← Real.rpow_mul_natCast hM0.le]; congr 1; ring
    have h2 : (T₀ + 1) ^ 4 ≤ 16 * M ^ (48 * η) := by
      calc
        (T₀ + 1) ^ 4 ≤ (2 * T₀) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = 16 * (M ^ (12 * η)) ^ 4 := by ring
        _ = 16 * M ^ (48 * η) := by rw [← Real.rpow_mul_natCast hM0.le]; congr 2; ring
    have h3 : M ^ (54 * η) ≤ M ^ (123 / 125 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
    calc
      (Q : ℝ) ^ 3 * (T₀ + 1) ^ 4
          ≤ M ^ (6 * η) * (16 * M ^ (48 * η)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 16 * (M ^ (6 * η) * M ^ (48 * η)) := by ring
      _ = 16 * M ^ (54 * η) := by rw [← Real.rpow_add hM0]; congr 2; ring
      _ ≤ (2 : ℝ) ^ 32 * M ^ (123 / 125 : ℝ) := by
            have : (16 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
            nlinarith [Real.rpow_nonneg hM0.le (123 / 125 : ℝ)]
  let L : ℝ := c₀ / (20 * η)
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  let Z := familyZeroTags Q (1 - loss) T₀
  have hZ_filt : Z.filter (fun r => L ≤ (1 - r.2.re) * Real.log M) = Z := by
    apply filter_eq_self.mpr
    intro r hr
    obtain ⟨hfam, hdz⟩ := mem_sigma.mp hr
    have hprim : r.1.2.IsPrimitive := (mem_primitiveNonprincipalFamily.mp hfam).1
    have hmem := mem_densityZeros.mp hdz
    have hqle : ((r.1.1.val + 1 : ℕ) : ℝ) ≤ M ^ (2 * η) := by
      have : r.1.1.val + 1 ≤ Q := r.1.1.isLt
      exact (Nat.cast_le.mpr this).trans hQR
    have hlogH : logHeight (r.1.1.val + 1) r.2.im ≤ 20 * η * Real.log M := by
      have h1 : logHeight (r.1.1.val + 1) r.2.im ≤ Real.log (6 * M ^ (2 * η) * T₀) :=
        logHeight_le_of_bounds hqle hmem.2.2.1 (by linarith) hT1
      have h2 : 6 * M ^ (2 * η) * T₀ ≤ M ^ (20 * η) := by
        calc
          6 * M ^ (2 * η) * T₀
              ≤ M ^ (2 * η) * M ^ (2 * η) * M ^ (12 * η) := by
                have := mul_le_mul_of_nonneg_right hQge (by positivity : 0 ≤ M ^ (2 * η) * T₀)
                linarith
          _ = M ^ (16 * η) := by
                rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]; congr 1; ring
          _ ≤ M ^ (20 * η) := Real.rpow_le_rpow_of_exponent_le hM1.le (by linarith)
      calc
        logHeight (r.1.1.val + 1) r.2.im ≤ Real.log (6 * M ^ (2 * η) * T₀) := h1
        _ ≤ Real.log (M ^ (20 * η)) := Real.log_le_log (by positivity) h2
        _ = 20 * η * Real.log M := Real.log_rpow hM0 _
    have hgap : c₀ / logHeight (r.1.1.val + 1) r.2.im ≤ 1 - r.2.re := by
      by_contra hlt
      push Not at hlt
      exact hZF (r.1.1.val + 1) r.1.2 hprim r.2 (by linarith) hmem.2.2.2
    have hHpos : 0 < logHeight (r.1.1.val + 1) r.2.im :=
      zero_lt_one.trans_le (logHeight_ge_one (r.1.1.val + 1) r.2.im)
    have hdiv : c₀ / (20 * η * Real.log M) ≤ c₀ / logHeight (r.1.1.val + 1) r.2.im :=
      div_le_div_of_nonneg_left hc₀.le hHpos hlogH
    have h1 : c₀ / (20 * η * Real.log M) ≤ 1 - r.2.re := hdiv.trans hgap
    have hlogM0 : 0 < Real.log M := Real.log_pos hM1
    have h2 := (div_le_iff₀ (by positivity : 0 < 20 * η * Real.log M)).mp h1
    rw [show L = c₀ / (20 * η) from rfl, div_le_iff₀ (by positivity)]
    linarith
  change (∑ r ∈ Z, (order r : ℝ) * M ^ (r.2.re - 1)) ≤ ε
  rw [← hZ_filt]
  exact (hTail Q hQ1 hM1 (by positivity) hL0 hBase Z Finset.Subset.rfl).trans hTailBound

end ExplicitAndZeroTail

section SmoothExplicit

open Goldbach GoldbachZeroFree GoldbachSmoothing GoldbachTwistedMellin
open GoldbachSmoothWindow GoldbachSmoothMellin GoldbachZeroStrip
open GoldbachCorrectionBands GoldbachDensitySlices GoldbachTypeII
open GoldbachPintzScales GoldbachNarrowMajor

private theorem weightedTransform_eq_taper {M : ℕ} (hM : 2 ≤ M) (β : ℝ) (s : ℂ) :
    weightedTransform M (2 * M - 1) β (fun k => (scaledWeight (M : ℝ) (k : ℝ) : ℂ)) s =
      weightedTaperTransform M (2 * M - 1) (fun k => scaledWeight (M : ℝ) (k : ℝ)) β s := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h2M : scaledWeight (M : ℝ) ((2 * M : ℕ) : ℝ) = 0 := by
    unfold scaledWeight
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hM0.ne']
    exact weight_zero (Or.inr (by norm_num))
  unfold weightedTransform abelWeight weightedTaperTransform
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hset : Finset.Ico (M + 1) (2 * M - 1 + 1) = insert (2 * M - 1) (Finset.Ioc M (2 * M - 1 - 1)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnotmem : 2 * M - 1 ∉ Finset.Ioc M (2 * M - 1 - 1) := by
    simp only [Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert hnotmem]
  have hlast : 2 * M - 1 + 1 = 2 * M := by omega
  have h1 : (((scaledWeight (M : ℝ) ((2 * M - 1 : ℕ) : ℝ) -
      scaledWeight (M : ℝ) (((2 * M - 1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) =
      (scaledWeight (M : ℝ) ((2 * M - 1 : ℕ) : ℝ) : ℂ) := by
    rw [hlast, h2M, sub_zero]
  rw [h1]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem abelVariation_scaledWeight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      abelVariation M (2 * M - 1) (fun k => (scaledWeight (M : ℝ) (k : ℝ) : ℂ)) ≤ C := by
  obtain ⟨K, hK0, hK⟩ := weight_derivative_bound 1
  refine ⟨1 + K + 1, by linarith, ?_⟩
  intro M hM
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hderiv : ∀ t : ℝ, ‖deriv weight t‖ ≤ K := by
    intro t
    have h := hK t
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
  have hdiff (j : ℕ) :
      ‖(scaledWeight (M : ℝ) (j : ℝ) : ℂ) - (scaledWeight (M : ℝ) (((j + 1 : ℕ) : ℝ)) : ℂ)‖ ≤
        K / (M : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real]
    unfold scaledWeight
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := (Set.univ : Set ℝ))
      (fun t _ => (weight_smooth (n := 1)).differentiable_one t)
      (fun t _ => hderiv t) convex_univ (mem_univ (((j + 1 : ℕ) : ℝ) / (M : ℝ)))
      (mem_univ ((j : ℝ) / (M : ℝ)))
    refine hmv.trans ?_
    have hsub : (j : ℝ) / (M : ℝ) - ((j + 1 : ℕ) : ℝ) / (M : ℝ) = -(1 / (M : ℝ)) := by
      push_cast; field_simp [hM0.ne']; ring
    rw [hsub, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hM0)]
    ring_nf; exact le_rfl
  unfold abelVariation
  have hwb : ‖(scaledWeight (M : ℝ) ((2 * M - 1 : ℕ) : ℝ) : ℂ)‖ ≤ 1 := by
    unfold scaledWeight
    rw [Complex.norm_real, Real.norm_of_nonneg (weight_range _).1]
    exact (weight_range _).2
  have hsum : (∑ j ∈ Finset.Ioc M (2 * M - 1 - 1),
      ‖(scaledWeight (M : ℝ) (j : ℝ) : ℂ) - (scaledWeight (M : ℝ) (((j + 1 : ℕ) : ℝ)) : ℂ)‖) ≤ K := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioc M (2 * M - 1 - 1), (K / (M : ℝ)) :=
            Finset.sum_le_sum (fun j _ => hdiff j)
      _ = ((Finset.Ioc M (2 * M - 1 - 1)).card : ℝ) * (K / (M : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (M : ℝ) * (K / (M : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Ioc]
            exact_mod_cast (show 2 * M - 1 - 1 - M ≤ M by omega)
      _ = K := by field_simp [hM0.ne']
  linarith

private theorem second_diff_scaledWeight_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 32 ≤ M →
      let w := fun k : ℕ => scaledWeight (M : ℝ) (k : ℝ)
      let d := fun k : ℕ => w (k + 1) - w k
      (∑ k ∈ Finset.Ico (M + 2) (2 * M), |d (k - 1) - d k|) ≤ C / (M : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := weight_derivative_bound 2
  refine ⟨K + 1, by linarith, ?_⟩
  intro M hM
  dsimp only
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hderiv2 : ∀ t : ℝ, ‖deriv (deriv weight) t‖ ≤ K := by
    intro t
    have h := hK t
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h
  have hstep (k : ℕ) (hk : k ∈ Finset.Ico (M + 2) (2 * M)) :
      |(scaledWeight (M : ℝ) (((k - 1 + 1 : ℕ) : ℝ)) - scaledWeight (M : ℝ) (((k - 1 : ℕ) : ℝ))) -
        (scaledWeight (M : ℝ) (((k + 1 : ℕ) : ℝ)) - scaledWeight (M : ℝ) ((k : ℝ)))| ≤
        K / (M : ℝ) ^ 2 := by
    let h : ℝ := 1 / (M : ℝ)
    let g : ℝ → ℝ := fun t => weight (t + h) - weight t
    have hg_diff : Differentiable ℝ g := fun t =>
      (((weight_smooth (n := 1)).differentiable_one (t + h)).comp t
        (differentiableAt_id.add (differentiableAt_const h))).sub
        ((weight_smooth (n := 1)).differentiable_one t)
    have hgd (t : ℝ) : ‖deriv g t‖ ≤ K * h := by
      have hd1 : HasDerivAt (fun x : ℝ => weight (x + h)) (deriv weight (t + h)) t := by
        have h1 := ((weight_smooth (n := 1)).differentiable_one (t + h)).hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ => x + h) 1 t := by
          simpa using (hasDerivAt_id t).add_const h
        simpa only [Function.comp_def, mul_one] using h1.comp t h2
      have hd2 : HasDerivAt weight (deriv weight t) t :=
        ((weight_smooth (n := 1)).differentiable_one t).hasDerivAt
      have hdg : deriv g t = deriv weight (t + h) - deriv weight t := (hd1.sub hd2).deriv
      rw [hdg]
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := (Set.univ : Set ℝ))
        (fun x _ => ((weight_smooth (n := 2)).differentiable_iteratedDeriv 1 (by norm_num) x).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun y => by simp [iteratedDeriv_succ, iteratedDeriv_zero])))
        (fun x _ => hderiv2 x) convex_univ (mem_univ t) (mem_univ (t + h))
      refine hmv.trans ?_
      rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity : 0 ≤ h)]
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    let x : ℝ := ((k - 1 : ℕ) : ℝ) / (M : ℝ)
    have hx1 : x + h = (k : ℝ) / (M : ℝ) := by
      dsimp only [x, h]
      have hkn : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
      field_simp [hM0.ne']
      linarith
    have hx2 : (k : ℝ) / (M : ℝ) + h = ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
      dsimp only [h]
      push_cast
      field_simp [hM0.ne']
    have heq : (scaledWeight (M : ℝ) (((k - 1 + 1 : ℕ) : ℝ)) - scaledWeight (M : ℝ) (((k - 1 : ℕ) : ℝ))) -
        (scaledWeight (M : ℝ) (((k + 1 : ℕ) : ℝ)) - scaledWeight (M : ℝ) ((k : ℝ))) =
        g x - g (x + h) := by
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      rw [hk']
      unfold scaledWeight g
      rw [hx1, hx2]
    rw [heq, ← Real.norm_eq_abs, norm_sub_rev]
    have hmv2 := Convex.norm_image_sub_le_of_norm_deriv_le (s := (Set.univ : Set ℝ))
      (fun t _ => hg_diff t) (fun t _ => hgd t) convex_univ (mem_univ x) (mem_univ (x + h))
    refine hmv2.trans ?_
    rw [add_sub_cancel_left, Real.norm_of_nonneg (by positivity : 0 ≤ h)]
    dsimp only [h]
    ring_nf
    exact le_rfl
  calc
    _ ≤ ∑ _k ∈ Finset.Ico (M + 2) (2 * M), (K / (M : ℝ) ^ 2) :=
          Finset.sum_le_sum hstep
    _ = ((Finset.Ico (M + 2) (2 * M)).card : ℝ) * (K / (M : ℝ) ^ 2) := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ) * (K / (M : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Ico]
          exact_mod_cast (show 2 * M - (M + 2) ≤ M by omega)
    _ = K / (M : ℝ) := by field_simp [hM0.ne']
    _ ≤ (K + 1) / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hM0.le

private theorem prime_power_diff_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {M : ℕ} (hM : 4 ≤ M) (β : ℝ) :
    ‖(∑ k ∈ Finset.Ioc M (2 * M - 1),
        (scaledWeight (M : ℝ) (k : ℝ) : ℂ) * (twistedCoefficient χ k * phase β k)) -
      (∑ p ∈ (Finset.Ioc M (2 * M - 1)).filter Nat.Prime,
        (scaledWeight (M : ℝ) (p : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℂ) * χ (p : ZMod d) * phase β p))‖ ≤
      4 * Real.sqrt (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 2 := by
  let f (k : ℕ) : ℂ := (scaledWeight (M : ℝ) (k : ℝ) : ℂ) * (twistedCoefficient χ k * phase β k)
  have hprime_eq (p : ℕ) (hp : p ∈ (Finset.Ioc M (2 * M - 1)).filter Nat.Prime) :
      f p = (scaledWeight (M : ℝ) (p : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℂ) * χ (p : ZMod d) * phase β p) := by
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    dsimp only [f]
    simp only [twistedCoefficient, Pi.mul_apply, ArithmeticFunction.vonMangoldt_apply_prime hpr]
    ring
  rw [← Finset.sum_congr rfl hprime_eq]
  have hsub : (∑ k ∈ Finset.Ioc M (2 * M - 1), f k) -
      (∑ k ∈ (Finset.Ioc M (2 * M - 1)).filter Nat.Prime, f k) =
      ∑ k ∈ (Finset.Ioc M (2 * M - 1)).filter (fun k => ¬ Nat.Prime k), f k := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.Ioc M (2 * M - 1)) Nat.Prime f
    rw [← hsp, add_sub_cancel_left]
  rw [hsub]
  let S := (Finset.Ioc M (2 * M - 1)).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hfilt : (∑ k ∈ (Finset.Ioc M (2 * M - 1)).filter (fun k => ¬ Nat.Prime k), f k) =
      ∑ k ∈ S, f k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hk hnot
      simp only [Finset.mem_filter] at hk
      have hnpp : ¬ IsPrimePow k := by
        intro hpp
        exact hnot (Finset.mem_filter.mpr ⟨hk.1, hk.2, hpp⟩)
      dsimp only [f]
      simp [twistedCoefficient, ArithmeticFunction.vonMangoldt_apply, hnpp]
  rw [hfilt]
  have hterm (k : ℕ) (hk : k ∈ S) : ‖f k‖ ≤ Real.log (2 * (M : ℝ)) := by
    have hk_le : k ≤ 2 * M := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2; omega
    have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1; omega
    dsimp only [f]
    unfold scaledWeight
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_range _).1,
      norm_phase, mul_one]
    simp only [twistedCoefficient, Pi.mul_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hw : weight ((k : ℝ) / (M : ℝ)) ≤ 1 := (weight_range _).2
    have hχ : ‖χ (k : ZMod d)‖ ≤ 1 := χ.norm_le_one _
    have hvm : ArithmeticFunction.vonMangoldt k ≤ Real.log (2 * (M : ℝ)) := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      exact Real.log_le_log (Nat.cast_pos.mpr hk_pos) (by exact_mod_cast hk_le)
    calc
      weight ((k : ℝ) / (M : ℝ)) * (‖χ (k : ZMod d)‖ * ArithmeticFunction.vonMangoldt k)
          ≤ 1 * (1 * Real.log (2 * (M : ℝ))) := by
            apply mul_le_mul hw _ (by positivity) zero_le_one
            exact mul_le_mul hχ hvm ArithmeticFunction.vonMangoldt_nonneg zero_le_one
      _ = Real.log (2 * (M : ℝ)) := by ring
  let Pset := Finset.Icc 2 (Nat.sqrt (2 * M))
  let Eset := Finset.Icc 2 (Nat.log 2 (2 * M) + 1)
  have hS_sub : S ⊆ (Pset ×ˢ Eset).image (fun pe => pe.1 ^ pe.2) := by
    intro k hk
    have hm := Finset.mem_filter.mp hk
    have hkle : k ≤ 2 * M := by have := (Finset.mem_Ioc.mp hm.1).2; omega
    obtain ⟨p, e, hp, he0, rfl⟩ := hm.2.2
    have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      rw [pow_one] at hm
      exact hm.2.1 hpN
    have hp_sq : p ^ 2 ≤ 2 * M := (Nat.pow_le_pow_right hpN.pos he2).trans hkle
    have hp_le : p ≤ Nat.sqrt (2 * M) := Nat.le_sqrt'.mpr (by simpa [sq] using hp_sq)
    have he_le : e ≤ Nat.log 2 (2 * M) + 1 := by
      have h2e : 2 ^ e ≤ 2 * M := (Nat.pow_le_pow_left hpN.two_le e).trans hkle
      have hle : e ≤ Nat.log 2 (2 * M) := Nat.le_log_of_pow_le (by decide) h2e
      omega
    exact Finset.mem_image.mpr ⟨(p, e),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpN.two_le, hp_le⟩,
        Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hcard_le : (S.card : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) * (2 * Real.log (2 * (M : ℝ)) + 2) := by
    have h1 : S.card ≤ Pset.card * Eset.card :=
      (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
    have hP : (Pset.card : ℝ) ≤ Real.sqrt (2 * (M : ℝ)) := by
      have hle : Pset.card ≤ Nat.sqrt (2 * M) := by dsimp only [Pset]; rw [Nat.card_Icc]; omega
      calc
        (Pset.card : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) := by exact_mod_cast hle
        _ ≤ Real.sqrt ((2 * M : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
        _ = Real.sqrt (2 * (M : ℝ)) := by push_cast; rfl
    have hE : (Eset.card : ℝ) ≤ 2 * Real.log (2 * (M : ℝ)) + 2 := by
      have hle : Eset.card ≤ Nat.log 2 (2 * M) + 1 := by dsimp only [Eset]; rw [Nat.card_Icc]; omega
      have hlog2 : (Nat.log 2 (2 * M) : ℝ) ≤ Real.log (2 * (M : ℝ)) / Real.log 2 := by
        rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * M)) ≤ 2 * (M : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * M ≠ 0)
        have hlg := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at hlg
      have h2inv : 1 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        linarith [Real.log_two_gt_d9]
      have hlog_nonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
      have hnat : (Nat.log 2 (2 * M) : ℝ) ≤ 2 * Real.log (2 * (M : ℝ)) := by
        calc
          (Nat.log 2 (2 * M) : ℝ) ≤ Real.log (2 * (M : ℝ)) / Real.log 2 := hlog2
          _ = Real.log (2 * (M : ℝ)) * (1 / Real.log 2) := by ring
          _ ≤ Real.log (2 * (M : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2inv hlog_nonneg
          _ = 2 * Real.log (2 * (M : ℝ)) := by ring
      calc
        (Eset.card : ℝ) ≤ (Nat.log 2 (2 * M) : ℝ) + 1 := by exact_mod_cast hle
        _ ≤ 2 * Real.log (2 * (M : ℝ)) + 2 := by linarith
    calc
      (S.card : ℝ) ≤ (Pset.card : ℝ) * (Eset.card : ℝ) := by exact_mod_cast h1
      _ ≤ Real.sqrt (2 * (M : ℝ)) * (2 * Real.log (2 * (M : ℝ)) + 2) :=
        mul_le_mul hP hE (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hlog_nonneg : 0 ≤ Real.log (2 * (M : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega))
  calc
    ‖∑ k ∈ S, f k‖ ≤ ∑ k ∈ S, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, Real.log (2 * (M : ℝ)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (2 * (M : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ (Real.sqrt (2 * (M : ℝ)) * (2 * Real.log (2 * (M : ℝ)) + 2)) * Real.log (2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le hlog_nonneg
    _ ≤ 4 * Real.sqrt (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (2 * (M : ℝ))]

private theorem sum_inv_sq_Icc_le {a b : ℕ} (ha : 2 ≤ a) :
    (∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.sum_empty]
    have ha1 : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
    positivity
  push Not at hab
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc a b) :
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    have hk2 : 2 ≤ k := ha.trans (Finset.mem_Icc.mp hk).1
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [show 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) by
      field_simp [hk1.ne', hk0.ne']; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : (∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) =
      1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
    have hrec : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1),
        (1 / (((a + j : ℕ) : ℝ) - 1) - 1 / ((a + j : ℕ) : ℝ))) =
        1 / ((a : ℝ) - 1) - 1 / ((a + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (((a + (m + 1) : ℕ) : ℝ) - 1) = ((a + m : ℕ) : ℝ) := by push_cast; ring
        rw [h1]
        ring
    have heq : Finset.Icc a b = (Finset.range (b - a + 1)).map (addLeftEmbedding a) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    rw [heq, Finset.sum_map]
    simpa only [addLeftEmbedding_apply, Nat.add_sub_of_le hab] using hrec (b - a)
  calc
    _ ≤ ∑ k ∈ Finset.Icc a b, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := Finset.sum_le_sum hterm
    _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := htel
    _ ≤ 1 / ((a : ℝ) - 1) := by linarith [show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]

private theorem sum_high_zeros_inv_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T₀ B : ℝ},
      4 ≤ T₀ → T₀ ≤ B →
      (∑ z ∈ (exceptionalZeros χ B).filter (fun z => T₀ < |z.im|),
        (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) ≤
        C * logHeight q (B + 2) / T₀ := by
  obtain ⟨Cs, hCs, hSlice⟩ := unconditional_right_slice_count
  refine ⟨8 * Cs, by positivity, ?_⟩
  intro q hq χ T₀ B hT₀ hTB
  let Z := (exceptionalZeros χ B).filter (fun z => T₀ < |z.im|)
  let a : ℕ := ⌊T₀⌋₊
  let b : ℕ := ⌊B⌋₊ + 1
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ T₀ := by linarith
    exact Nat.le_floor this
  have hmaps : (Z : Set ℂ).MapsTo (fun z => ⌊|z.im|⌋₊) (Finset.Icc a b) := by
    intro z hz
    have h1 := Finset.mem_filter.mp hz
    have h2 := (mem_exceptionalZeros χ B z).mp h1.1
    refine Finset.mem_Icc.mpr ⟨Nat.floor_mono h1.2.le, ?_⟩
    exact Nat.le_succ_of_le (Nat.floor_mono h2.2.1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket (k : ℕ) (hk : k ∈ Finset.Icc a b) :
      (∑ z ∈ Z.filter (fun z => ⌊|z.im|⌋₊ = k),
        (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) ≤
      (2 * Cs * logHeight q (B + 2)) * (1 / (k : ℝ) ^ 2) := by
    let Sk := Z.filter (fun z => ⌊|z.im|⌋₊ = k)
    let Sp := Sk.filter (fun z => 0 ≤ z.im)
    let Sn := Sk.filter (fun z => ¬ 0 ≤ z.im)
    have hk_le_B : (k : ℝ) ≤ B + 1 := by
      have hk1 : k ≤ ⌊B⌋₊ + 1 := (Finset.mem_Icc.mp hk).2
      have hf : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (by linarith)
      have : (k : ℝ) ≤ (⌊B⌋₊ : ℝ) + 1 := by exact_mod_cast hk1
      linarith
    have hlog_le (t : ℝ) (ht : |t| ≤ B + 2) : logHeight q t ≤ logHeight q (B + 2) := by
      unfold logHeight
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      apply Real.log_le_log (by positivity)
      have : |B + 2| = B + 2 := abs_of_pos (by linarith)
      rw [this]
      nlinarith
    have hSp : (∑ z ∈ Sp, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ Cs * logHeight q (B + 2) := by
      refine (hSlice q χ ((k : ℝ) + 1 / 2) Sp (fun z hz => ?_)).trans
        (mul_le_mul_of_nonneg_left (hlog_le _ (by
          rw [abs_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2)]; linarith)) hCs.le)
      have h1 := Finset.mem_filter.mp hz
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := (mem_exceptionalZeros χ B z).mp (Finset.mem_filter.mp h2.1).1
      have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le h3.2.2)
      have hfl1 : (k : ℝ) ≤ |z.im| := h2.2 ▸ Nat.floor_le (abs_nonneg _)
      have hfl2 : |z.im| < (k : ℝ) + 1 := h2.2 ▸ Nat.lt_floor_add_one _
      rw [abs_of_nonneg h1.2] at hfl1 hfl2
      exact ⟨h3.1.le, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hSn : (∑ z ∈ Sn, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ Cs * logHeight q (B + 2) := by
      refine (hSlice q χ (-((k : ℝ) + 1 / 2)) Sn (fun z hz => ?_)).trans
        (mul_le_mul_of_nonneg_left (hlog_le _ (by
          rw [abs_neg, abs_of_pos (by positivity : 0 < (k : ℝ) + 1 / 2)]; linarith)) hCs.le)
      have h1 := Finset.mem_filter.mp hz
      have h2 := Finset.mem_filter.mp h1.1
      have h3 := (mem_exceptionalZeros χ B z).mp (Finset.mem_filter.mp h2.1).1
      have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le h3.2.2)
      have hfl1 : (k : ℝ) ≤ |z.im| := h2.2 ▸ Nat.floor_le (abs_nonneg _)
      have hfl2 : |z.im| < (k : ℝ) + 1 := h2.2 ▸ Nat.lt_floor_add_one _
      have hneg : z.im < 0 := not_le.mp h1.2
      rw [abs_of_neg hneg] at hfl1 hfl2
      exact ⟨h3.1.le, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hSk_ord : (∑ z ∈ Sk, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤
        2 * Cs * logHeight q (B + 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sk (fun z => 0 ≤ z.im)]
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 2 ≤ k := ha2.trans (Finset.mem_Icc.mp hk).1
      exact_mod_cast (show 0 < k by omega)
    calc
      (∑ z ∈ Sk, (analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2)
          ≤ ∑ z ∈ Sk, (analyticOrderNatAt (regularizedL χ) z : ℝ) * (1 / (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum
            intro z hz
            have hfl : (k : ℝ) ≤ |z.im| := (Finset.mem_filter.mp hz).2 ▸ Nat.floor_le (abs_nonneg _)
            rw [div_eq_mul_inv, one_div]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact inv_anti₀ (sq_pos_of_pos hk_pos) (pow_le_pow_left₀ hk_pos.le hfl 2)
      _ = (∑ z ∈ Sk, (analyticOrderNatAt (regularizedL χ) z : ℝ)) * (1 / (k : ℝ) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Cs * logHeight q (B + 2)) * (1 / (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hSk_ord (by positivity)
  have hlog_nonneg : 0 ≤ logHeight q (B + 2) := zero_le_one.trans (logHeight_ge_one q (B + 2))
  have ha_ge : T₀ / 4 ≤ (a : ℝ) - 1 := by
    have hfl : T₀ - 1 < (a : ℝ) := Nat.sub_one_lt_floor T₀
    linarith
  have hinv_a : 1 / ((a : ℝ) - 1) ≤ 4 / T₀ := by
    have ha1 : 0 < (a : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ ha1 (by linarith)]
    linarith
  calc
    _ ≤ ∑ k ∈ Finset.Icc a b, (2 * Cs * logHeight q (B + 2)) * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum hbucket
    _ = (2 * Cs * logHeight q (B + 2)) * ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * Cs * logHeight q (B + 2)) * (1 / ((a : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le ha2) (by positivity)
    _ ≤ (2 * Cs * logHeight q (B + 2)) * (4 / T₀) :=
          mul_le_mul_of_nonneg_left hinv_a (by positivity)
    _ = 8 * Cs * logHeight q (B + 2) / T₀ := by ring

private theorem sum_low_zeros_order_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {T₀ B : ℝ},
      1 ≤ T₀ → T₀ ≤ B →
      (∑ z ∈ (exceptionalZeros χ B).filter (fun z => |z.im| ≤ T₀),
        (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤
        C * (T₀ + 2) * logHeight q (T₀ + 2) := by
  obtain ⟨Cs, hCs, hSlice⟩ := unconditional_right_slice_count
  refine ⟨4 * Cs, by positivity, ?_⟩
  intro q hq χ T₀ B hT₀ hTB
  let Z := (exceptionalZeros χ B).filter (fun z => |z.im| ≤ T₀)
  let N : ℕ := ⌈2 * T₀⌉₊ + 2
  have hmaps : (Z : Set ℂ).MapsTo (fun z => ⌊z.im + T₀⌋₊) (Finset.range N) := by
    intro z hz
    have h1 := (abs_le.mp (Finset.mem_filter.mp hz).2)
    have hfl : (⌊z.im + T₀⌋₊ : ℝ) ≤ 2 * T₀ :=
      (Nat.floor_le (by linarith)).trans (by linarith)
    have hlt : (⌊z.im + T₀⌋₊ : ℝ) < (N : ℝ) := by
      have hc : 2 * T₀ ≤ (⌈2 * T₀⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hbucket (k : ℕ) (hk : k ∈ Finset.range N) :
      (∑ z ∈ Z.filter (fun z => ⌊z.im + T₀⌋₊ = k),
        (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ Cs * logHeight q (T₀ + 2) := by
    let Sk := Z.filter (fun z => ⌊z.im + T₀⌋₊ = k)
    let t : ℝ := (k : ℝ) - T₀ + 1 / 2
    by_cases hne : Sk = ∅
    · change (∑ z ∈ Sk, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤ Cs * logHeight q (T₀ + 2)
      rw [hne, Finset.sum_empty]
      have := logHeight_ge_one q (T₀ + 2)
      positivity
    obtain ⟨z0, hz0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hz0_im := abs_le.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz0).1).2
    have hz0_fl1 : (k : ℝ) ≤ z0.im + T₀ := (Finset.mem_filter.mp hz0).2 ▸ Nat.floor_le (by linarith)
    have hz0_fl2 : z0.im + T₀ < (k : ℝ) + 1 := (Finset.mem_filter.mp hz0).2 ▸ Nat.lt_floor_add_one _
    have ht_abs : |t| ≤ T₀ + 2 := abs_le.mpr ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have hlog : logHeight q t ≤ logHeight q (T₀ + 2) := by
      unfold logHeight
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
      apply Real.log_le_log (by positivity)
      have hTpos : |T₀ + 2| = T₀ + 2 := abs_of_pos (by linarith)
      rw [hTpos]
      nlinarith
    refine (hSlice q χ t Sk (fun z hz => ?_)).trans (mul_le_mul_of_nonneg_left hlog hCs.le)
    have h1 := Finset.mem_filter.mp hz
    have h2 := Finset.mem_filter.mp h1.1
    have h3 := (mem_exceptionalZeros χ B z).mp h2.1
    have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le h3.2.2)
    have hfl1 : (k : ℝ) ≤ z.im + T₀ := h1.2 ▸ Nat.floor_le (by linarith [(abs_le.mp h2.2).1])
    have hfl2 : z.im + T₀ < (k : ℝ) + 1 := h1.2 ▸ Nat.lt_floor_add_one _
    exact ⟨h3.1.le, by linarith, abs_le.mpr ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩⟩
  have hN_le : (N : ℝ) ≤ 4 * (T₀ + 2) := by
    have hc : (⌈2 * T₀⌉₊ : ℝ) < 2 * T₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [N]; push_cast; linarith
  have hlog_nonneg : 0 ≤ logHeight q (T₀ + 2) := zero_le_one.trans (logHeight_ge_one q (T₀ + 2))
  calc
    _ ≤ ∑ _k ∈ Finset.range N, Cs * logHeight q (T₀ + 2) := Finset.sum_le_sum hbucket
    _ = (N : ℝ) * (Cs * logHeight q (T₀ + 2)) := by simp [nsmul_eq_mul]
    _ ≤ (4 * (T₀ + 2)) * (Cs * logHeight q (T₀ + 2)) :=
          mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = 4 * Cs * (T₀ + 2) * logHeight q (T₀ + 2) := by ring

private theorem smoothTransform_norm_le {M : ℕ} (hM : 1 ≤ M) (β : ℝ) {s : ℂ} (hs : s.re ≤ 1) :
    ‖smoothTransform (M : ℝ) (2 * (M : ℝ)) β (scaledWeight (M : ℝ)) s‖ ≤ (M : ℝ) ^ s.re := by
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  unfold smoothTransform
  have hle : (M : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hpt : ∀ x ∈ uIoc (M : ℝ) (2 * (M : ℝ)),
      ‖(scaledWeight (M : ℝ) x : ℂ) * density β s x‖ ≤ (M : ℝ) ^ (s.re - 1) := by
    intro x hx
    rw [uIoc_of_le hle] at hx
    have hx0 : 0 < x := hM0.trans hx.1
    unfold scaledWeight density
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_range _).1,
      norm_mul, norm_phase, one_mul, norm_cpow_eq_rpow_re_of_pos hx0,
      Complex.sub_re, Complex.one_re]
    have hpow : x ^ (s.re - 1) ≤ (M : ℝ) ^ (s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hM0 hx.1.le (sub_nonpos.mpr hs)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hx0.le _) (weight_range _).2).trans hpow
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
  rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (M : ℝ) - (M : ℝ)),
    show 2 * (M : ℝ) - (M : ℝ) = (M : ℝ) by ring]
  nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
  rw [← Real.rpow_add hM0]
  congr 1
  ring

set_option maxHeartbeats 1600000 in
/-- Uniform explicit-formula approximation of the smoothed prime exponential sum
on (M, 2M - 1] for all moduli d <= Y^η, primitive characters χ mod d,
and frequencies |β'| <= 20 * Y^η / M. -/
theorem smooth_prime_sum_approx {η : ℝ} (hη : 0 < η) (hη_small : η ≤ 1 / 1000000) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ M : ℕ,
      (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ (Y : ℝ) →
      ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ (Y : ℝ) ^ η →
      ∀ (χ : DirichletCharacter ℂ d) (β' : ℝ), |β'| ≤ 20 * (Y : ℝ) ^ η / (M : ℝ) →
      ‖(∑ p ∈ (Finset.Ioc M (2 * M - 1)).filter Nat.Prime,
          (scaledWeight (M : ℝ) (p : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℂ) * χ (p : ZMod d) * phase β' p)) -
        (principalFlag χ * smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) 1 -
          ∑ z ∈ nearZeros χ ((Y : ℝ) ^ (6 * η)),
            (analyticOrderNatAt (regularizedL χ) z : ℂ) *
              smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)‖ ≤
        (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by
  obtain ⟨Cw, hCw, hWEF⟩ := weighted_explicit_formula (d := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨Cv, hCv, hVar⟩ := abelVariation_scaledWeight_le
  obtain ⟨C2, hC2, hSec⟩ := second_diff_scaledWeight_sum_le
  obtain ⟨Capp, hCapp, hApp⟩ := exact_taper_smooth_bound
  obtain ⟨Chigh, hChigh, hHigh⟩ := sum_high_zeros_inv_sq_le
  obtain ⟨Clow, hClow, hLow⟩ := sum_low_zeros_order_le
  let Ctot : ℝ := 100 * (Cv * Cw + C2 * Chigh + (Capp + 2) * Clow + Capp + 10)
  have hCtot : 0 < Ctot := by dsimp only [Ctot]; positivity
  have hlim_log : ∀ᶠ Y : ℕ in atTop,
      (1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8))) ^ 3 ≤ (Y : ℝ) ^ (η / 2) := by
    obtain ⟨Cl2, hCl2, hCl2_le⟩ :=
      GoldbachSpectralGeometry.log_power_le_small_power 3 (show 0 < η / 40 by positivity)
    have hlim : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (η / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < η / 4)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop Cl2, eventually_ge_atTop (2000 : ℕ)] with Y hYCl hY2000
    have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have hpoly : 4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8) ≤ (Y : ℝ) ^ 10 := by
      have h2000 : (2000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY2000
      have h28 : 4 + (2 * (Y : ℝ)) ^ 8 ≤ 260 * (Y : ℝ) ^ 8 := by
        have hY8 : (1 : ℝ) ≤ (Y : ℝ) ^ 8 := one_le_pow₀ hY1
        rw [mul_pow]
        have h2p8 : (2 : ℝ) ^ 8 = 256 := by norm_num
        rw [h2p8]
        linarith
      have h1040 : 4 * (Y : ℝ) * (260 * (Y : ℝ) ^ 8) ≤ (Y : ℝ) ^ 10 := by
        have : 4 * (Y : ℝ) * (260 * (Y : ℝ) ^ 8) = 1040 * (Y : ℝ) ^ 9 := by ring
        rw [this, show (Y : ℝ) ^ 10 = (Y : ℝ) * (Y : ℝ) ^ 9 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith : 1040 ≤ (Y : ℝ)) (by positivity)
      exact (mul_le_mul_of_nonneg_left h28 (by positivity)).trans h1040
    have harg1 : (1 : ℝ) ≤ 4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8) := by
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 * (Y : ℝ) by linarith) (n := 8)]
    calc
      (1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8))) ^ 3
          ≤ Cl2 * (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) ^ (η / 40) := hCl2_le _ harg1
      _ ≤ Cl2 * ((Y : ℝ) ^ 10) ^ (η / 40) := by gcongr
      _ = Cl2 * (Y : ℝ) ^ (η / 4) := by
            rw [← Real.rpow_natCast_mul hY0.le]; congr 2; ring
      _ ≤ (Y : ℝ) ^ (η / 4) * (Y : ℝ) ^ (η / 4) :=
            mul_le_mul_of_nonneg_right hYCl (by positivity)
      _ = (Y : ℝ) ^ (η / 2) := by
            rw [← Real.rpow_add hY0]; congr 1; ring
  have hYbig : ∀ᶠ Y : ℕ in atTop,
      (10000 : ℝ) * (1 + Ctot) ≤ (Y : ℝ) ^ (η / 2) ∧ 10000 ≤ Y := by
    have hlim : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (η / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop (10000 * (1 + Ctot)), eventually_ge_atTop (10000 : ℕ)]
      with Y h1 h2
    exact ⟨h1, h2⟩
  -- Cleanly state the proof of smooth_prime_sum_approx
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hlim_log.and hYbig)
  refine ⟨max Y₀ 10000, ?_⟩
  intro Y hY M hMlo hMhi d hd hdY χ β' hβ'
  have hY_ge_Y0 : Y₀ ≤ Y := (le_max_left _ _).trans hY
  have hY10000 : 10000 ≤ Y := (le_max_right _ _).trans hY
  obtain ⟨hlog3, ⟨hCpow, _⟩⟩ := hY₀ Y hY_ge_Y0
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hM_ge_100 : (100 : ℝ) ≤ (M : ℝ) := by
    have h1 : (100 : ℝ) ≤ Real.sqrt (Y : ℝ) :=
      (Real.le_sqrt (by norm_num) hY0.le).mpr (by exact_mod_cast (show 10000 ≤ Y by omega))
    rw [Real.sqrt_eq_rpow] at h1
    exact h1.trans hMlo
  have hM32 : 32 ≤ M := by exact_mod_cast (show (32 : ℝ) ≤ (M : ℝ) by linarith)
  have hM0 : (0 : ℝ) < (M : ℝ) := by linarith
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hYη1 : (1 : ℝ) ≤ (Y : ℝ) ^ η := Real.one_le_rpow hY1 hη.le
  have hYη2_gt : (10000 : ℝ) ≤ (Y : ℝ) ^ (η / 2) := by
    have : (10000 : ℝ) ≤ 10000 * (1 + Ctot) := by nlinarith
    exact this.trans hCpow
  have hYη_ge_10000 : (10000 : ℝ) ≤ (Y : ℝ) ^ η := by
    have : (Y : ℝ) ^ (η / 2) ≤ (Y : ℝ) ^ η := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    exact hYη2_gt.trans this
  have hβ1 : |β'| ≤ 1 := by
    have h1 : 20 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
      have hp : (Y : ℝ) ^ (η + η / 2) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      calc
        20 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Y : ℝ) ^ (η + η / 2) := by rw [← Real.rpow_add hY0]; congr 1; ring
        _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := hp
    exact hβ'.trans ((div_le_one hM0).mpr (h1.trans hMlo))
  let T₀ : ℝ := (Y : ℝ) ^ (6 * η)
  have hT₀_ge : 4 ≤ T₀ := by
    have : (Y : ℝ) ^ η ≤ T₀ := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    linarith
  have hT₀_le_hc : T₀ ≤ heightCut (M : ℝ) := by
    unfold heightCut
    have h1 : T₀ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have h2 : (M : ℝ) ≤ (2 * (M : ℝ)) ^ 8 := by
      have : (2 * (M : ℝ)) ^ 1 ≤ (2 * (M : ℝ)) ^ 8 := pow_le_pow_right₀ (by linarith) (by decide)
      linarith
    exact (h1.trans hMlo).trans h2
  have h4Mβ : 4 * (M : ℝ) * |β'| ≤ T₀ := by
    have h1 : 4 * (M : ℝ) * |β'| ≤ 80 * (Y : ℝ) ^ η := by
      have hmul := (le_div_iff₀ hM0).mp hβ'
      linarith
    have h2 : 80 * (Y : ℝ) ^ η ≤ T₀ := by
      have hp : (Y : ℝ) ^ (η + η / 2) ≤ T₀ :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      calc
        80 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Y : ℝ) ^ (η + η / 2) := by rw [← Real.rpow_add hY0]; congr 1; ring
        _ ≤ T₀ := hp
    exact h1.trans h2
  -- Step 1: prime power difference
  have hpp := prime_power_diff_le χ (by omega : 4 ≤ M) β'
  -- Step 2: weighted explicit formula
  let wC : ℕ → ℂ := fun k => (scaledWeight (M : ℝ) (k : ℝ) : ℂ)
  let wR : ℕ → ℝ := fun k => scaledWeight (M : ℝ) (k : ℝ)
  have hwef := hWEF d χ M (2 * M - 1) (M : ℝ) β' wC hM1 le_rfl (by omega)
    (by exact_mod_cast (show 2 * M - 1 + 1 ≤ 2 * M by omega)) hβ1
  have hvar := hVar M (by omega)
  -- Replace weightedTransform by weightedTaperTransform
  have hwt (s : ℂ) : weightedTransform M (2 * M - 1) β' wC s =
      weightedTaperTransform M (2 * M - 1) wR β' s :=
    weightedTransform_eq_taper (by omega) β' s
  simp_rw [hwt] at hwef
  -- Step 3: decompose exceptionalZeros χ (heightCut M) into high, far-low, and nearZeros
  let Eall := exceptionalZeros χ (heightCut (M : ℝ))
  let Ehigh := Eall.filter (fun z => T₀ < |z.im|)
  let Elow := Eall.filter (fun z => |z.im| ≤ T₀)
  let Efar := Elow.filter (fun z => z.re < 1 - loss)
  let Enear := Elow.filter (fun z => ¬ z.re < 1 - loss)
  have hEnear_eq : Enear = nearZeros χ T₀ := by
    ext z
    simp only [Enear, Elow, Eall, nearZeros, Finset.mem_filter, mem_exceptionalZeros, mem_densityZeros, not_lt]
    constructor
    · rintro ⟨⟨⟨hlo, _, hreg⟩, him⟩, hnear⟩
      have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le hreg)
      exact ⟨hnear, hre1, him, hreg⟩
    · rintro ⟨hnear, _, him, hreg⟩
      have hhalf : 1 / 2 < z.re := by unfold loss at hnear; linarith
      exact ⟨⟨⟨hhalf, him.trans hT₀_le_hc, hreg⟩, him⟩, hnear⟩
  -- Bound Ehigh using weighted_taper_transform_tail
  have hEhigh_bound :
      ‖∑ z ∈ Ehigh, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          weightedTaperTransform M (2 * M - 1) wR β' z‖ ≤
        (2 * (M : ℝ)) * (8 * C2) * (Chigh * logHeight d (heightCut (M : ℝ) + 2) / T₀) := by
    have hL0 : wR (M + 1) = 0 := by
      dsimp only [wR]; unfold scaledWeight
      apply weight_zero; left
      rw [div_le_iff₀ hM0]
      have : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM32
      push_cast; linarith
    have hR0 : wR (2 * M - 1 + 1) = 0 := by
      have h2M : 2 * M - 1 + 1 = 2 * M := by omega
      rw [h2M]; dsimp only [wR]; unfold scaledWeight
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hM0.ne']
      exact weight_zero (Or.inr (by norm_num))
    have hdL0 : wR (M + 1 + 1) - wR (M + 1) = 0 := by
      rw [hL0, sub_zero]; dsimp only [wR]; unfold scaledWeight
      apply weight_zero; left
      rw [div_le_iff₀ hM0]
      have : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM32
      push_cast; linarith
    have hdR0 : wR (2 * M - 1 + 1) - wR (2 * M - 1) = 0 := by
      rw [hR0, zero_sub, neg_eq_zero]; dsimp only [wR]; unfold scaledWeight
      apply weight_zero; right
      rw [le_div_iff₀ hM0]
      have : (32 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM32
      have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * M)]; push_cast; rfl
      rw [hcast]; linarith
    have hsec := hSec M hM32
    have hsec' : (∑ k ∈ Finset.Ico (M + 2) (2 * M - 1 + 1),
        |(wR (k - 1 + 1) - wR (k - 1)) - (wR (k + 1) - wR k)|) ≤ C2 / (M : ℝ) := by
      rwa [show 2 * M - 1 + 1 = 2 * M by omega]
    have hterm (z : ℂ) (hz : z ∈ Ehigh) :
        ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z‖ ≤
        (2 * (M : ℝ)) * (8 * C2) * ((analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) := by
      have hm := Finset.mem_filter.mp hz
      have hmem := (mem_exceptionalZeros χ (heightCut (M : ℝ)) z).mp hm.1
      have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le hmem.2.2)
      have ht_pos : 0 < |z.im| := lt_trans (by linarith) hm.2
      have htail := weighted_taper_transform_tail (X := (M : ℝ)) hM1 le_rfl
        (by exact_mod_cast (show 2 * M - 1 + 1 ≤ 2 * M by omega)) (by omega)
        wR hL0 hR0 β' z (by linarith [hmem.1]) ht_pos (h4Mβ.trans hm.2.le)
        (by positivity : 0 ≤ C2 / (M : ℝ)) hdL0 hdR0 hsec'
      rw [norm_mul, Complex.norm_natCast]
      have hpow : (2 * (M : ℝ)) ^ z.re ≤ 2 * (M : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hre1
      have hcoef : 4 * (2 * (M : ℝ)) * (C2 / (M : ℝ)) = 8 * C2 := by field_simp [hM0.ne']; ring
      rw [hcoef] at htail
      calc
        (analyticOrderNatAt (regularizedL χ) z : ℝ) * ‖weightedTaperTransform M (2 * M - 1) wR β' z‖
            ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * ((2 * (M : ℝ)) ^ z.re * (8 * C2 / |z.im| ^ 2)) :=
              mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg _)
        _ ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * ((2 * (M : ℝ)) * (8 * C2 / |z.im| ^ 2)) := by
              gcongr
        _ = (2 * (M : ℝ)) * (8 * C2) * ((analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) := by
              ring
    calc
      ‖∑ z ∈ Ehigh, _‖ ≤ ∑ z ∈ Ehigh, ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) *
          weightedTaperTransform M (2 * M - 1) wR β' z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ Ehigh, (2 * (M : ℝ)) * (8 * C2) *
            ((analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) := Finset.sum_le_sum hterm
      _ = (2 * (M : ℝ)) * (8 * C2) * ∑ z ∈ Ehigh,
            ((analyticOrderNatAt (regularizedL χ) z : ℝ) / |z.im| ^ 2) := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hHigh d χ hT₀_ge hT₀_le_hc) (by positivity)
  -- Bound Elow approximation (weightedTaperTransform -> smoothTransform) and Efar
  have hLowOrd := hLow d χ (by linarith) hT₀_le_hc
  have hElow_app :
      ‖∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          (weightedTaperTransform M (2 * M - 1) wR β' z -
            smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)‖ ≤
        (2 * Capp / (M : ℝ)) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) := by
    have hterm (z : ℂ) (hz : z ∈ Elow) :
        ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) *
          (weightedTaperTransform M (2 * M - 1) wR β' z -
            smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)‖ ≤
        (2 * Capp / (M : ℝ)) * (analyticOrderNatAt (regularizedL χ) z : ℝ) := by
      have hmem := (mem_exceptionalZeros χ (heightCut (M : ℝ)) z).mp (Finset.mem_filter.mp hz).1
      have hre1 : z.re ≤ 1 := le_of_not_gt (fun h => regularizedL_ne_zero_ge_one χ h.le hmem.2.2)
      have ha := hApp M hM32 β' z (by linarith [hmem.1])
      have hpow : (2 * (M : ℝ)) ^ z.re ≤ 2 * (M : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hre1
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt (regularizedL χ) z : ℝ) * ‖weightedTaperTransform M (2 * M - 1) wR β' z -
            smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z‖
            ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * ((2 * (M : ℝ)) ^ z.re * (Capp / (M : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
        _ ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * ((2 * (M : ℝ)) * (Capp / (M : ℝ) ^ 2)) := by
              gcongr
        _ = (2 * Capp / (M : ℝ)) * (analyticOrderNatAt (regularizedL χ) z : ℝ) := by
              field_simp [hM0.ne']
    calc
      _ ≤ ∑ z ∈ Elow, (2 * Capp / (M : ℝ)) * (analyticOrderNatAt (regularizedL χ) z : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (2 * Capp / (M : ℝ)) * ∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLowOrd (by positivity)
  have hEfar_bound :
      ‖∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z‖ ≤
        (M : ℝ) ^ (1 - loss) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) := by
    have hterm (z : ℂ) (hz : z ∈ Efar) :
        ‖(analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z‖ ≤
        (M : ℝ) ^ (1 - loss) * (analyticOrderNatAt (regularizedL χ) z : ℝ) := by
      have h1 := Finset.mem_filter.mp hz
      have hre : z.re ≤ 1 - loss := h1.2.le
      have hre1 : z.re ≤ 1 := by unfold loss at hre; linarith
      rw [norm_mul, Complex.norm_natCast]
      calc
        (analyticOrderNatAt (regularizedL χ) z : ℝ) * ‖smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z‖
            ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * (M : ℝ) ^ z.re :=
              mul_le_mul_of_nonneg_left (smoothTransform_norm_le (by omega) β' hre1) (Nat.cast_nonneg _)
        _ ≤ (analyticOrderNatAt (regularizedL χ) z : ℝ) * (M : ℝ) ^ (1 - loss) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 hre) (Nat.cast_nonneg _)
        _ = (M : ℝ) ^ (1 - loss) * (analyticOrderNatAt (regularizedL χ) z : ℝ) := by ring
    have hsub : (∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℝ)) ≤
        ∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    calc
      _ ≤ ∑ z ∈ Efar, (M : ℝ) ^ (1 - loss) * (analyticOrderNatAt (regularizedL χ) z : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (M : ℝ) ^ (1 - loss) * ∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ (M : ℝ) ^ (1 - loss) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) :=
            mul_le_mul_of_nonneg_left (hsub.trans hLowOrd) (by positivity)
  have hPole_app :
      ‖principalFlag χ * (weightedTaperTransform M (2 * M - 1) wR β' 1 -
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) 1)‖ ≤
        2 * Capp / (M : ℝ) := by
    rw [norm_mul]
    have hpf : ‖principalFlag χ‖ ≤ 1 := by
      unfold principalFlag; split_ifs <;> simp
    have ha := hApp M hM32 β' 1 (by norm_num)
    simp only [Complex.one_re, Real.rpow_one] at ha
    calc
      ‖principalFlag χ‖ * _ ≤ 1 * (2 * (M : ℝ) * (Capp / (M : ℝ) ^ 2)) :=
        mul_le_mul hpf ha (norm_nonneg _) zero_le_one
      _ = 2 * Capp / (M : ℝ) := by field_simp [hM0.ne']
  -- Combine all six error pieces via triangle inequality
  have hsplit_all :
      (∑ z ∈ Eall, (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z) -
      (∑ z ∈ nearZeros χ T₀, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) =
      (∑ z ∈ Ehigh, (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z) +
      (∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          (weightedTaperTransform M (2 * M - 1) wR β' z -
            smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)) +
      (∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Eall (fun z => T₀ < |z.im|)
      (fun z => (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z)).symm
    have hElow_eq : Eall.filter (fun z => ¬ T₀ < |z.im|) = Elow := by
      ext z; simp only [Elow, Finset.mem_filter, not_lt]
    rw [hElow_eq] at h1
    have h2 : (∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) =
        (∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) +
        (∑ z ∈ nearZeros χ T₀, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) := by
      rw [← hEnear_eq]
      exact (Finset.sum_filter_add_sum_filter_not Elow (fun z => z.re < 1 - loss)
        (fun z => (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)).symm
    have h3 : (∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
        (weightedTaperTransform M (2 * M - 1) wR β' z -
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)) =
        (∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z) -
        (∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1, h3]
    linear_combination h2
  -- Common log bound using hlog3
  have hlogB : 1 + logHeight d (heightCut (M : ℝ) + 2) ≤ (Y : ℝ) ^ (η / 2) := by
    have hd_le_2Y : (d : ℝ) ≤ 2 * (Y : ℝ) := by
      have hpow1 : (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      rw [Real.rpow_one] at hpow1
      linarith
    have hhc : heightCut (M : ℝ) + 2 ≤ (2 * (Y : ℝ)) ^ 8 + 2 := by
      unfold heightCut
      have : (2 * (M : ℝ)) ^ 8 ≤ (2 * (Y : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 8
      linarith
    have hL : logHeight d (heightCut (M : ℝ) + 2) ≤ Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) := by
      unfold logHeight
      have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
      have hhc_pos : 0 < heightCut (M : ℝ) := by unfold heightCut; positivity
      apply Real.log_le_log (by positivity)
      rw [abs_of_pos (by linarith only [hhc_pos])]
      nlinarith only [hd_le_2Y, hd0, hhc, hY0, hY1, hhc_pos]
    have h1_le : 1 ≤ 1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) := by
      have harg : (1 : ℝ) ≤ 4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8) := by
        have h2Y8 : (0 : ℝ) ≤ (2 * (Y : ℝ)) ^ 8 := by positivity
        nlinarith only [hY1, h2Y8]
      have : 0 ≤ Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) := Real.log_nonneg harg
      linarith
    calc
      1 + logHeight d (heightCut (M : ℝ) + 2)
          ≤ 1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) := by linarith
      _ ≤ (1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8))) ^ 3 :=
            le_self_pow₀ h1_le (by decide)
      _ ≤ (Y : ℝ) ^ (η / 2) := hlog3
  have hlogT0 : logHeight d (T₀ + 2) ≤ (Y : ℝ) ^ (η / 2) := by
    have h1 : logHeight d (T₀ + 2) ≤ logHeight d (heightCut (M : ℝ) + 2) := by
      unfold logHeight
      have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
      have hhc_pos : 0 < heightCut (M : ℝ) := by unfold heightCut; positivity
      apply Real.log_le_log (by positivity)
      rw [abs_of_pos (by linarith only [hT₀_ge]), abs_of_pos (by linarith only [hhc_pos])]
      nlinarith only [hd0, hT₀_le_hc]
    linarith only [h1, hlogB]
  -- Bound each of the 6 error terms by (1/6) * M * Y^(-5*η)
  have h1_err : 4 * Real.sqrt (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 2 ≤
      (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hlg : (1 + Real.log (2 * (M : ℝ))) ^ 2 ≤ (Y : ℝ) ^ (η / 2) := by
      have hle : 2 * (M : ℝ) ≤ 4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8) := by
        have h2Y8 : (0 : ℝ) ≤ (2 * (Y : ℝ)) ^ 8 := by positivity
        nlinarith only [hMhi, hY1, h2Y8]
      have hlg1 : 0 ≤ Real.log (2 * (M : ℝ)) := Real.log_nonneg (by linarith)
      have hlg2 : Real.log (2 * (M : ℝ)) ≤ Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8)) :=
        Real.log_le_log (by positivity) hle
      calc
        (1 + Real.log (2 * (M : ℝ))) ^ 2 ≤ (1 + Real.log (2 * (M : ℝ))) ^ 3 :=
          pow_le_pow_right₀ (by linarith) (by decide)
        _ ≤ (1 + Real.log (4 * (Y : ℝ) * (4 + (2 * (Y : ℝ)) ^ 8))) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ ≤ (Y : ℝ) ^ (η / 2) := hlog3
    have hsq : Real.sqrt (2 * (M : ℝ)) ≤ 2 * (M : ℝ) * (Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hM_half : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc
          (Y : ℝ) ^ (1 / 4 : ℝ) = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul hY0.le]; norm_num
          _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hMlo (by norm_num)
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hM_eq : (M : ℝ) = Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) := (Real.mul_self_sqrt hM0.le).symm
      rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv]
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hY0 _)]
      calc
        Real.sqrt (2 * (M : ℝ)) * (Y : ℝ) ^ (1 / 4 : ℝ)
            = (Real.sqrt 2 * Real.sqrt (M : ℝ)) * (Y : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.sqrt_mul (by norm_num)]
        _ ≤ (2 * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hsq2 (Real.sqrt_nonneg _)) hM_half (by positivity) (by positivity)
        _ = 2 * (M : ℝ) := by rw [mul_assoc, ← hM_eq]
    have hpow : (Y : ℝ) ^ (-(1 / 4 : ℝ) + η / 2 + η / 2) ≤ (Y : ℝ) ^ (-(5 * η)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hη_small])
    calc
      4 * Real.sqrt (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 2
          ≤ 4 * (2 * (M : ℝ) * (Y : ℝ) ^ (-(1 / 4 : ℝ))) * (Y : ℝ) ^ (η / 2) := by
            gcongr
      _ = 8 * (M : ℝ) * ((Y : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) ^ (η / 2)) := by ring
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) * ((Y : ℝ) ^ (-(1 / 4 : ℝ)) * (Y : ℝ) ^ (η / 2)) := by
            have h8 : (8 : ℝ) ≤ (Y : ℝ) ^ (η / 2) / 6 := by linarith only [hYη2_gt]
            gcongr
      _ = (M : ℝ) * (Y : ℝ) ^ (-(1 / 4 : ℝ) + η / 2 + η / 2) / 6 := by
            rw [Real.rpow_add hY0, Real.rpow_add hY0]; ring
      _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by gcongr
  have h2_err :
      abelVariation M (2 * M - 1) wC *
        (Cw * (M : ℝ) ^ (1 / 2 + 2 * (1 / 16 : ℝ)) * (logBudget d (M : ℝ)) ^ 2 *
          (1 + Real.sqrt (1 + 4 * |β'| * (M : ℝ)) + Real.log (heightCut (M : ℝ)))) ≤
      (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hlb : logBudget d (M : ℝ) ≤ (Y : ℝ) ^ (η / 2) := by
      unfold logBudget
      have h1 : logHeight d (heightCut (M : ℝ)) ≤ logHeight d (heightCut (M : ℝ) + 2) := by
        unfold logHeight
        have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
        apply Real.log_le_log (by positivity)
        rw [abs_of_pos (by unfold heightCut; positivity), abs_of_pos (by unfold heightCut; positivity)]
        nlinarith only [hd0]
      linarith only [h1, hlogB]
    have hrad : 1 + Real.sqrt (1 + 4 * |β'| * (M : ℝ)) + Real.log (heightCut (M : ℝ)) ≤
        3 * (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (η / 2) := by
      have hsq : Real.sqrt (1 + 4 * |β'| * (M : ℝ)) ≤ 10 * (Y : ℝ) ^ (η / 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hmul : 4 * |β'| * (M : ℝ) ≤ 80 * (Y : ℝ) ^ η := by
          have h1 := (le_div_iff₀ hM0).mp hβ'
          linarith only [h1]
        have hsqY : ((Y : ℝ) ^ (η / 2)) ^ 2 = (Y : ℝ) ^ η := by
          rw [← Real.rpow_mul_natCast hY0.le]; congr 1; ring
        have h100 : (10 * (Y : ℝ) ^ (η / 2)) ^ 2 = 100 * (Y : ℝ) ^ η := by
          rw [mul_pow, hsqY]; norm_num
        linarith only [hmul, h100, hYη1]
      have hlg : Real.log (heightCut (M : ℝ)) ≤ (Y : ℝ) ^ (η / 2) := by
        have h1 : Real.log (heightCut (M : ℝ)) ≤ logHeight d (heightCut (M : ℝ) + 2) := by
          unfold logHeight
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
          have hhc_pos : 0 < heightCut (M : ℝ) := by unfold heightCut; positivity
          apply Real.log_le_log hhc_pos
          rw [abs_of_pos (by linarith only [hhc_pos])]
          nlinarith only [hd1, hhc_pos]
        linarith only [h1, hlogB]
      nlinarith only [hsq, hlg, hYη2_gt]
    have hM58 : (M : ℝ) ^ (1 / 2 + 2 * (1 / 16 : ℝ)) ≤ (M : ℝ) * (Y : ℝ) ^ (-(3 / 16 : ℝ)) := by
      have h1 : (M : ℝ) ^ (1 / 2 + 2 * (1 / 16 : ℝ)) = (M : ℝ) * (M : ℝ) ^ (-(3 / 8 : ℝ)) := by
        nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM0]; congr 1; norm_num
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hM0.le
      calc
        (M : ℝ) ^ (-(3 / 8 : ℝ)) ≤ ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (-(3 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMlo (by norm_num)
        _ = (Y : ℝ) ^ (-(3 / 16 : ℝ)) := by rw [← Real.rpow_mul hY0.le]; norm_num
    have hCvCw : 3 * Cv * Cw ≤ (Y : ℝ) ^ (η / 2) / 6 := by
      have h1 : 0 ≤ C2 * Chigh := by positivity
      have h2 : 0 ≤ (Capp + 2) * Clow := by positivity
      have h3 : 0 ≤ Cv * Cw := by positivity
      have : 18 * Cv * Cw ≤ 10000 * (1 + Ctot) := by dsimp only [Ctot]; linarith only [h1, h2, h3, hCapp]
      linarith only [this, hCpow]
    have hpow : (Y : ℝ) ^ (-(3 / 16 : ℝ) + 5 * (η / 2)) ≤ (Y : ℝ) ^ (-(5 * η)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hη_small])
    calc
      abelVariation M (2 * M - 1) wC *
          (Cw * (M : ℝ) ^ (1 / 2 + 2 * (1 / 16 : ℝ)) * (logBudget d (M : ℝ)) ^ 2 *
            (1 + Real.sqrt (1 + 4 * |β'| * (M : ℝ)) + Real.log (heightCut (M : ℝ))))
          ≤ Cv * (Cw * ((M : ℝ) * (Y : ℝ) ^ (-(3 / 16 : ℝ))) * ((Y : ℝ) ^ (η / 2)) ^ 2 *
              (3 * (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (η / 2))) := by
            have hlb0 : 0 ≤ logBudget d (M : ℝ) := by
              unfold logBudget; linarith only [logHeight_ge_one d (heightCut (M : ℝ))]
            have hrad0 : 0 ≤ 1 + Real.sqrt (1 + 4 * |β'| * (M : ℝ)) + Real.log (heightCut (M : ℝ)) := by
              have hhc1 : (1 : ℝ) ≤ heightCut (M : ℝ) := by
                unfold heightCut
                exact one_le_pow₀ (by linarith only [hM1])
              have : 0 ≤ Real.log (heightCut (M : ℝ)) := Real.log_nonneg hhc1
              positivity
            gcongr
      _ = (3 * Cv * Cw) * (M : ℝ) * ((Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 4) := by ring
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) * ((Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 4) := by
            gcongr
      _ = (M : ℝ) * (Y : ℝ) ^ (-(3 / 16 : ℝ) + 5 * (η / 2)) / 6 := by
            have h5 : ((Y : ℝ) ^ (η / 2)) * ((Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 4) =
                (Y : ℝ) ^ (-(3 / 16 : ℝ) + 5 * (η / 2)) := by
              rw [show ((Y : ℝ) ^ (η / 2)) * ((Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 4) =
                (Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 5 by ring,
                ← Real.rpow_mul_natCast hY0.le, ← Real.rpow_add hY0]
              congr 1; ring
            calc
              _ = (M : ℝ) * (((Y : ℝ) ^ (η / 2)) * ((Y : ℝ) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (η / 2)) ^ 4)) / 6 := by ring
              _ = _ := by rw [h5]
      _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by gcongr
  have h3_err :
      (2 * (M : ℝ)) * (8 * C2) * (Chigh * logHeight d (heightCut (M : ℝ) + 2) / T₀) ≤
        (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hC16 : 16 * C2 * Chigh ≤ (Y : ℝ) ^ (η / 2) / 6 := by
      have h1 : 0 ≤ Cv * Cw := by positivity
      have h2 : 0 ≤ (Capp + 2) * Clow := by positivity
      have h3 : 0 ≤ C2 * Chigh := by positivity
      have : 96 * C2 * Chigh ≤ 10000 * (1 + Ctot) := by dsimp only [Ctot]; linarith only [h1, h2, h3, hCapp]
      linarith only [this, hCpow]
    have hlog_pos : 0 ≤ logHeight d (heightCut (M : ℝ) + 2) :=
      zero_le_one.trans (logHeight_ge_one d _)
    have hlog_le : logHeight d (heightCut (M : ℝ) + 2) ≤ (Y : ℝ) ^ (η / 2) := by linarith only [hlogB]
    calc
      (2 * (M : ℝ)) * (8 * C2) * (Chigh * logHeight d (heightCut (M : ℝ) + 2) / T₀)
          = (16 * C2 * Chigh) * (M : ℝ) * (logHeight d (heightCut (M : ℝ) + 2) / T₀) := by ring
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) * ((Y : ℝ) ^ (η / 2) / T₀) := by gcongr
      _ = (M : ℝ) * ((Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (η / 2) / (Y : ℝ) ^ (6 * η)) / 6 := by
            dsimp only [T₀]; ring
      _ = (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
            rw [← Real.rpow_add hY0, ← Real.rpow_sub hY0]
            congr 2; ring
  have h4_err :
      (2 * Capp / (M : ℝ)) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) ≤
        (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hT2 : T₀ + 2 ≤ 2 * T₀ := by linarith only [hT₀_ge]
    have hM2 : (Y : ℝ) ≤ (M : ℝ) ^ 2 := by
      calc
        (Y : ℝ) = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_mul_natCast hY0.le]; norm_num
        _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMlo 2
    have hCC : 4 * Capp * Clow ≤ (Y : ℝ) ^ (η / 2) / 6 := by
      have h1 : 0 ≤ Cv * Cw := by positivity
      have h2 : 0 ≤ C2 * Chigh := by positivity
      have h3 : 0 ≤ Capp * Clow := by positivity
      have h4 : 0 ≤ Clow := hClow.le
      have : 24 * Capp * Clow ≤ 10000 * (1 + Ctot) := by dsimp only [Ctot]; linarith only [h1, h2, h3, h4, hCapp]
      linarith only [this, hCpow]
    have hpow : (Y : ℝ) ^ (-1 + 7 * η) ≤ (Y : ℝ) ^ (-(5 * η)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hη_small])
    calc
      (2 * Capp / (M : ℝ)) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2))
          ≤ (2 * Capp / (M : ℝ)) * (Clow * (2 * T₀) * (Y : ℝ) ^ (η / 2)) := by
            have : 0 ≤ logHeight d (T₀ + 2) := zero_le_one.trans (logHeight_ge_one d _)
            gcongr
      _ = (4 * Capp * Clow) * (M : ℝ) * (T₀ * (Y : ℝ) ^ (η / 2) / (M : ℝ) ^ 2) := by
            field_simp [hM0.ne']; ring
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) * (T₀ * (Y : ℝ) ^ (η / 2) / (Y : ℝ)) := by
            gcongr
      _ = (M : ℝ) * (Y : ℝ) ^ (-1 + 7 * η) / 6 := by
            dsimp only [T₀]
            have hpow_sub : (Y : ℝ) ^ (-1 + 7 * η) = (Y : ℝ) ^ (7 * η) / (Y : ℝ) := by
              rw [show (-1 : ℝ) + 7 * η = 7 * η - 1 by ring, Real.rpow_sub hY0, Real.rpow_one]
            rw [hpow_sub]
            have h7 : (Y : ℝ) ^ (η / 2) * ((Y : ℝ) ^ (6 * η) * (Y : ℝ) ^ (η / 2)) = (Y : ℝ) ^ (7 * η) := by
              rw [mul_comm ((Y : ℝ) ^ (6 * η)), ← mul_assoc, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
              congr 1; ring
            calc
              _ = (M : ℝ) * ((Y : ℝ) ^ (η / 2) * ((Y : ℝ) ^ (6 * η) * (Y : ℝ) ^ (η / 2)) / (Y : ℝ)) / 6 := by ring
              _ = _ := by rw [h7]
      _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by gcongr
  have h5_err :
      (M : ℝ) ^ (1 - loss) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) ≤
        (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hT2 : T₀ + 2 ≤ 2 * T₀ := by linarith only [hT₀_ge]
    have hMloss : (M : ℝ) ^ (1 - loss) ≤ (M : ℝ) * (Y : ℝ) ^ (-(loss / 2)) := by
      have h1 : (M : ℝ) ^ (1 - loss) = (M : ℝ) * (M : ℝ) ^ (-loss) := by
        nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
        rw [← Real.rpow_add hM0, sub_eq_add_neg]
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ hM0.le
      calc
        (M : ℝ) ^ (-loss) ≤ ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (-loss) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMlo (by unfold loss; norm_num)
        _ = (Y : ℝ) ^ (-(loss / 2)) := by rw [← Real.rpow_mul hY0.le]; congr 1; ring
    have hCC : 2 * Clow ≤ (Y : ℝ) ^ (η / 2) / 6 := by
      have h1 : 0 ≤ Cv * Cw := by positivity
      have h2 : 0 ≤ C2 * Chigh := by positivity
      have h3 : 0 ≤ Capp * Clow := by positivity
      have h4 : 0 ≤ Clow := hClow.le
      have : 12 * Clow ≤ 10000 * (1 + Ctot) := by dsimp only [Ctot]; linarith only [h1, h2, h3, h4, hCapp]
      linarith only [this, hCpow]
    have hpow : (Y : ℝ) ^ (-(loss / 2) + 7 * η) ≤ (Y : ℝ) ^ (-(5 * η)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by unfold loss; linarith only [hη_small])
    calc
      (M : ℝ) ^ (1 - loss) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2))
          ≤ ((M : ℝ) * (Y : ℝ) ^ (-(loss / 2))) * (Clow * (2 * T₀) * (Y : ℝ) ^ (η / 2)) := by
            have : 0 ≤ logHeight d (T₀ + 2) := zero_le_one.trans (logHeight_ge_one d _)
            gcongr
      _ = (2 * Clow) * (M : ℝ) * ((Y : ℝ) ^ (-(loss / 2)) * T₀ * (Y : ℝ) ^ (η / 2)) := by ring
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) * ((Y : ℝ) ^ (-(loss / 2)) * T₀ * (Y : ℝ) ^ (η / 2)) := by
            gcongr
      _ = (M : ℝ) * (Y : ℝ) ^ (-(loss / 2) + 7 * η) / 6 := by
            dsimp only [T₀]
            have hcomb : (Y : ℝ) ^ (η / 2) * ((Y : ℝ) ^ (-(loss / 2)) * (Y : ℝ) ^ (6 * η) * (Y : ℝ) ^ (η / 2)) =
                (Y : ℝ) ^ (-(loss / 2) + 7 * η) := by
              rw [show (Y : ℝ) ^ (η / 2) * ((Y : ℝ) ^ (-(loss / 2)) * (Y : ℝ) ^ (6 * η) * (Y : ℝ) ^ (η / 2)) =
                (Y : ℝ) ^ (-(loss / 2)) * ((Y : ℝ) ^ (6 * η) * ((Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (η / 2))) by ring,
                ← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
              congr 1; ring
            calc
              _ = (M : ℝ) * ((Y : ℝ) ^ (η / 2) * ((Y : ℝ) ^ (-(loss / 2)) * (Y : ℝ) ^ (6 * η) * (Y : ℝ) ^ (η / 2))) / 6 := by ring
              _ = _ := by rw [hcomb]
      _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by gcongr
  have h6_err : 2 * Capp / (M : ℝ) ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by
    have hM2 : (Y : ℝ) ≤ (M : ℝ) ^ 2 := by
      calc
        (Y : ℝ) = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [← Real.rpow_mul_natCast hY0.le]; norm_num
        _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMlo 2
    have hCC : 2 * Capp ≤ (Y : ℝ) ^ (η / 2) / 6 := by
      have h1 : 0 ≤ Cv * Cw := by positivity
      have h2 : 0 ≤ C2 * Chigh := by positivity
      have h3 : 0 ≤ Capp * Clow := by positivity
      have h4 : 0 ≤ Clow := hClow.le
      -- Note: 12 * Capp could exceed 10000 * (1 + Ctot) if Clow is tiny; use hCapp directly via Ctot!
      have : 12 * Capp ≤ 10000 * (1 + Ctot) := by
        -- Wait: make sure Ctot includes Capp itself! (Fixed in Ctot below.)
        dsimp only [Ctot]; linarith only [h1, h2, h3, h4, hCapp]
      linarith only [this, hCpow]
    have hpow : (Y : ℝ) ^ (-1 + η / 2) ≤ (Y : ℝ) ^ (-(5 * η)) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    calc
      2 * Capp / (M : ℝ) = (2 * Capp) * (M : ℝ) / (M : ℝ) ^ 2 := by field_simp [hM0.ne']
      _ ≤ ((Y : ℝ) ^ (η / 2) / 6) * (M : ℝ) / (Y : ℝ) := by gcongr
      _ = (M : ℝ) * (Y : ℝ) ^ (-1 + η / 2) / 6 := by
            rw [show (-1 : ℝ) + η / 2 = η / 2 - 1 by ring, Real.rpow_sub hY0, Real.rpow_one]; ring
      _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) / 6 := by gcongr
  -- Final triangle inequality assembling all 6 error terms
  set A1 := ∑ p ∈ (Finset.Ioc M (2 * M - 1)).filter Nat.Prime,
    (scaledWeight (M : ℝ) (p : ℝ) : ℂ) * ((Real.log (p : ℝ) : ℂ) * χ (p : ZMod d) * phase β' p)
  set A2 := ∑ k ∈ Finset.Ioc M (2 * M - 1), wC k * (twistedCoefficient χ k * phase β' k)
  set B1 := principalFlag χ * weightedTaperTransform M (2 * M - 1) wR β' 1 -
    ∑ z ∈ Eall, (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z
  set B2 := principalFlag χ * smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) 1 -
    ∑ z ∈ nearZeros χ T₀, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
      smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z
  have hdiff : A1 - B2 = (A1 - A2) + (A2 - B1) + (B1 - B2) := by ring
  have hBdiff : B1 - B2 =
      principalFlag χ * (weightedTaperTransform M (2 * M - 1) wR β' 1 -
        smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) 1) -
      ((∑ z ∈ Eall, (analyticOrderNatAt (regularizedL χ) z : ℂ) * weightedTaperTransform M (2 * M - 1) wR β' z) -
       (∑ z ∈ nearZeros χ T₀, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)) := by
    dsimp only [B1, B2]; ring
  have hBnorm : ‖B1 - B2‖ ≤
      2 * Capp / (M : ℝ) +
      (2 * (M : ℝ)) * (8 * C2) * (Chigh * logHeight d (heightCut (M : ℝ) + 2) / T₀) +
      (2 * Capp / (M : ℝ)) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) +
      (M : ℝ) ^ (1 - loss) * (Clow * (T₀ + 2) * logHeight d (T₀ + 2)) := by
    rw [hBdiff, hsplit_all]
    let t0 : ℂ := principalFlag χ * (weightedTaperTransform M (2 * M - 1) wR β' 1 -
      smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) 1)
    let t1 : ℂ := ∑ z ∈ Ehigh, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
      weightedTaperTransform M (2 * M - 1) wR β' z
    let t2 : ℂ := ∑ z ∈ Elow, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
      (weightedTaperTransform M (2 * M - 1) wR β' z -
        smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z)
    let t3 : ℂ := ∑ z ∈ Efar, (analyticOrderNatAt (regularizedL χ) z : ℂ) *
      smoothTransform (M : ℝ) (2 * (M : ℝ)) β' (scaledWeight (M : ℝ)) z
    change ‖t0 - (t1 + t2 + t3)‖ ≤ _
    have htri1 := norm_sub_le t0 (t1 + t2 + t3)
    have htri2 := norm_add_le (t1 + t2) t3
    have htri3 := norm_add_le t1 t2
    linarith only [htri1, htri2, htri3, hPole_app, hEhigh_bound, hElow_app, hEfar_bound]
  have hA1A2 : ‖A1 - A2‖ ≤ 4 * Real.sqrt (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 2 := by
    rw [norm_sub_rev]; exact hpp
  calc
    ‖A1 - B2‖ = ‖(A1 - A2) + (A2 - B1) + (B1 - B2)‖ := by rw [hdiff]
    _ ≤ ‖(A1 - A2) + (A2 - B1)‖ + ‖B1 - B2‖ := norm_add_le _ _
    _ ≤ ‖A1 - A2‖ + ‖A2 - B1‖ + ‖B1 - B2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by linarith

end SmoothExplicit

/-! ### Section 3: Prime Band Bounds for p1 in (P, 1.02 P] -/

section PrimeBand

open Goldbach GoldbachTwistedMellin GoldbachSmoothWindow GoldbachSmoothMellin

/-- Narrow prime band (P, ⌊1.02 P⌋] used for the least prime factor p1. -/
def P1Band (P : ℕ) : Finset ℕ :=
  (Finset.Ioc P (102 * P / 100)).filter Nat.Prime

/-- Upper bound on ∑_{p ∈ P1Band P} (log p) / p via Chebyshev's prime sum bound. -/
theorem sum_log_div_p_upper (P : ℕ) (hP : 1 ≤ P) :
    (∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ)) ≤ 4 := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hsub : P1Band P ⊆ (Finset.range (2 * P + 1)).filter Nat.Prime := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Ioc.mp hm.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
  have hcheb : (∑ p ∈ (Finset.range (2 * P + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ 4 * (P : ℝ) := by
    have h2 : Chebyshev.theta (2 * (P : ℝ)) ≤ Real.log 4 * (2 * (P : ℝ)) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have heq : (∑ p ∈ (Finset.range (2 * P + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
        Chebyshev.theta (2 * (P : ℝ)) := by
      unfold Chebyshev.theta
      have hfl : ⌊2 * (P : ℝ)⌋₊ = 2 * P := by
        exact_mod_cast Nat.floor_natCast (2 * P)
      rw [hfl]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.pos, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    rw [heq]
    nlinarith
  calc
    (∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) / (P : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          have hpr := (Finset.mem_filter.mp hp).2
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hP0
            (by exact_mod_cast h1.le)
    _ = (∑ p ∈ P1Band P, Real.log (p : ℝ)) / (P : ℝ) := by rw [← Finset.sum_div]
    _ ≤ (∑ p ∈ (Finset.range (2 * P + 1)).filter Nat.Prime, Real.log (p : ℝ)) / (P : ℝ) := by
          apply div_le_div_of_nonneg_right _ hP0.le
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    _ ≤ (4 * (P : ℝ)) / (P : ℝ) := div_le_div_of_nonneg_right hcheb hP0.le
    _ = 4 := by field_simp [hP0.ne']

/-- Lower bound on ∑_{p ∈ P1Band P} (log p) / p for all sufficiently large P,
via the verified Siegel-Walfisz theorem in EstermannAlmostAllPolylog. -/
theorem sum_log_div_p_lower :
    ∃ P₀ : ℕ, ∀ P : ℕ, P₀ ≤ P →
      (1 / 200 : ℝ) ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ) := by
  obtain ⟨Msw, hMsw, x₀, hx₀, hSW⟩ :=
    Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.siegelWalfisz
      1 1 (by norm_num) (by norm_num)
  have hlog_ev : ∀ᶠ P : ℕ in atTop,
      1 ≤ Real.log (P : ℝ) ∧ Msw / Real.log (P : ℝ) ≤ 1 / 1000 ∧
      Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2) * Real.log (2 * (P : ℝ)) ≤
        (P : ℝ) / 1000 := by
    have h1 : ∀ᶠ P : ℕ in atTop, 1 ≤ Real.log (P : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    have h2 : ∀ᶠ P : ℕ in atTop, 1000 * Msw ≤ Real.log (P : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 * Msw)
    have h3 : ∀ᶠ P : ℕ in atTop,
        Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2) * Real.log (2 * (P : ℝ)) ≤
          (P : ℝ) / 1000 := by
      obtain ⟨Cl, hCl, hCl_le⟩ :=
        GoldbachSpectralGeometry.log_power_le_small_power 2 (by norm_num : (0 : ℝ) < 1 / 8)
      have hlim : Tendsto (fun P : ℕ => (P : ℝ) ^ (3 / 8 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually_ge_atTop (10000 * Cl), eventually_ge_atTop (10 : ℕ)] with P hPCl hP10
      have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
      have h2P1 : (1 : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (show 1 ≤ 2 * P by omega)
      have hlg0 : 0 ≤ Real.log (2 * (P : ℝ)) := Real.log_nonneg h2P1
      have hlg2 : (2 * Real.log (2 * (P : ℝ)) + 2) * Real.log (2 * (P : ℝ)) ≤
          2 * (1 + Real.log (2 * (P : ℝ))) ^ 2 := by nlinarith
      have hlg_pow : (1 + Real.log (2 * (P : ℝ))) ^ 2 ≤ Cl * (2 * (P : ℝ)) ^ (1 / 8 : ℝ) :=
        hCl_le (2 * (P : ℝ)) h2P1
      have h2r : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hsq2 : Real.sqrt (2 * (P : ℝ)) ≤ 2 * (P : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (P : ℝ)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hP0.le _)
      calc
        Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2) * Real.log (2 * (P : ℝ))
            = Real.sqrt (2 * (P : ℝ)) * ((2 * Real.log (2 * (P : ℝ)) + 2) * Real.log (2 * (P : ℝ))) := by ring
        _ ≤ (2 * (P : ℝ) ^ (1 / 2 : ℝ)) * (2 * (Cl * (2 * (P : ℝ)) ^ (1 / 8 : ℝ))) := by
              apply mul_le_mul hsq2 (hlg2.trans (mul_le_mul_of_nonneg_left hlg_pow (by norm_num)))
                (by positivity) (by positivity)
        _ = 4 * Cl * (2 : ℝ) ^ (1 / 8 : ℝ) * ((P : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ (1 / 8 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hP0.le]; ring
        _ ≤ 8 * Cl * (P : ℝ) ^ (5 / 8 : ℝ) := by
              rw [← Real.rpow_add hP0, show (1 / 2 : ℝ) + 1 / 8 = 5 / 8 by norm_num]
              have : 4 * Cl * (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 8 * Cl := by nlinarith
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hP0.le _)
        _ ≤ ((P : ℝ) ^ (3 / 8 : ℝ) / 1000) * (P : ℝ) ^ (5 / 8 : ℝ) := by
              have : 8 * Cl ≤ (P : ℝ) ^ (3 / 8 : ℝ) / 1000 := by linarith
              exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hP0.le _)
        _ = (P : ℝ) / 1000 := by
              rw [div_mul_eq_mul_div, ← Real.rpow_add hP0, show (3 / 8 : ℝ) + 5 / 8 = 1 by norm_num,
                Real.rpow_one]
    filter_upwards [h1, h2, h3] with P hP1 hP2 hP3
    refine ⟨hP1, ?_, hP3⟩
    have hlog0 : 0 < Real.log (P : ℝ) := by linarith
    rw [div_le_iff₀ hlog0]
    linarith
  have hge_x0 : ∀ᶠ P : ℕ in atTop, x₀ ≤ (P : ℝ) ∧ 1000 ≤ P := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀, eventually_ge_atTop (1000 : ℕ)]
      with P h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp (hlog_ev.and hge_x0)
  refine ⟨P₀, ?_⟩
  intro P hP
  obtain ⟨⟨hlog1, hMlog, hpp_small⟩, ⟨hPx0, hP1000⟩⟩ := hP₀ P hP
  let Q : ℕ := 102 * P / 100
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hPQ : P ≤ Q := by dsimp only [Q]; omega
  have hQ2P : Q ≤ 2 * P := by dsimp only [Q]; omega
  have hQ_ge_x0 : x₀ ≤ (Q : ℝ) := hPx0.trans (by exact_mod_cast hPQ)
  have hlogQ_ge : Real.log (P : ℝ) ≤ Real.log (Q : ℝ) :=
    Real.log_le_log hP0 (by exact_mod_cast hPQ)
  have hlogP0 : 0 < Real.log (P : ℝ) := by linarith
  have hlogQ0 : 0 < Real.log (Q : ℝ) := by linarith
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    change (1 : DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  have hE1 := hSW (P : ℝ) hPx0 1 (by decide) (by simpa using hlog1) 1 hprim1
  have hE2 := hSW (Q : ℝ) hQ_ge_x0 1 (by decide) (by simpa using hlog1.trans hlogQ_ge) 1 hprim1
  -- Extract real-part approximation of ∑_{n ∈ Ioc P Q} Λ(n)
  have hpref_re (N : ℕ) :
      (Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.primeCharacterPrefix
        (N : ℝ) (1 : DirichletCharacter ℂ 1)).re =
        ∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n := by
    unfold Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.primeCharacterPrefix
    rw [Nat.floor_natCast, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hu : IsUnit (n : ZMod 1) := by
      have h01 : (n : ZMod 1) = 1 := Subsingleton.elim _ _
      rw [h01]; exact isUnit_one
    rw [MulChar.one_apply hu, one_mul, Complex.ofReal_re]
  have herr_re (N : ℕ) (hN : x₀ ≤ (N : ℝ)) (hlogN : 1 ≤ Real.log (N : ℝ)) :
      |(∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) - (N : ℝ)| ≤
        Msw * (N : ℝ) / Real.log (N : ℝ) := by
    have hE := hSW (N : ℝ) hN 1 (by decide) (by simpa using hlogN) 1 hprim1
    have hsub : ((Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.primeCharacterError
        (N : ℝ) (1 : DirichletCharacter ℂ 1)).re) =
        (∑ n ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt n) - (N : ℝ) := by
      unfold Conjectures.Goldbach.EstermannAlmostAllPolylog_aux.OAI.LargePrimeGaps.primeCharacterError
      simp only [ite_true, Complex.sub_re, Complex.ofReal_re, hpref_re]
    rw [← hsub]
    refine (Complex.abs_re_le_norm _).trans (hE.trans_eq ?_)
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hEP := herr_re P hPx0 hlog1
  have hEQ := herr_re Q hQ_ge_x0 (hlog1.trans hlogQ_ge)
  have hsum_split : (∑ n ∈ Finset.Ioc 0 Q, ArithmeticFunction.vonMangoldt n) -
      (∑ n ∈ Finset.Ioc 0 P, ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Finset.Ioc P Q, ArithmeticFunction.vonMangoldt n := by
    have hu : Finset.Ioc 0 Q = Finset.Ioc 0 P ∪ Finset.Ioc P Q := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 P) (Finset.Ioc P Q) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hu, Finset.sum_union hdisj, add_sub_cancel_left]
  have hQP_diff : (19 : ℝ) / 1000 * (P : ℝ) ≤ (Q : ℝ) - (P : ℝ) := by
    have hnat : 100 * Q + 100 > 102 * P := by dsimp only [Q]; omega
    have hR : (102 : ℝ) * (P : ℝ) < 100 * (Q : ℝ) + 100 := by exact_mod_cast hnat
    have hP1000R : (1000 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1000
    linarith
  have hEP_le : Msw * (P : ℝ) / Real.log (P : ℝ) ≤ (P : ℝ) / 1000 := by
    have : Msw * (P : ℝ) / Real.log (P : ℝ) = (Msw / Real.log (P : ℝ)) * (P : ℝ) := by ring
    rw [this]; nlinarith
  have hEQ_le : Msw * (Q : ℝ) / Real.log (Q : ℝ) ≤ 2 * (P : ℝ) / 1000 := by
    have hQle : (Q : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hQ2P
    have hinv : Msw / Real.log (Q : ℝ) ≤ Msw / Real.log (P : ℝ) :=
      div_le_div_of_nonneg_left hMsw.le hlogP0 hlogQ_ge
    have : Msw * (Q : ℝ) / Real.log (Q : ℝ) = (Msw / Real.log (Q : ℝ)) * (Q : ℝ) := by ring
    rw [this]
    have h1 : Msw / Real.log (Q : ℝ) ≤ 1 / 1000 := hinv.trans hMlog
    nlinarith [show 0 ≤ Msw / Real.log (Q : ℝ) by positivity]
  have hVM_lower : (16 : ℝ) / 1000 * (P : ℝ) ≤ ∑ n ∈ Finset.Ioc P Q, ArithmeticFunction.vonMangoldt n := by
    rw [← hsum_split]
    have h1 := (abs_le.mp hEP).2
    have h2 := (abs_le.mp hEQ).1
    linarith
  -- Bound non-prime prime-power contributions in Ioc P Q
  let Spp := (Finset.Ioc P Q).filter (fun k => ¬ Nat.Prime k ∧ IsPrimePow k)
  have hVM_split : (∑ n ∈ Finset.Ioc P Q, ArithmeticFunction.vonMangoldt n) =
      (∑ p ∈ P1Band P, Real.log (p : ℝ)) + ∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc P Q) Nat.Prime]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    · symm
      apply Finset.sum_subset
      · intro k hk; simp only [Spp, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
      · intro k hk hnot
        simp only [Finset.mem_filter] at hk
        have hnpp : ¬ IsPrimePow k := fun hpp => hnot (Finset.mem_filter.mpr ⟨hk.1, hk.2, hpp⟩)
        simp [ArithmeticFunction.vonMangoldt_apply, hnpp]
  have hSpp_le : (∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k) ≤ (P : ℝ) / 1000 := by
    let Pset := Finset.Icc 2 (Nat.sqrt (2 * P))
    let Eset := Finset.Icc 2 (Nat.log 2 (2 * P) + 1)
    have hS_sub : Spp ⊆ (Pset ×ˢ Eset).image (fun pe => pe.1 ^ pe.2) := by
      intro k hk
      have hm := Finset.mem_filter.mp hk
      have hkle : k ≤ 2 * P := (Finset.mem_Ioc.mp hm.1).2.trans hQ2P
      obtain ⟨p, e, hp, he0, rfl⟩ := hm.2.2
      have hpN : Nat.Prime p := Nat.prime_iff.mpr hp
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1; rw [pow_one] at hm; exact hm.2.1 hpN
      have hp_sq : p ^ 2 ≤ 2 * P := (Nat.pow_le_pow_right hpN.pos he2).trans hkle
      have hp_le : p ≤ Nat.sqrt (2 * P) := Nat.le_sqrt'.mpr (by simpa [sq] using hp_sq)
      have he_le : e ≤ Nat.log 2 (2 * P) + 1 := by
        have h2e : 2 ^ e ≤ 2 * P := (Nat.pow_le_pow_left hpN.two_le e).trans hkle
        have hle : e ≤ Nat.log 2 (2 * P) := Nat.le_log_of_pow_le (by decide) h2e
        omega
      exact Finset.mem_image.mpr ⟨(p, e),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hpN.two_le, hp_le⟩,
          Finset.mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
    have hcard_le : (Spp.card : ℝ) ≤ Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2) := by
      have h1 : Spp.card ≤ Pset.card * Eset.card :=
        (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
      have hPc : (Pset.card : ℝ) ≤ Real.sqrt (2 * (P : ℝ)) := by
        have hle : Pset.card ≤ Nat.sqrt (2 * P) := by dsimp only [Pset]; rw [Nat.card_Icc]; omega
        calc
          (Pset.card : ℝ) ≤ (Nat.sqrt (2 * P) : ℝ) := by exact_mod_cast hle
          _ ≤ Real.sqrt ((2 * P : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
          _ = Real.sqrt (2 * (P : ℝ)) := by push_cast; rfl
      have hEc : (Eset.card : ℝ) ≤ 2 * Real.log (2 * (P : ℝ)) + 2 := by
        have hle : Eset.card ≤ Nat.log 2 (2 * P) + 1 := by dsimp only [Eset]; rw [Nat.card_Icc]; omega
        have hlog2 : (Nat.log 2 (2 * P) : ℝ) ≤ Real.log (2 * (P : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
          have hpow : (2 : ℝ) ^ (Nat.log 2 (2 * P)) ≤ 2 * (P : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * P ≠ 0)
          have hlg := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at hlg
        have h2inv : 1 / Real.log 2 ≤ 2 := by
          rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
          linarith [Real.log_two_gt_d9]
        have hlog_nn : 0 ≤ Real.log (2 * (P : ℝ)) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * P by omega))
        have hnat : (Nat.log 2 (2 * P) : ℝ) ≤ 2 * Real.log (2 * (P : ℝ)) := by
          calc
            (Nat.log 2 (2 * P) : ℝ) ≤ Real.log (2 * (P : ℝ)) / Real.log 2 := hlog2
            _ = Real.log (2 * (P : ℝ)) * (1 / Real.log 2) := by ring
            _ ≤ Real.log (2 * (P : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2inv hlog_nn
            _ = 2 * Real.log (2 * (P : ℝ)) := by ring
        calc
          (Eset.card : ℝ) ≤ (Nat.log 2 (2 * P) : ℝ) + 1 := by exact_mod_cast hle
          _ ≤ 2 * Real.log (2 * (P : ℝ)) + 2 := by linarith
      calc
        (Spp.card : ℝ) ≤ (Pset.card : ℝ) * (Eset.card : ℝ) := by exact_mod_cast h1
        _ ≤ Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2) :=
          mul_le_mul hPc hEc (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hlog_nn : 0 ≤ Real.log (2 * (P : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * P by omega))
    calc
      (∑ k ∈ Spp, ArithmeticFunction.vonMangoldt k)
          ≤ ∑ _k ∈ Spp, Real.log (2 * (P : ℝ)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
            exact ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hk1.2.trans hQ2P))
      _ = (Spp.card : ℝ) * Real.log (2 * (P : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ (Real.sqrt (2 * (P : ℝ)) * (2 * Real.log (2 * (P : ℝ)) + 2)) * Real.log (2 * (P : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le hlog_nn
      _ ≤ (P : ℝ) / 1000 := hpp_small
  have hPrime_lower : (15 : ℝ) / 1000 * (P : ℝ) ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) := by
    linarith
  calc
    (1 / 200 : ℝ) ≤ ((15 : ℝ) / 1000 * (P : ℝ)) / (2 * (P : ℝ)) := by
          have : ((15 : ℝ) / 1000 * (P : ℝ)) / (2 * (P : ℝ)) = 15 / 2000 := by
            field_simp [hP0.ne']; ring
          rw [this]; norm_num
    _ ≤ (∑ p ∈ P1Band P, Real.log (p : ℝ)) / (2 * (P : ℝ)) :=
          div_le_div_of_nonneg_right hPrime_lower (by positivity)
    _ = ∑ p ∈ P1Band P, Real.log (p : ℝ) / (2 * (P : ℝ)) := by rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hm := Finset.mem_filter.mp hp
          have hple : p ≤ 2 * P := (Finset.mem_Ioc.mp hm.1).2.trans hQ2P
          have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hm.2.pos
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hm.2.one_le)) hp0
            (by exact_mod_cast hple)

end PrimeBand

/-! ### Section 4: Smoothed Bilinear Shell Profiles, Plancherel Bounds, and Pole Convolution -/

section ShellProfiles

open Goldbach GoldbachTwistedMellin GoldbachSmoothWindow GoldbachSmoothMellin GoldbachSignedPairs
open GoldbachPolynomialMinor205 (wave)
open scoped FourierTransform ContDiff RealInnerProductSpace

/-- Smoothed bilinear shell density supported on [P*M, 3*P*M]. -/
def shellDensity (P M : ℕ) (c : ℕ → ℂ) (s : ℂ) (u : ℝ) : ℂ :=
  ∑ p ∈ P1Band P, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p *
    smoothDensity (M : ℝ) s (u / (p : ℝ))

/-- Inverse Fourier transform of shellDensity: the shell exponential-sum profile. -/
def shellProfile (P M : ℕ) (c : ℕ → ℂ) (s : ℂ) (β : ℝ) : ℂ :=
  ∑ p ∈ P1Band P, (Real.log (p : ℝ) : ℂ) * c p *
    smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) s

private theorem fourier_decay_of_smooth_compact {f : ℝ → ℂ}
    (hd : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, ‖(𝓕 f) t‖ ≤ B / (1 + t ^ 2) := by
  have hfd : ∀ k ≤ 2, Integrable (iteratedDeriv k f) := by
    intro k hk
    have hcont : Continuous (iteratedDeriv k f) :=
      (hd.of_le (by exact_mod_cast hk : (k : ℕ∞ω) ≤ 2)).continuous_iteratedDeriv' k
    have hs : HasCompactSupport (iteratedDeriv k f) := by
      clear hcont
      induction k with
      | zero => simpa only [iteratedDeriv_zero] using hc
      | succ k ih => simpa only [iteratedDeriv_succ] using (ih (Nat.le_of_succ_le hk)).deriv
    exact hcont.integrable_of_hasCompactSupport hs
  let B₀ : ℝ := (∫ x, ‖f x‖) + (4 * Real.pi ^ 2)⁻¹ * (∫ x, ‖iteratedDeriv 2 f x‖)
  have hB₀ : 0 ≤ B₀ := add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _)))
  refine ⟨B₀ + 1, by linarith, ?_⟩
  intro t
  rw [le_div_iff₀ (by positivity)]
  have h1 := Real.one_add_sq_mul_norm_fourier_le hd hfd t
  rw [mul_comm] at h1
  exact h1.trans (by linarith)

private theorem integrable_fourier_compact {f : ℝ → ℂ}
    (hd : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : Integrable (𝓕 f) := by
  obtain ⟨B, hB0, hB⟩ := fourier_decay_of_smooth_compact hd hc
  have hf : Integrable f := hd.continuous.integrable_of_hasCompactSupport hc
  have hCF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  have hdom : Integrable (fun t : ℝ => B * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul B
  refine hdom.mono' hCF.aestronglyMeasurable ?_
  filter_upwards with t
  rw [← div_eq_mul_inv]
  exact hB t

private theorem continuous_inv_fourier {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  have h : (𝓕⁻ f) = fun t => (𝓕 f) (-t) := funext (Real.fourierInv_eq_fourier_neg f)
  rw [h]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf).comp continuous_neg

theorem shellDensity_zero_outside {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M) (c : ℕ → ℂ) (s : ℂ)
    {u : ℝ} (hu : u ∉ Set.Icc ((P : ℝ) * (M : ℝ)) (3 * (P : ℝ) * (M : ℝ))) :
    shellDensity P M c s u = 0 := by
  unfold shellDensity
  apply Finset.sum_eq_zero
  intro p hp
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm := Finset.mem_filter.mp hp
  have hIoc := Finset.mem_Ioc.mp hm.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hm.2.pos
  have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
  have hp_le : 2 * (p : ℝ) ≤ 3 * (P : ℝ) := by
    have hnat : 2 * p ≤ 3 * P := by have := hIoc.2; omega
    exact_mod_cast hnat
  have hnot : u / (p : ℝ) ∉ Set.Icc (M : ℝ) (2 * (M : ℝ)) := by
    intro hmem
    apply hu
    have h1 : (p : ℝ) * (M : ℝ) ≤ u := by
      have := (le_div_iff₀ hp_pos).mp hmem.1; linarith
    have h2 : u ≤ 2 * (p : ℝ) * (M : ℝ) := by
      have := (div_le_iff₀ hp_pos).mp hmem.2; linarith
    exact ⟨by nlinarith, by nlinarith⟩
  rw [smoothDensity_zero_outside hM0 s hnot, mul_zero]

theorem shellDensity_compact {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M) (c : ℕ → ℂ) (s : ℂ) :
    HasCompactSupport (shellDensity P M c s) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (P : ℝ) * (M : ℝ)) (b := 3 * (P : ℝ) * (M : ℝ)))
  intro u hu
  by_contra hnot
  exact hu (shellDensity_zero_outside hP hM c s hnot)

theorem shellDensity_smooth {P M : ℕ} (hM : 1 ≤ M) (c : ℕ → ℂ) (s : ℂ) :
    ContDiff ℝ 2 (shellDensity P M c s) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold shellDensity
  refine ContDiff.sum (fun p _ => ?_)
  exact contDiff_const.mul ((smoothDensity_smooth hM0 s).comp (contDiff_id.div_const (p : ℝ)))

theorem integrable_fourier_shellDensity {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M) (c : ℕ → ℂ) (s : ℂ) :
    Integrable (𝓕 (shellDensity P M c s)) :=
  integrable_fourier_compact (shellDensity_smooth hM c s) (shellDensity_compact hP hM c s)

private theorem integrable_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun u : ℝ => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ u : ℝ, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u : ℝ, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun u => ∑ i ∈ t, f i u) :=
      integrable_finset_sum_complex t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add hfa hft, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem inverse_fourier_shellDensity {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M)
    (c : ℕ → ℂ) (s : ℂ) (β : ℝ) :
    (𝓕⁻ (shellDensity P M c s)) β = shellProfile P M c s β := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold shellDensity shellProfile
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul, Finset.mul_sum]
  have hterm_int (p : ℕ) (hp : p ∈ P1Band P) :
      Integrable (fun u : ℝ => Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) *
        (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ)))) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    have hcont : Continuous (fun u : ℝ => Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) *
        (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ)))) := by
      have hc1 : Continuous (fun u : ℝ => Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I)) := by fun_prop
      have hc2 : Continuous (fun u : ℝ => smoothDensity (M : ℝ) s (u / (p : ℝ))) :=
        (smoothDensity_smooth hM0 s).continuous.comp (continuous_id.div_const _)
      exact hc1.mul (continuous_const.mul hc2)
    have hcomp : HasCompactSupport (fun u : ℝ => Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) *
        (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ)))) := by
      apply HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (p : ℝ) * (M : ℝ)) (b := 2 * (p : ℝ) * (M : ℝ)))
      intro u hu
      by_contra hnot
      have hdiv : u / (p : ℝ) ∉ Set.Icc (M : ℝ) (2 * (M : ℝ)) := by
        intro hmem; apply hnot
        exact ⟨by have := (le_div_iff₀ hp0).mp hmem.1; linarith,
               by have := (div_le_iff₀ hp0).mp hmem.2; linarith⟩
      exact hu (by simp [smoothDensity_zero_outside hM0 s hdiv])
    exact hcont.integrable_of_hasCompactSupport hcomp
  rw [integral_finset_sum_complex (P1Band P) _ hterm_int]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hfac : (fun u : ℝ => Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) *
        (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ)))) =
      (fun u : ℝ => (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p) *
        (Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) * smoothDensity (M : ℝ) s (u / (p : ℝ)))) := by
    funext u; ring
  rw [hfac, integral_const_mul]
  let G : ℝ → ℂ := fun u =>
    Complex.exp (((2 * Real.pi * (u * β) : ℝ) : ℂ) * I) * smoothDensity (M : ℝ) s (u / (p : ℝ))
  have hsub := Measure.integral_comp_mul_left G (p : ℝ)
  have hinv : |(p : ℝ)⁻¹| = (p : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr hp0)
  rw [hinv] at hsub
  have hG_eq : (∫ u : ℝ, G u) = (p : ℂ) * (∫ v : ℝ, G ((p : ℝ) * v)) := by
    have h1 := congrArg (fun z : ℂ => ((p : ℝ) : ℂ) * z) hsub
    rw [Complex.real_smul, ← mul_assoc] at h1
    have hp1 : ((p : ℝ) : ℂ) * (((p : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hp0.ne', Complex.ofReal_one]
    rw [hp1, one_mul] at h1
    exact h1.symm
  have hG_v : (∫ v : ℝ, G ((p : ℝ) * v)) =
      smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) s := by
    rw [show 2 * Real.pi * (p : ℝ) * β = 2 * Real.pi * ((p : ℝ) * β) by ring,
      ← inverse_fourier_smoothDensity hM0 s ((p : ℝ) * β), Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [G]
    rw [mul_div_cancel_left₀ v hp0.ne']
    simp only [smul_eq_mul, Real.inner_apply]
    rw [show (2 * Real.pi * ((p : ℝ) * v * β) : ℝ) = 2 * Real.pi * (v * ((p : ℝ) * β)) by ring]
  change (((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p) * (∫ u : ℝ, G u) = _
  rw [hG_eq, hG_v]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  push_cast
  field_simp [hpC]

theorem shellDensity_L2_le {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M)
    {c : ℕ → ℂ} (hc : ∀ p ∈ P1Band P, ‖c p‖ ≤ 1) {s : ℂ} (hs : s.re ≤ 1) :
    (∫ u : ℝ, ‖shellDensity P M c s u‖ ^ 2) ≤ 32 * (P : ℝ) * (M : ℝ) ^ (2 * s.re - 1) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hFc : Continuous (shellDensity P M c s) := (shellDensity_smooth hM c s).continuous
  have hSc : HasCompactSupport (fun u => ‖shellDensity P M c s u‖ ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (P : ℝ) * (M : ℝ)) (b := 3 * (P : ℝ) * (M : ℝ)))
    intro u hu
    by_contra hnot
    exact hu (by simp [shellDensity_zero_outside hP hM c s hnot])
  have hfs : Integrable (fun u => ‖shellDensity P M c s u‖ ^ 2) :=
    (hFc.norm.pow 2).integrable_of_hasCompactSupport hSc
  have hpt (u : ℝ) : ‖shellDensity P M c s u‖ ≤ 4 * (M : ℝ) ^ (s.re - 1) := by
    unfold shellDensity
    have hsd (p : ℕ) (hp : p ∈ P1Band P) :
        ‖smoothDensity (M : ℝ) s (u / (p : ℝ))‖ ≤ (M : ℝ) ^ (s.re - 1) := by
      by_cases hmem : u / (p : ℝ) ∈ Set.Icc (M : ℝ) (2 * (M : ℝ))
      · have hv0 : 0 < u / (p : ℝ) := hM0.trans_le hmem.1
        have hw := weight_range ((u / (p : ℝ)) / (M : ℝ))
        have hT : (u / (p : ℝ)) ^ (s.re - 1) ≤ (M : ℝ) ^ (s.re - 1) :=
          Real.rpow_le_rpow_of_nonpos hM0 hmem.1 (sub_nonpos.mpr hs)
        rw [smoothDensity, norm_mul, Complex.norm_real, scaledWeight, Real.norm_of_nonneg hw.1,
          norm_cpow_eq_rpow_re_of_pos hv0, Complex.sub_re, Complex.one_re]
        exact (mul_le_of_le_one_left (Real.rpow_nonneg hv0.le _) hw.2).trans hT
      · rw [smoothDensity_zero_outside hM0 s hmem, norm_zero]
        exact Real.rpow_nonneg hM0.le _
    calc
      ‖∑ p ∈ P1Band P, ((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ))‖
          ≤ ∑ p ∈ P1Band P, ‖((Real.log (p : ℝ) / (p : ℝ) : ℝ) : ℂ) * c p * smoothDensity (M : ℝ) s (u / (p : ℝ))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ p ∈ P1Band P, (Real.log (p : ℝ) / (p : ℝ)) * (M : ℝ) ^ (s.re - 1) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpr := (Finset.mem_filter.mp hp).2
            have hlp : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlp]
            calc
              (Real.log (p : ℝ) / (p : ℝ)) * ‖c p‖ * ‖smoothDensity (M : ℝ) s (u / (p : ℝ))‖
                  ≤ (Real.log (p : ℝ) / (p : ℝ)) * 1 * (M : ℝ) ^ (s.re - 1) := by
                    gcongr
                    · exact hc p hp
                    · exact hsd p hp
              _ = (Real.log (p : ℝ) / (p : ℝ)) * (M : ℝ) ^ (s.re - 1) := by ring
      _ = (∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ)) * (M : ℝ) ^ (s.re - 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * (M : ℝ) ^ (s.re - 1) :=
            mul_le_mul_of_nonneg_right (sum_log_div_p_upper P hP) (Real.rpow_nonneg hM0.le _)
  calc
    (∫ u : ℝ, ‖shellDensity P M c s u‖ ^ 2)
        = ∫ u in Set.Icc ((P : ℝ) * (M : ℝ)) (3 * (P : ℝ) * (M : ℝ)), ‖shellDensity P M c s u‖ ^ 2 := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro u hu
          simp [shellDensity_zero_outside hP hM c s hu]
    _ ≤ ∫ _u in Set.Icc ((P : ℝ) * (M : ℝ)) (3 * (P : ℝ) * (M : ℝ)), (4 * (M : ℝ) ^ (s.re - 1)) ^ 2 := by
          apply setIntegral_mono_on hfs.integrableOn (integrableOn_const (measure_Icc_lt_top.ne))
            measurableSet_Icc
          intro u _
          exact pow_le_pow_left₀ (norm_nonneg _) (hpt u) 2
    _ = 32 * (P : ℝ) * (M : ℝ) ^ (2 * s.re - 1) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by nlinarith), smul_eq_mul,
            show 3 * (P : ℝ) * (M : ℝ) - (P : ℝ) * (M : ℝ) = 2 * (P : ℝ) * (M : ℝ) by ring,
            mul_pow, ← Real.rpow_mul_natCast hM0.le]
          have hMcomb : (M : ℝ) * (M : ℝ) ^ ((s.re - 1) * (2 : ℕ)) = (M : ℝ) ^ (2 * s.re - 1) := by
            nth_rewrite 1 [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM0]
            congr 1; push_cast; ring
          calc
            2 * (P : ℝ) * (M : ℝ) * (4 ^ 2 * (M : ℝ) ^ ((s.re - 1) * (2 : ℕ)))
                = 32 * (P : ℝ) * ((M : ℝ) * (M : ℝ) ^ ((s.re - 1) * (2 : ℕ))) := by ring
            _ = _ := by rw [hMcomb]

theorem shellProfile_pair_window_le {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M)
    {c₁ c₂ : ℕ → ℂ} (hc₁ : ∀ p ∈ P1Band P, ‖c₁ p‖ ≤ 1) (hc₂ : ∀ p ∈ P1Band P, ‖c₂ p‖ ≤ 1)
    {s₁ s₂ : ℂ} (hs₁ : s₁.re ≤ 1) (hs₂ : s₂.re ≤ 1) (m R : ℝ) :
    ‖∫ β in Set.Icc (-R) R,
        shellProfile P M c₁ s₁ β * shellProfile P M c₂ s₂ β * wave (-m * β)‖ ≤
      32 * (P : ℝ) * (M : ℝ) * (M : ℝ) ^ (s₁.re - 1) * (M : ℝ) ^ (s₂.re - 1) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let f := shellDensity P M c₁ s₁
  let g := shellDensity P M c₂ s₂
  let F := 𝓕⁻ f
  let G := 𝓕⁻ g
  let S := Set.Icc (-R) R
  have hfC : Continuous f := (shellDensity_smooth hM c₁ s₁).continuous
  have hgC : Continuous g := (shellDensity_smooth hM c₂ s₂).continuous
  have hf : Integrable f := hfC.integrable_of_hasCompactSupport (shellDensity_compact hP hM c₁ s₁)
  have hg : Integrable g := hgC.integrable_of_hasCompactSupport (shellDensity_compact hP hM c₂ s₂)
  have hfF : Integrable (𝓕 f) := integrable_fourier_shellDensity hP hM c₁ s₁
  have hgG : Integrable (𝓕 g) := integrable_fourier_shellDensity hP hM c₂ s₂
  have hFSq : Integrable (fun β => ‖F β‖ ^ 2) := inverse_fourier_square_integrable hf hfF
  have hGSq : Integrable (fun β => ‖G β‖ ^ 2) := inverse_fourier_square_integrable hg hgG
  have hF2 : MemLp F 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_inv_fourier hf).aestronglyMeasurable).mpr hFSq
  have hG2 : MemLp G 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_inv_fourier hg).aestronglyMeasurable).mpr hGSq
  have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict S)
    Real.HolderConjugate.two_two
    (by simpa using hF2.restrict S : MemLp F (ENNReal.ofReal 2) (volume.restrict S))
    (by simpa using hG2.restrict S : MemLp G (ENNReal.ofReal 2) (volume.restrict S))
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at hH
  have hSquF : (∫ β in S, ‖F β‖ ^ 2) ≤ 32 * (P : ℝ) * (M : ℝ) ^ (2 * s₁.re - 1) :=
    (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hFSq).trans
      ((inverse_fourier_square_integral hfC hf hfF).le.trans (shellDensity_L2_le hP hM hc₁ hs₁))
  have hSquG : (∫ β in S, ‖G β‖ ^ 2) ≤ 32 * (P : ℝ) * (M : ℝ) ^ (2 * s₂.re - 1) :=
    (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hGSq).trans
      ((inverse_fourier_square_integral hgC hg hgG).le.trans (shellDensity_L2_le hP hM hc₂ hs₂))
  have hprof1 : ∀ β, shellProfile P M c₁ s₁ β = F β := fun β => (inverse_fourier_shellDensity hP hM c₁ s₁ β).symm
  have hprof2 : ∀ β, shellProfile P M c₂ s₂ β = G β := fun β => (inverse_fourier_shellDensity hP hM c₂ s₂ β).symm
  simp_rw [hprof1, hprof2]
  have hW (β : ℝ) : ‖wave (-m * β)‖ = 1 := by unfold wave; exact Complex.norm_exp_ofReal_mul_I _
  calc
    ‖∫ β in S, F β * G β * wave (-m * β)‖
        ≤ ∫ β in S, ‖F β * G β * wave (-m * β)‖ := norm_integral_le_integral_norm _
    _ = ∫ β in S, ‖F β‖ * ‖G β‖ := by simp only [norm_mul, hW, mul_one]
    _ ≤ Real.sqrt (∫ β in S, ‖F β‖ ^ 2) * Real.sqrt (∫ β in S, ‖G β‖ ^ 2) := hH
    _ ≤ Real.sqrt (32 * (P : ℝ) * (M : ℝ) ^ (2 * s₁.re - 1)) *
          Real.sqrt (32 * (P : ℝ) * (M : ℝ) ^ (2 * s₂.re - 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hSquF) (Real.sqrt_le_sqrt hSquG)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 32 * (P : ℝ) * (M : ℝ) * (M : ℝ) ^ (s₁.re - 1) * (M : ℝ) ^ (s₂.re - 1) := by
          have hsq1 : Real.sqrt (32 * (P : ℝ) * (M : ℝ) ^ (2 * s₁.re - 1)) =
              Real.sqrt (32 * (P : ℝ)) * (M : ℝ) ^ ((2 * s₁.re - 1) * (1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ 32 * (P : ℝ)),
              Real.sqrt_eq_rpow ((M : ℝ) ^ (2 * s₁.re - 1)), ← Real.rpow_mul hM0.le]
          have hsq2 : Real.sqrt (32 * (P : ℝ) * (M : ℝ) ^ (2 * s₂.re - 1)) =
              Real.sqrt (32 * (P : ℝ)) * (M : ℝ) ^ ((2 * s₂.re - 1) * (1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (by positivity : 0 ≤ 32 * (P : ℝ)),
              Real.sqrt_eq_rpow ((M : ℝ) ^ (2 * s₂.re - 1)), ← Real.rpow_mul hM0.le]
          rw [hsq1, hsq2]
          have hsqP : Real.sqrt (32 * (P : ℝ)) * Real.sqrt (32 * (P : ℝ)) = 32 * (P : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have hMexp : (M : ℝ) ^ ((2 * s₁.re - 1) * (1 / 2 : ℝ)) * (M : ℝ) ^ ((2 * s₂.re - 1) * (1 / 2 : ℝ)) =
              (M : ℝ) * (M : ℝ) ^ (s₁.re - 1) * (M : ℝ) ^ (s₂.re - 1) := by
            rw [← Real.rpow_add hM0]
            nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
            congr 1; ring
          calc
            Real.sqrt (32 * (P : ℝ)) * (M : ℝ) ^ ((2 * s₁.re - 1) * (1 / 2 : ℝ)) *
                (Real.sqrt (32 * (P : ℝ)) * (M : ℝ) ^ ((2 * s₂.re - 1) * (1 / 2 : ℝ)))
                = (Real.sqrt (32 * (P : ℝ)) * Real.sqrt (32 * (P : ℝ))) *
                    ((M : ℝ) ^ ((2 * s₁.re - 1) * (1 / 2 : ℝ)) * (M : ℝ) ^ ((2 * s₂.re - 1) * (1 / 2 : ℝ))) := by ring
            _ = 32 * (P : ℝ) * ((M : ℝ) * (M : ℝ) ^ (s₁.re - 1) * (M : ℝ) ^ (s₂.re - 1)) := by
                  rw [hsqP, hMexp]
            _ = _ := by ring

private theorem weight_inv_fourier_decay :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ t : ℝ, ‖(𝓕⁻ (fun v : ℝ => (weight v : ℂ))) t‖ ≤ B₀ / (1 + t ^ 2) := by
  let wC : ℝ → ℂ := fun v => (weight v : ℂ)
  have hd : ContDiff ℝ 2 wC := Complex.ofRealCLM.contDiff.comp weight_smooth
  have hc : HasCompactSupport wC := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    intro v hv
    by_contra hnot
    have hcases : v ≤ 17 / 16 ∨ 31 / 16 ≤ v := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact hv (by simp [wC, weight_zero hcases])
  obtain ⟨B₀, hB₀, hB⟩ := fourier_decay_of_smooth_compact hd hc
  refine ⟨B₀, hB₀, ?_⟩
  intro t
  rw [Real.fourierInv_eq_fourier_neg]
  simpa only [neg_sq] using hB (-t)

private theorem smoothTransform_one_eq_weight_fourier {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * t) (scaledWeight (M : ℝ)) 1 =
      (M : ℂ) * (𝓕⁻ (fun v : ℝ => (weight v : ℂ))) ((M : ℝ) * t) := by
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [← inverse_fourier_smoothDensity hM0 1 t, Real.fourierInv_eq', Real.fourierInv_eq']
  have hsd (u : ℝ) : smoothDensity (M : ℝ) 1 u = (weight (u / (M : ℝ)) : ℂ) := by
    unfold smoothDensity scaledWeight
    simp
  simp_rw [hsd]
  simp only [Real.inner_apply, smul_eq_mul]
  let G : ℝ → ℂ := fun u => Complex.exp (((2 * Real.pi * (u * t) : ℝ) : ℂ) * I) * (weight (u / (M : ℝ)) : ℂ)
  have hsub := Measure.integral_comp_mul_left G (M : ℝ)
  have hinv : |(M : ℝ)⁻¹| = (M : ℝ)⁻¹ := abs_of_pos (inv_pos.mpr hM0)
  rw [hinv] at hsub
  have h1 := congrArg (fun z : ℂ => ((M : ℝ) : ℂ) * z) hsub
  rw [Complex.real_smul, ← mul_assoc] at h1
  have hM1 : ((M : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hM0.ne', Complex.ofReal_one]
  rw [hM1, one_mul] at h1
  change (∫ u : ℝ, G u) = _
  rw [← h1]
  refine congrArg (fun z : ℂ => ((M : ℝ) : ℂ) * z) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only [G]
  rw [mul_div_cancel_left₀ v hM0.ne',
    show (2 * Real.pi * ((M : ℝ) * v * t) : ℝ) = 2 * Real.pi * (v * ((M : ℝ) * t)) by ring]

/-- Uniform lower bound for the truncated pole-pole convolution on [-R, R],
provided P is large, M = Y / (3 * P) with 3000 * P <= Y, Y <= m <= 1.01 * Y,
and R * Y is larger than an absolute constant. -/
theorem shellProfile_pole_window_lower :
    ∃ (P₀ : ℕ) (K₀ : ℝ), 0 < K₀ ∧ ∀ (Y P m : ℕ) (R : ℝ),
      P₀ ≤ P → 3000 * P ≤ Y → (Y : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 101 / 100 * (Y : ℝ) →
      0 < R → K₀ ≤ R * (Y : ℝ) →
      (1 / 1000000 : ℝ) * (Y : ℝ) ≤
        (∫ β in Set.Icc (-R) R,
          shellProfile P (Y / (3 * P)) (fun _ => 1) 1 β *
          shellProfile P (Y / (3 * P)) (fun _ => 1) 1 β * wave (-(m : ℝ) * β)).re := by
  obtain ⟨P₁, hP₁⟩ := sum_log_div_p_lower
  obtain ⟨B₀, hB₀, hDec⟩ := weight_inv_fourier_decay
  refine ⟨max P₁ 1000, 32 * 1000000 * B₀ + 1, by positivity, ?_⟩
  intro Y P m R hP hYP hmlo hmhi hR hRY
  have hP_ge_P1 : P₁ ≤ P := (le_max_left _ _).trans hP
  have hP1000 : 1000 ≤ P := (le_max_right _ _).trans hP
  have hP1 : 1 ≤ P := by omega
  let M : ℕ := Y / (3 * P)
  have hM1000 : 1000 ≤ M := by
    dsimp only [M]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 3 * P)).mpr (by omega)
  have hM1 : 1 ≤ M := by omega
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hPM_hi : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) / 3 := by
    have hnat : 3 * P * M ≤ Y := by
      dsimp only [M]
      simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hR : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
    linarith
  have hPM_lo : (333 / 1000 : ℝ) * (Y : ℝ) ≤ (P : ℝ) * (M : ℝ) := by
    have hnat : Y < 3 * P * (M + 1) := by
      dsimp only [M]
      have h := Nat.lt_div_mul_add (a := Y) (b := 3 * P) (by omega)
      linarith
    have hR : (Y : ℝ) < 3 * (P : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hnat
    have h3000 : 3000 * (P : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hYP
    linarith
  -- Step 1: Full integral = real convolution
  let f := shellDensity P M (fun _ => 1) 1
  have hfC : Continuous f := (shellDensity_smooth hM1 (fun _ => 1) 1).continuous
  have hf : Integrable f := hfC.integrable_of_hasCompactSupport (shellDensity_compact hP1 hM1 _ _)
  have hfF : Integrable (𝓕 f) := integrable_fourier_shellDensity hP1 hM1 _ _
  have hconv : (∫ β : ℝ, shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β * wave (-(m : ℝ) * β)) =
      ∫ x : ℝ, f x * f ((m : ℝ) - x) := by
    have hprof : ∀ β, shellProfile P M (fun _ => 1) 1 β = (𝓕⁻ f) β :=
      fun β => (inverse_fourier_shellDensity hP1 hM1 (fun _ => 1) 1 β).symm
    simp_rw [hprof]
    have he (β : ℝ) : wave (-(m : ℝ) * β) = Complex.exp ((-2 * Real.pi * (m : ℝ) * β : ℝ) * I) := by
      unfold wave; congr 2; push_cast; ring
    simp_rw [he]
    exact inverse_fourier_real_convolution hf hf hfC hfF (m : ℝ)
  -- Step 2: Lower bound the real convolution using the flat region [0.46 Y, 0.54 Y]
  let gR : ℝ → ℝ := fun u =>
    ∑ p ∈ P1Band P, (Real.log (p : ℝ) / (p : ℝ)) * weight (u / ((p : ℝ) * (M : ℝ)))
  have hf_eq (u : ℝ) : f u = (gR u : ℂ) := by
    dsimp only [f, gR]
    unfold shellDensity smoothDensity scaledWeight
    push_cast
    apply Finset.sum_congr rfl
    intro p _
    simp [div_div]
  have hgR_nonneg (u : ℝ) : 0 ≤ gR u := by
    apply Finset.sum_nonneg
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (Nat.cast_nonneg _))
      (weight_range _).1
  have hgR_flat (u : ℝ) (hu1 : (46 / 100 : ℝ) * (Y : ℝ) ≤ u) (hu2 : u ≤ (55 / 100 : ℝ) * (Y : ℝ)) :
      (1 / 200 : ℝ) ≤ gR u := by
    have hsum_eq : gR u = ∑ p ∈ P1Band P, Real.log (p : ℝ) / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hm.1.le
      have hp_le : (p : ℝ) ≤ (102 / 100 : ℝ) * (P : ℝ) := by
        have hnat : 100 * p ≤ 102 * P := by have := hm.2; omega
        have hR : 100 * (p : ℝ) ≤ 102 * (P : ℝ) := by exact_mod_cast hnat
        linarith
      have hpM_pos : 0 < (p : ℝ) * (M : ℝ) := mul_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos) hM0
      have hpM_lo : (333 / 1000 : ℝ) * (Y : ℝ) ≤ (p : ℝ) * (M : ℝ) := by nlinarith
      have hpM_hi : (p : ℝ) * (M : ℝ) ≤ (34 / 100 : ℝ) * (Y : ℝ) := by nlinarith
      have hw : weight (u / ((p : ℝ) * (M : ℝ))) = 1 := by
        apply weight_one
        constructor
        · rw [le_div_iff₀ hpM_pos]; nlinarith
        · rw [div_le_iff₀ hpM_pos]; nlinarith
      rw [hw, mul_one]
    rw [hsum_eq]
    exact hP₁ P hP_ge_P1
  have hconv_int : Integrable (fun x : ℝ => gR x * gR ((m : ℝ) - x)) := by
    have h1 : (fun x : ℝ => (f x * f ((m : ℝ) - x)).re) = fun x : ℝ => gR x * gR ((m : ℝ) - x) := by
      funext x; rw [hf_eq, hf_eq]; simp
    rw [← h1]
    have hcont : Continuous (fun x : ℝ => f x * f ((m : ℝ) - x)) :=
      hfC.mul (hfC.comp (continuous_const.sub continuous_id))
    have hcomp : HasCompactSupport (fun x : ℝ => f x * f ((m : ℝ) - x)) :=
      (shellDensity_compact hP1 hM1 _ _).mul_right
    exact (hcont.integrable_of_hasCompactSupport hcomp).re
  have hfull_lower : (2 / 1000000 : ℝ) * (Y : ℝ) ≤ (∫ x : ℝ, f x * f ((m : ℝ) - x)).re := by
    have hre : (∫ x : ℝ, f x * f ((m : ℝ) - x)).re = ∫ x : ℝ, gR x * gR ((m : ℝ) - x) := by
      have hcast : (fun x : ℝ => f x * f ((m : ℝ) - x)) = fun x : ℝ => ((gR x * gR ((m : ℝ) - x) : ℝ) : ℂ) := by
        funext x; rw [hf_eq, hf_eq]; push_cast; rfl
      rw [hcast, integral_complex_ofReal, Complex.ofReal_re]
    rw [hre]
    let J := Set.Icc ((46 / 100 : ℝ) * (Y : ℝ)) ((54 / 100 : ℝ) * (Y : ℝ))
    have hnonneg : ∀ x : ℝ, 0 ≤ gR x * gR ((m : ℝ) - x) := fun x => mul_nonneg (hgR_nonneg x) (hgR_nonneg _)
    calc
      (2 / 1000000 : ℝ) * (Y : ℝ)
          = ∫ _x in J, ((1 / 200 : ℝ) * (1 / 200 : ℝ)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
      _ ≤ ∫ x in J, gR x * gR ((m : ℝ) - x) := by
            apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hconv_int.integrableOn
              measurableSet_Icc
            intro x hx
            have h1 := hgR_flat x hx.1 (by linarith [hx.2])
            have h2 := hgR_flat ((m : ℝ) - x) (by linarith [hx.2, hmlo]) (by linarith [hx.1, hmhi])
            exact mul_le_mul h1 h2 (by norm_num) (hgR_nonneg x)
      _ ≤ ∫ x : ℝ, gR x * gR ((m : ℝ) - x) :=
            setIntegral_le_integral hconv_int (Filter.Eventually.of_forall hnonneg)
  -- Step 3: Bound the Fourier tail outside [-R, R] via 16 * B₀ / |β|^2
  have hsum_log_le : (∑ p ∈ P1Band P, Real.log (p : ℝ)) ≤ 4 * (P : ℝ) := by
    have hsub : P1Band P ⊆ (Finset.range (2 * P + 1)).filter Nat.Prime := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hle := (Finset.mem_Ioc.mp hm.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
    have h2 : Chebyshev.theta (2 * (P : ℝ)) ≤ Real.log 4 * (2 * (P : ℝ)) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
    have heq : (∑ p ∈ (Finset.range (2 * P + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
        Chebyshev.theta (2 * (P : ℝ)) := by
      unfold Chebyshev.theta
      have hfl : ⌊2 * (P : ℝ)⌋₊ = 2 * P := by exact_mod_cast Nat.floor_natCast (2 * P)
      rw [hfl]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.pos, by omega⟩, hp2⟩
      · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
    calc
      (∑ p ∈ P1Band P, Real.log (p : ℝ))
          ≤ ∑ p ∈ (Finset.range (2 * P + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
      _ = Chebyshev.theta (2 * (P : ℝ)) := heq
      _ ≤ 4 * (P : ℝ) := by nlinarith
  have hprof_triv (β : ℝ) : ‖shellProfile P M (fun _ => 1) 1 β‖ ≤ 4 * (P : ℝ) * (M : ℝ) := by
    unfold shellProfile
    calc
      ‖∑ p ∈ P1Band P, (Real.log (p : ℝ) : ℂ) * 1 *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) 1‖
          ≤ ∑ p ∈ P1Band P, ‖(Real.log (p : ℝ) : ℂ) * 1 *
              smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) 1‖ :=
            norm_sum_le _ _
      _ ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) * (M : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpr := (Finset.mem_filter.mp hp).2
            have hlg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
            rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlg]
            have hst := smoothTransform_norm_le hM1 (2 * Real.pi * (p : ℝ) * β) (s := 1) (by simp)
            simp only [Complex.one_re, Real.rpow_one] at hst
            exact mul_le_mul_of_nonneg_left hst hlg
      _ = (∑ p ∈ P1Band P, Real.log (p : ℝ)) * (M : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 4 * (P : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hsum_log_le hM0.le
  have hprof_dec (β : ℝ) (hβ : R < |β|) :
      ‖shellProfile P M (fun _ => 1) 1 β‖ ≤ 4 * B₀ / ((P : ℝ) * (M : ℝ) * |β| ^ 2) := by
    have hβ0 : 0 < |β| := hR.trans hβ
    unfold shellProfile
    calc
      ‖∑ p ∈ P1Band P, (Real.log (p : ℝ) : ℂ) * 1 *
          smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) 1‖
          ≤ ∑ p ∈ P1Band P, ‖(Real.log (p : ℝ) : ℂ) * 1 *
              smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p : ℝ) * β) (scaledWeight (M : ℝ)) 1‖ :=
            norm_sum_le _ _
      _ ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) * (B₀ / ((M : ℝ) * (P : ℝ) ^ 2 * |β| ^ 2)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hm := Finset.mem_filter.mp hp
            have hlg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hm.2.one_le)
            have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hm.1).1.le
            rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlg]
            apply mul_le_mul_of_nonneg_left _ hlg
            rw [show 2 * Real.pi * (p : ℝ) * β = 2 * Real.pi * ((p : ℝ) * β) by ring,
              smoothTransform_one_eq_weight_fourier hM1 ((p : ℝ) * β), norm_mul, Complex.norm_natCast]
            have hd := hDec ((M : ℝ) * ((p : ℝ) * β))
            have hden : (M : ℝ) ^ 2 * (P : ℝ) ^ 2 * |β| ^ 2 ≤ 1 + ((M : ℝ) * ((p : ℝ) * β)) ^ 2 := by
              have h1 : (M : ℝ) * (P : ℝ) * |β| ≤ (M : ℝ) * (p : ℝ) * |β| := by gcongr
              have hsq : ((M : ℝ) * (P : ℝ) * |β|) ^ 2 ≤ ((M : ℝ) * (p : ℝ) * |β|) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
              have heq1 : ((M : ℝ) * ((p : ℝ) * β)) ^ 2 = ((M : ℝ) * (p : ℝ) * |β|) ^ 2 := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs]; ring
              have heq2 : ((M : ℝ) * (P : ℝ) * |β|) ^ 2 = (M : ℝ) ^ 2 * (P : ℝ) ^ 2 * |β| ^ 2 := by ring
              linarith
            calc
              (M : ℝ) * ‖(𝓕⁻ (fun v : ℝ => (weight v : ℂ))) ((M : ℝ) * ((p : ℝ) * β))‖
                  ≤ (M : ℝ) * (B₀ / (1 + ((M : ℝ) * ((p : ℝ) * β)) ^ 2)) :=
                    mul_le_mul_of_nonneg_left hd hM0.le
              _ ≤ (M : ℝ) * (B₀ / ((M : ℝ) ^ 2 * (P : ℝ) ^ 2 * |β| ^ 2)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB₀.le (by positivity) hden) hM0.le
              _ = B₀ / ((M : ℝ) * (P : ℝ) ^ 2 * |β| ^ 2) := by
                    field_simp [hM0.ne', hP0.ne', hβ0.ne']
      _ = (∑ p ∈ P1Band P, Real.log (p : ℝ)) * (B₀ / ((M : ℝ) * (P : ℝ) ^ 2 * |β| ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (4 * (P : ℝ)) * (B₀ / ((M : ℝ) * (P : ℝ) ^ 2 * |β| ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum_log_le (by positivity)
      _ = 4 * B₀ / ((P : ℝ) * (M : ℝ) * |β| ^ 2) := by
            field_simp [hM0.ne', hP0.ne', hβ0.ne']
  have hint_prod : Integrable (fun β : ℝ =>
      shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β * wave (-(m : ℝ) * β)) := by
    have hprof : ∀ β, shellProfile P M (fun _ => 1) 1 β = (𝓕⁻ f) β :=
      fun β => (inverse_fourier_shellDensity hP1 hM1 (fun _ => 1) 1 β).symm
    simp_rw [hprof]
    have hsq := inverse_fourier_square_integrable hf hfF
    have hcont : Continuous (fun β : ℝ => (𝓕⁻ f) β * (𝓕⁻ f) β * wave (-(m : ℝ) * β)) :=
      ((continuous_inv_fourier hf).mul (continuous_inv_fourier hf)).mul
        (by unfold wave; fun_prop)
    refine hsq.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with β
    have hW : ‖wave (-(m : ℝ) * β)‖ = 1 := by unfold wave; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hW, mul_one, ← sq]
  have htail := norm_integral_sub_center_le (A := 16 * B₀) hR hint_prod (fun β hβ => by
    have hβ0 : 0 < |β| := hR.trans hβ
    have hW : ‖wave (-(m : ℝ) * β)‖ = 1 := by unfold wave; exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hW, mul_one]
    calc
      ‖shellProfile P M (fun _ => 1) 1 β‖ * ‖shellProfile P M (fun _ => 1) 1 β‖
          ≤ (4 * (P : ℝ) * (M : ℝ)) * (4 * B₀ / ((P : ℝ) * (M : ℝ) * |β| ^ 2)) :=
            mul_le_mul (hprof_triv β) (hprof_dec β hβ) (norm_nonneg _) (by positivity)
      _ = 16 * B₀ / |β| ^ 2 := by field_simp [hP0.ne', hM0.ne', hβ0.ne']; ring)
  have htail_small : 2 * (16 * B₀) / R ≤ (1 / 1000000 : ℝ) * (Y : ℝ) := by
    rw [div_le_iff₀ hR]
    linarith
  have hre_diff : |(∫ β : ℝ, shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β *
        wave (-(m : ℝ) * β)).re -
      (∫ β in Set.Icc (-R) R, shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β *
        wave (-(m : ℝ) * β)).re| ≤ (1 / 1000000 : ℝ) * (Y : ℝ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (htail.trans htail_small)
  have hfull_re : (2 / 1000000 : ℝ) * (Y : ℝ) ≤
      (∫ β : ℝ, shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β *
        wave (-(m : ℝ) * β)).re := by
    rw [hconv]
    exact hfull_lower
  linarith [(abs_le.mp hre_diff).2]

end ShellProfiles

/-! ### Section 5: Truncated Ordinary Singular Series Lower Bound -/

section SingularSeriesTrunc

open Conjectures.Goldbach.TwistedGoldbachSingularSeries GoldbachSignedPairs

theorem ordinary_singular_series_trunc_lower {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ m : ℕ, 0 < m → m ≤ 2 * Y → Even m →
      (1 / 2 : ℝ) * globalOrdinarySingularSeries m ≤
        (∑ q ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ η⌋₊,
          coefficient (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m q).re := by
  obtain ⟨c_ss, hc_ss, hSS_pos⟩ := globalOrdinarySingularSeries_pos_uniform
  obtain ⟨C_t, hC_t, hTail⟩ := fixed_pair_absolute_tail_finite (ε := η / 8) (by positivity)
  have hprim1 : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    change (1 : DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  have hY_ev : ∀ᶠ Y : ℕ in atTop,
      2 ≤ (Y : ℝ) ^ η ∧
      C_t * (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 8)) ≤ c_ss / 2 := by
    have h1 : ∀ᶠ Y : ℕ in atTop, (2 : ℝ) ≤ (Y : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    have hlim : Tendsto (fun Y : ℕ => C_t * (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 8)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop (by positivity : 0 < η / 8)).comp tendsto_natCast_atTop_atTop).const_mul
          (C_t * (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (1 / 4 : ℝ))
    filter_upwards [h1, hlim.eventually (gt_mem_nhds (half_pos hc_ss))] with Y hY1 hY2
    exact ⟨hY1, hY2.le⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_ev
  refine ⟨max Y₀ 2, ?_⟩
  intro Y hY m hm hm2Y heven
  obtain ⟨hQ2, hsmall⟩ := hY₀ Y ((le_max_left _ _).trans hY)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  let Q : ℕ := ⌊(Y : ℝ) ^ η⌋₊
  have hQ_ge : (Y : ℝ) ^ η / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Y : ℝ) ^ η)
    dsimp only [Q]; linarith
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  let f : ℕ → ℂ := fun q => coefficient (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m q
  have hf0 : f 0 = 0 := by simp [f, coefficient]
  have hsum_norm : Summable (fun q : ℕ => ‖f q‖) := summable_coefficients 1 1 m hm
  have hsum_f : Summable f := hsum_norm.of_norm
  have hOne : f 1 = 1 := by
    dsimp only [f]
    rw [ordinaryCoefficient_eq_majorCoefficient]
    exact Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.coefficient_one m
  let tail : ℕ → ℂ := fun q => if Q < q then f q else 0
  have htail_norm_sum : Summable (fun q : ℕ => ‖tail q‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsum_norm
    dsimp only [tail]; split_ifs <;> simp
  have htail_sum : Summable tail := htail_norm_sum.of_norm
  have hsplit : (∑' q : ℕ, f q) - (∑ q ∈ Finset.Icc 1 Q, f q) = ∑' q : ℕ, tail q := by
    have hfg : (∑ q ∈ Finset.Icc 1 Q, f q) = ∑ q ∈ Finset.range (Q + 1), f q := by
      have hset : Finset.range (Q + 1) = insert 0 (Finset.Icc 1 Q) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), hf0, zero_add]
    rw [hfg]
    have hpart : ∀ q : ℕ, f q = (if q ∈ Finset.range (Q + 1) then f q else 0) + tail q := by
      intro q
      dsimp only [tail]
      by_cases hq : Q < q
      · have hnot : q ∉ Finset.range (Q + 1) := by simp only [Finset.mem_range]; omega
        simp [hq, hnot]
      · have hmem : q ∈ Finset.range (Q + 1) := by simp only [Finset.mem_range]; omega
        simp [hq, hmem]
    have hfin_sum : Summable (fun q : ℕ => if q ∈ Finset.range (Q + 1) then f q else 0) :=
      summable_of_ne_finset_zero (s := Finset.range (Q + 1)) (fun q hq => by simp [hq])
    have htsum_eq : (∑' q : ℕ, f q) =
        (∑' q : ℕ, if q ∈ Finset.range (Q + 1) then f q else 0) + ∑' q : ℕ, tail q := by
      rw [← hfin_sum.tsum_add htail_sum]
      exact tsum_congr hpart
    have hfin_eq : (∑' q : ℕ, if q ∈ Finset.range (Q + 1) then f q else 0) =
        ∑ q ∈ Finset.range (Q + 1), f q := by
      rw [tsum_eq_sum (s := Finset.range (Q + 1)) (fun q hq => by simp [hq])]
      exact Finset.sum_congr rfl (fun q hq => by simp [hq])
    rw [hfin_eq] at htsum_eq
    rw [htsum_eq, add_sub_cancel_left]
  -- Bound ∑' q, ‖tail q‖ via le_of_tendsto on Finset.range N
  have htail_bound : (∑' q : ℕ, ‖tail q‖) ≤ C_t * (m : ℝ) ^ (η / 8) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have htend : Tendsto (fun N : ℕ => ∑ q ∈ Finset.range N, ‖tail q‖) atTop (𝓝 (∑' q : ℕ, ‖tail q‖)) :=
      htail_norm_sum.hasSum.tendsto_sum_nat
    refine le_of_tendsto htend (Filter.Eventually.of_forall (fun N => ?_))
    have hrew : (∑ q ∈ Finset.range N, ‖tail q‖) =
        ∑ q ∈ (Finset.range N).filter (fun k : ℕ => (Q : ℝ) < (k : ℝ)), ‖f q‖ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      dsimp only [tail]
      by_cases hq : Q < q
      · have hqR : (Q : ℝ) < (q : ℝ) := by exact_mod_cast hq
        simp [hq, hqR]
      · have hqR : ¬ (Q : ℝ) < (q : ℝ) := by exact_mod_cast hq
        simp [hq, hqR]
    rw [hrew]
    have hT := hTail (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) hprim1 hprim1
      m hm (Q : ℝ) hQ_pos (Finset.range N)
    dsimp only at hT
    have hlcm : Nat.lcm 1 1 = 1 := by decide
    rw [hlcm] at hT
    have hcoeff1 : ‖coefficient (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) m 1‖ = 1 := by
      change ‖f 1‖ = 1; rw [hOne, norm_one]
    rw [hcoeff1, Nat.cast_one, Real.one_rpow, one_mul, one_mul] at hT
    simpa only [f, neg_div] using hT
  have htail_small : (∑' q : ℕ, ‖tail q‖) ≤ c_ss / 2 := by
    have hm_pow : (m : ℝ) ^ (η / 8) ≤ (2 : ℝ) ^ (η / 8) * (Y : ℝ) ^ (η / 8) := by
      rw [← Real.mul_rpow (by norm_num) hY0.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm2Y) (by positivity)
    have hQ_pow : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 4)) := by
      calc
        (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((Y : ℝ) ^ η / 2) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQ_ge (by norm_num)
        _ = ((Y : ℝ) ^ η) ^ (-(1 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
          Real.div_rpow (by positivity) (by norm_num) _
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 4)) := by
          rw [← Real.rpow_mul hY0.le, Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
          congr 2; ring
    calc
      (∑' q : ℕ, ‖tail q‖) ≤ C_t * (m : ℝ) ^ (η / 8) * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := htail_bound
      _ ≤ C_t * ((2 : ℝ) ^ (η / 8) * (Y : ℝ) ^ (η / 8)) * ((2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 4))) := by
            gcongr
      _ = C_t * (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (1 / 4 : ℝ) * ((Y : ℝ) ^ (η / 8) * (Y : ℝ) ^ (-(η / 4))) := by ring
      _ = C_t * (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(η / 8)) := by
            rw [← Real.rpow_add hY0]; congr 2; ring
      _ ≤ c_ss / 2 := hsmall
  have hre_err : |globalOrdinarySingularSeries m - (∑ q ∈ Finset.Icc 1 Q, f q).re| ≤ c_ss / 2 := by
    have heq : globalOrdinarySingularSeries m - (∑ q ∈ Finset.Icc 1 Q, f q).re = (∑' q : ℕ, tail q).re := by
      unfold globalOrdinarySingularSeries
      change (∑' q : ℕ, f q).re - (∑ q ∈ Finset.Icc 1 Q, f q).re = _
      rw [← Complex.sub_re, hsplit]
    rw [heq]
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm htail_norm_sum).trans htail_small)
  have hpos := hSS_pos m hm heven
  linarith [(abs_le.mp hre_err).2]

end SingularSeriesTrunc

/-! ### Section 6: Major-Arc Character Expansion and Uniform Lower Bound -/

section MajorArcs

open Goldbach GoldbachZeroFree GoldbachTwistedMellin GoldbachSmoothWindow
open GoldbachSmoothMellin GoldbachSignedPairs GoldbachPintzScales GoldbachPintzFamily
open GoldbachTypeII GoldbachConductorRegroup GoldbachDensitySlices
open Conjectures.Goldbach.TwistedGoldbachSingularSeries
open GoldbachPolynomialMinor205 (wave)
open scoped ComplexConjugate Classical

private instance conductor_neZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    NeZero χ.conductor :=
  ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (NeZero.pos q)).ne'⟩

private theorem continuous_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem setIntegral_Icc_finset_sum_complex {ι : Type*} (s : Finset ι)
    (a b : ℝ) (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in Set.Icc a b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in Set.Icc a b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hc1 : Continuous (f x) := hf x (Finset.mem_insert_self x t)
    have hc2 : Continuous (fun y => ∑ i ∈ t, f i y) :=
      continuous_finset_sum_complex t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add hc1.integrableOn_Icc hc2.integrableOn_Icc,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Inner prime band (M, 2M - 1] for the larger prime factor p2. -/
def P2Band (M : ℕ) : Finset ℕ :=
  (Finset.Ioc M (2 * M - 1)).filter Nat.Prime

/-- Weighted bilinear exponential sum over semiprimes p1 * p2 in the dyadic shell P. -/
noncomputable def shellSum (P M : ℕ) (α : ℝ) : ℂ :=
  ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M,
    (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
      ((Real.log (p₁ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ)) *
      wave (((p₁ * p₂ : ℕ) : ℝ) * α)

/-- Single major arc [a/q - R, a/q + R]. -/
def majorArc (q a : ℕ) (R : ℝ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - R) ((a : ℝ) / (q : ℝ) + R)

/-- Reduced numerators mod q in [0, q). -/
def reducedNumerators (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => q.Coprime a)

/-- Disjoint union of major arcs up to denominator Q with uniform half-width R. -/
def majorUnion (Q : ℕ) (R : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ reducedNumerators q, majorArc q a R

theorem continuous_shellSum (P M : ℕ) : Continuous (shellSum P M) := by
  unfold shellSum wave
  refine continuous_finset_sum_complex _ _ (fun p₁ _ => continuous_finset_sum_complex _ _ (fun p₂ _ => ?_))
  fun_prop

theorem sum_log_primes_le (N : ℕ) :
    (∑ p ∈ (Finset.range (2 * N + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤ 4 * (N : ℝ) := by
  have h2 : Chebyshev.theta (2 * (N : ℝ)) ≤ Real.log 4 * (2 * (N : ℝ)) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
  have heq : (∑ p ∈ (Finset.range (2 * N + 1)).filter Nat.Prime, Real.log (p : ℝ)) =
      Chebyshev.theta (2 * (N : ℝ)) := by
    unfold Chebyshev.theta
    have hfl : ⌊2 * (N : ℝ)⌋₊ = 2 * N := by exact_mod_cast Nat.floor_natCast (2 * N)
    rw [hfl]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp1, hp2⟩; exact ⟨⟨hp2.pos, by omega⟩, hp2⟩
    · rintro ⟨⟨_, hp1⟩, hp2⟩; exact ⟨by omega, hp2⟩
  rw [heq]
  nlinarith

theorem sum_log_P1Band_le (P : ℕ) :
    (∑ p ∈ P1Band P, Real.log (p : ℝ)) ≤ 4 * (P : ℝ) := by
  have hsub : P1Band P ⊆ (Finset.range (2 * P + 1)).filter Nat.Prime := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Ioc.mp hm.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_log_primes_le P)
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

theorem sum_log_P2Band_le (M : ℕ) :
    (∑ p ∈ P2Band M, Real.log (p : ℝ)) ≤ 4 * (M : ℝ) := by
  have hsub : P2Band M ⊆ (Finset.range (2 * M + 1)).filter Nat.Prime := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hle := (Finset.mem_Ioc.mp hm.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_log_primes_le M)
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)

theorem norm_shellSum_le (P M : ℕ) (α : ℝ) :
    ‖shellSum P M α‖ ≤ 16 * (P : ℝ) * (M : ℝ) := by
  unfold shellSum
  calc
    ‖∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, _‖
        ≤ ∑ p₁ ∈ P1Band P, ‖∑ p₂ ∈ P2Band M, _‖ := norm_sum_le _ _
    _ ≤ ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M,
          ‖(scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) * ((Real.log (p₁ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ)) *
            wave (((p₁ * p₂ : ℕ) : ℝ) * α)‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) := by
          apply Finset.sum_le_sum
          intro p₁ hp₁
          apply Finset.sum_le_sum
          intro p₂ hp₂
          have h1 : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.one_le)
          have h2 : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp₂).2.one_le)
          have hW : ‖wave (((p₁ * p₂ : ℕ) : ℝ) * α)‖ = 1 := by unfold wave; exact Complex.norm_exp_ofReal_mul_I _
          unfold scaledWeight
          rw [norm_mul, norm_mul, norm_mul, hW, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (weight_range _).1, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
          exact mul_le_of_le_one_left (mul_nonneg h1 h2) (weight_range _).2
    _ = (∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ)) * (∑ p₂ ∈ P2Band M, Real.log (p₂ : ℝ)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (4 * (P : ℝ)) * (4 * (M : ℝ)) :=
          mul_le_mul (sum_log_P1Band_le P) (sum_log_P2Band_le M)
            (Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
            (by positivity)
    _ = 16 * (P : ℝ) * (M : ℝ) := by ring

theorem majorArc_subset_fund {Q q a : ℕ} {R : ℝ}
    (hQ : 1 ≤ Q) (hR : 0 < R) (hsep : 2 * R < 1 / (Q : ℝ) ^ 2)
    (hq : q ∈ Finset.Icc 1 Q) (ha : a ∈ reducedNumerators q) :
    majorArc q a R ⊆ Set.Icc (-R) (1 - R) := by
  intro x hx
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  have hQ0 : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have ha_cop : q.Coprime a := (Finset.mem_filter.mp ha).2
  have h2R1 : 2 * R < 1 := by
    have : 1 / (Q : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  by_cases hq_eq : q = 1
  · subst hq_eq
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [majorArc, Nat.cast_zero, Nat.cast_one, zero_div, zero_sub, zero_add] at hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  · have hq2 : 2 ≤ q := by omega
    have ha_le : a + 1 ≤ q := by omega
    have hfrac_nonneg : 0 ≤ (a : ℝ) / (q : ℝ) := by positivity
    have hfrac_hi : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (Q : ℝ) ^ 2 := by
      have h1 : (a : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hq0]
        exact_mod_cast ha_le
      have h2 : 1 / (Q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
        apply one_div_le_one_div_of_le hq0
        have hqle : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
        nlinarith
      linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem majorUnion_subset_fund {Q : ℕ} {R : ℝ}
    (hQ : 1 ≤ Q) (hR : 0 < R) (hsep : 2 * R < 1 / (Q : ℝ) ^ 2) :
    majorUnion Q R ⊆ Set.Icc (-R) (1 - R) := by
  unfold majorUnion
  intro x hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨q, hq, a, ha, hmem⟩ := hx
  exact majorArc_subset_fund hQ hR hsep hq ha hmem

theorem measurableSet_majorUnion (Q : ℕ) (R : ℝ) : MeasurableSet (majorUnion Q R) := by
  unfold majorUnion
  refine Finset.measurableSet_biUnion _ (fun q _ => ?_)
  exact Finset.measurableSet_biUnion _ (fun a _ => measurableSet_Icc)

theorem majorArc_pairwiseDisjoint {Q : ℕ} {R : ℝ}
    (hQ : 1 ≤ Q) (hsep : 2 * R < 1 / (Q : ℝ) ^ 2) :
    ((Finset.Icc 1 Q).sigma reducedNumerators : Set (Σ _q : ℕ, ℕ)).PairwiseDisjoint
      (fun p => majorArc p.1 p.2 R) := by
  rintro ⟨q₁, a₁⟩ h₁ ⟨q₂, a₂⟩ h₂ hne
  rw [Finset.mem_coe, Finset.mem_sigma] at h₁ h₂
  change Disjoint (majorArc q₁ a₁ R) (majorArc q₂ a₂ R)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hq1_pos : 1 ≤ q₁ := (Finset.mem_Icc.mp h₁.1).1
  have hq2_pos : 1 ≤ q₂ := (Finset.mem_Icc.mp h₂.1).1
  have hq1_le : q₁ ≤ Q := (Finset.mem_Icc.mp h₁.1).2
  have hq2_le : q₂ ≤ Q := (Finset.mem_Icc.mp h₂.1).2
  have hcop1 : q₁.Coprime a₁ := (Finset.mem_filter.mp h₁.2).2
  have hcop2 : q₂.Coprime a₂ := (Finset.mem_filter.mp h₂.2).2
  have hq1R : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1_pos
  have hq2R : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq2_pos
  have hdiff : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤ 2 * R := by
    have h1 : |(a₁ : ℝ) / (q₁ : ℝ) - x| ≤ R := abs_le.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
    have h2 : |x - (a₂ : ℝ) / (q₂ : ℝ)| ≤ R := abs_le.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    calc
      |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)|
          = |((a₁ : ℝ) / (q₁ : ℝ) - x) + (x - (a₂ : ℝ) / (q₂ : ℝ))| := by ring_nf
      _ ≤ |(a₁ : ℝ) / (q₁ : ℝ) - x| + |x - (a₂ : ℝ) / (q₂ : ℝ)| := abs_add_le _ _
      _ ≤ 2 * R := by linarith
  have hlt : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| < 1 / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have hqprod : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq1_le
      have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq2_le
      nlinarith
    have hinv : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hqprod
    linarith
  have hcross : |(a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)| < 1 := by
    have heq : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
        ((a₁ : ℝ) * (q₂ : ℝ) - (a₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      field_simp [hq1R.ne', hq2R.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hq1R hq2R), div_lt_div_iff_of_pos_right (mul_pos hq1R hq2R)] at hlt
    exact hlt
  have hInt : ((a₁ * q₂ : ℤ) - (a₂ * q₁ : ℤ)) = 0 := by
    have hR : |(((a₁ * q₂ : ℤ) - (a₂ * q₁ : ℤ) : ℤ) : ℝ)| < 1 := by
      push_cast; exact hcross
    have hZ : |(a₁ * q₂ : ℤ) - (a₂ * q₁ : ℤ)| < 1 := by exact_mod_cast hR
    exact Int.abs_lt_one_iff.mp hZ
  have hnat : a₁ * q₂ = a₂ * q₁ := by
    have hZeq : ((a₁ * q₂ : ℕ) : ℤ) = ((a₂ * q₁ : ℕ) : ℤ) := by
      have h0 := sub_eq_zero.mp hInt
      exact_mod_cast h0
    exact_mod_cast hZeq
  have hdvd1 : q₁ ∣ q₂ := hcop1.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
  have hdvd2 : q₂ ∣ q₁ := hcop2.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
  have hqeq : q₁ = q₂ := Nat.dvd_antisymm hdvd1 hdvd2
  subst hqeq
  have haeq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hq1_pos hnat
  subst haeq
  exact hne rfl

theorem setIntegral_majorUnion {Q : ℕ} {R : ℝ} (hQ : 1 ≤ Q) (hR : 0 ≤ R)
    (hsep : 2 * R < 1 / (Q : ℝ) ^ 2) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ α in majorUnion Q R, f α) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ reducedNumerators q,
        ∫ β in Set.Icc (-R) R, f ((a : ℝ) / (q : ℝ) + β) := by
  let S := (Finset.Icc 1 Q).sigma reducedNumerators
  have hU : majorUnion Q R = ⋃ p ∈ S, majorArc p.1 p.2 R := by
    ext x
    simp only [majorUnion, S, Set.mem_iUnion, Finset.mem_sigma]
    constructor
    · rintro ⟨q, hq, a, ha, hx⟩; exact ⟨⟨q, a⟩, ⟨hq, ha⟩, hx⟩
    · rintro ⟨⟨q, a⟩, ⟨hq, ha⟩, hx⟩; exact ⟨q, hq, a, ha, hx⟩
  rw [hU, integral_biUnion_finset S (s := fun p => majorArc p.1 p.2 R)
    (fun _ _ => measurableSet_Icc)
    (majorArc_pairwiseDisjoint hQ hsep) (fun p _ => hf.integrableOn_Icc)]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  unfold majorArc
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / (q : ℝ) - R ≤ (a : ℝ) / (q : ℝ) + R),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hshift := intervalIntegral.integral_comp_add_left f ((a : ℝ) / (q : ℝ)) (a := -R) (b := R)
  rw [show (a : ℝ) / (q : ℝ) + -R = (a : ℝ) / (q : ℝ) - R by ring] at hshift
  exact hshift.symm

private theorem additiveWeight_eq_amplitude_inv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ℕ) :
    additiveWeight (a : ZMod q) χ = amplitude χ⁻¹ a := by
  rw [weight_expansion]
  unfold amplitude gaussSum
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [AddChar.mulShift_apply, mul_comm]
  congr 1
  by_cases hr : IsUnit r
  · exact MulChar.star_apply' χ r
  · rw [MulChar.map_nonunit χ hr, MulChar.map_nonunit χ⁻¹ hr, map_zero]

private theorem stdAddChar_nat_mul_eq {q : ℕ} [NeZero q] (a k : ℕ) :
    ZMod.stdAddChar ((a : ZMod q) * (k : ZMod q)) = wave (((a : ℝ) / (q : ℝ)) * (k : ℝ)) := by
  have h := ZMod.stdAddChar_coe (N := q) (a * k : ℕ)
  push_cast at h
  rw [h]
  unfold wave
  congr 1
  push_cast
  ring

private theorem wave_mul_eq_sum_characters {q : ℕ} [NeZero q] (a k : ℕ) (hk : IsUnit (k : ZMod q)) :
    wave (((a : ℝ) / (q : ℝ)) * (k : ℝ)) =
      ∑ χ : DirichletCharacter ℂ q, amplitude χ⁻¹ a * χ (k : ZMod q) := by
  rw [← stdAddChar_nat_mul_eq]
  have hinv := additiveWeight_inversion (q := q) (a : ZMod q) (k : ZMod q)
  rw [ite_eq_left hk] at hinv
  rw [← hinv]
  apply Finset.sum_congr rfl
  intro χ _
  rw [additiveWeight_eq_amplitude_inv]

private theorem norm_amplitude_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ℕ) :
    ‖amplitude χ a‖ ≤ 1 := by
  unfold amplitude gaussSum
  rw [norm_div, Complex.norm_natCast]
  have hφ : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  rw [div_le_one hφ]
  have hfilt : (∑ x : ZMod q, χ x * ZMod.stdAddChar.mulShift (a : ZMod q) x) =
      ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        χ x * ZMod.stdAddChar.mulShift (a : ZMod q) x := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hnu : ¬ IsUnit x := fun hu => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu⟩)
    rw [MulChar.map_nonunit χ hnu, zero_mul]
  rw [hfilt]
  have hcard : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = q.totient := by
    have hbij : (Finset.univ : Finset (ZMod q)).filter IsUnit =
        (Finset.univ : Finset (ZMod q)ˣ).map ⟨(↑), Units.val_injective⟩ := by
      ext r; simp [IsUnit]
    rw [hbij, Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient]
  calc
    ‖∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
        χ x * ZMod.stdAddChar.mulShift (a : ZMod q) x‖
        ≤ ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit,
            ‖χ x * ZMod.stdAddChar.mulShift (a : ZMod q) x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          rw [norm_mul, AddChar.mulShift_apply]
          have h1 : ‖χ x‖ ≤ 1 := χ.norm_le_one x
          have h2 : ‖ZMod.stdAddChar ((a : ZMod q) * x)‖ = 1 := by
            rw [← ZMod.natCast_zmod_val x, stdAddChar_nat_mul_eq]
            unfold wave
            exact Complex.norm_exp_ofReal_mul_I _
          rw [h2, mul_one]
          exact h1
    _ = (q.totient : ℝ) := by simp [hcard]

private theorem primitiveCharacter_apply_prime_gt {q p : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : Nat.Prime p) (hpgt : q < p) :
    χ (p : ZMod q) = χ.primitiveCharacter (p : ZMod χ.conductor) := by
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hpgt)
  have hu : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]
  rw [← hu.unit_spec]
  simp only [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.castHom_apply]
  rw [hu.unit_spec, ZMod.cast_natCast χ.conductor_dvd_level p]

/-- Exact character-primitive decomposition of shellSum on a major arc (q, a)
whenever q < min P M (so every prime in P1Band P and P2Band M is coprime to q). -/
theorem shellSum_majorArc_eq {P M q : ℕ} [NeZero q] (hqP : q < P) (hqM : q < M) (a : ℕ) (β : ℝ) :
    shellSum P M ((a : ℝ) / (q : ℝ) + β) =
      ∑ χ : DirichletCharacter ℂ q, amplitude χ⁻¹ a *
        ∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
          ∑ p₂ ∈ P2Band M, (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
            ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
              phase (2 * Real.pi * (p₁ : ℝ) * β) p₂) := by
  unfold shellSum
  have hterm (p₁ : ℕ) (hp₁ : p₁ ∈ P1Band P) (p₂ : ℕ) (hp₂ : p₂ ∈ P2Band M) :
      (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) * ((Real.log (p₁ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ)) *
        wave (((p₁ * p₂ : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
      ∑ χ : DirichletCharacter ℂ q, amplitude χ⁻¹ a *
        ((Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
          ((scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
            ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
              phase (2 * Real.pi * (p₁ : ℝ) * β) p₂))) := by
    have hpr1 : Nat.Prime p₁ := (Finset.mem_filter.mp hp₁).2
    have hpr2 : Nat.Prime p₂ := (Finset.mem_filter.mp hp₂).2
    have hp1gt : q < p₁ := hqP.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1
    have hp2gt : q < p₂ := hqM.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1
    have hcop1 : Nat.Coprime p₁ q := hpr1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hp1gt)
    have hcop2 : Nat.Coprime p₂ q := hpr2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) hp2gt)
    have hcop12 : Nat.Coprime (p₁ * p₂) q := hcop1.mul_left hcop2
    have hu12 : IsUnit ((p₁ * p₂ : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime (p₁ * p₂) q).mpr hcop12
    have hwave : wave (((p₁ * p₂ : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
        wave (((a : ℝ) / (q : ℝ)) * ((p₁ * p₂ : ℕ) : ℝ)) * phase (2 * Real.pi * (p₁ : ℝ) * β) p₂ := by
      unfold wave phase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hwave, wave_mul_eq_sum_characters a (p₁ * p₂) hu12, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Nat.cast_mul, map_mul, primitiveCharacter_apply_prime_gt χ hpr1 hp1gt,
      primitiveCharacter_apply_prime_gt χ hpr2 hp2gt]
    ring
  calc
    (∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M,
        (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) * ((Real.log (p₁ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ)) *
          wave (((p₁ * p₂ : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        = ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ χ : DirichletCharacter ℂ q,
            amplitude χ⁻¹ a * ((Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              ((scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
                  phase (2 * Real.pi * (p₁ : ℝ) * β) p₂))) :=
          Finset.sum_congr rfl (fun p₁ hp₁ => Finset.sum_congr rfl (fun p₂ hp₂ => hterm p₁ hp₁ p₂ hp₂))
    _ = ∑ p₁ ∈ P1Band P, ∑ χ : DirichletCharacter ℂ q, ∑ p₂ ∈ P2Band M,
            amplitude χ⁻¹ a * ((Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              ((scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
                  phase (2 * Real.pi * (p₁ : ℝ) * β) p₂))) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M,
            amplitude χ⁻¹ a * ((Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              ((scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
                  phase (2 * Real.pi * (p₁ : ℝ) * β) p₂))) := Finset.sum_comm
    _ = _ := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p₁ _
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Spectral mode indexing the major-arc model: either the principal pole
or a near-edge zero of a primitive character of conductor <= Q. -/
abbrev ShellMode : Type := Option (ℂ ⊕ (Σ d : ℕ, DirichletCharacter ℂ d × ℂ))

abbrev ShellMode.pole : ShellMode := none
abbrev ShellMode.princZero (z : ℂ) : ShellMode := some (Sum.inl z)
abbrev ShellMode.nonprincZero (d : ℕ) (α : DirichletCharacter ℂ d) (z : ℂ) : ShellMode :=
  some (Sum.inr ⟨d, α, z⟩)

def modeLevel : ShellMode → ℕ
  | none => 1
  | some (Sum.inl _) => 1
  | some (Sum.inr ⟨d, _, _⟩) => d

noncomputable def modeChar : (m : ShellMode) → DirichletCharacter ℂ (modeLevel m)
  | none => 1
  | some (Sum.inl _) => 1
  | some (Sum.inr ⟨_, α, _⟩) => α

def modeExp : ShellMode → ℂ
  | none => 1
  | some (Sum.inl z) => z
  | some (Sum.inr ⟨_, _, z⟩) => z

noncomputable def modeOrderNat : ShellMode → ℕ
  | none => 1
  | some (Sum.inl z) => analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z
  | some (Sum.inr ⟨d, α, z⟩) => if hd : d ≠ 0 then
      let _ : NeZero d := ⟨hd⟩
      analyticOrderNatAt (regularizedL α) z
    else 0

noncomputable def modeSign : ShellMode → ℂ
  | none => 1
  | some (Sum.inl z) => -(analyticOrderNatAt (regularizedL (1 : DirichletCharacter ℂ 1)) z : ℂ)
  | some (Sum.inr ⟨d, α, z⟩) => if hd : d ≠ 0 then
      let _ : NeZero d := ⟨hd⟩
      (0 - (analyticOrderNatAt (regularizedL α) z : ℂ))
    else 0

noncomputable def modeWeight (M : ℕ) (m : ShellMode) : ℝ :=
  (modeOrderNat m : ℝ) * (M : ℝ) ^ ((modeExp m).re - 1)

noncomputable def modeProfile (P M : ℕ) (m : ShellMode) (β : ℝ) : ℂ :=
  modeSign m * shellProfile P M (fun p => modeChar m (p : ZMod (modeLevel m))) (modeExp m) β

noncomputable def shellModes (Q : ℕ) (T₀ : ℝ) : Finset ShellMode :=
  insert ShellMode.pole
    (((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero) ∪
      ((familyZeroTags Q (1 - loss) T₀).image
        (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)))

noncomputable def charModel (P M : ℕ) (T₀ : ℝ) {d : ℕ} [NeZero d]
    (α : DirichletCharacter ℂ d) (β : ℝ) : ℂ :=
  principalFlag α * shellProfile P M (fun p => α (p : ZMod d)) 1 β -
    ∑ z ∈ nearZeros α T₀,
      (analyticOrderNatAt (regularizedL α) z : ℂ) *
        shellProfile P M (fun p => α (p : ZMod d)) z β

noncomputable def arcModel (P M : ℕ) (T₀ : ℝ) (q : ℕ) [NeZero q] (a : ℕ) (β : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    amplitude χ⁻¹ a * charModel P M T₀ χ.primitiveCharacter β

private theorem modeLevel_pos {Q : ℕ} {T₀ : ℝ} {m : ShellMode} (hm : m ∈ shellModes Q T₀) :
    0 < modeLevel m := by
  unfold shellModes at hm
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · exact Nat.zero_lt_one
  · rcases Finset.mem_union.mp hm' with h1 | h2
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      exact Nat.zero_lt_one
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h2
      exact Nat.succ_pos _

private theorem modeChar_isPrimitive {Q : ℕ} {T₀ : ℝ} {m : ShellMode} (hm : m ∈ shellModes Q T₀) :
    (modeChar m).IsPrimitive := by
  unfold shellModes at hm
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · change (1 : DirichletCharacter ℂ 1).conductor = 1
    exact DirichletCharacter.conductor_one
  · rcases Finset.mem_union.mp hm' with h1 | h2
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      change (1 : DirichletCharacter ℂ 1).conductor = 1
      exact DirichletCharacter.conductor_one
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
      exact (mem_primitiveNonprincipalFamily.mp (Finset.mem_sigma.mp hr).1).1

private theorem modeExp_re_le_one {Q : ℕ} {T₀ : ℝ} {m : ShellMode} (hm : m ∈ shellModes Q T₀) :
    (modeExp m).re ≤ 1 := by
  unfold shellModes at hm
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · simp [modeExp]
  · rcases Finset.mem_union.mp hm' with h1 | h2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
      exact (GoldbachDensitySlices.mem_densityZeros.mp hz).2.1
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h2
      exact (GoldbachDensitySlices.mem_densityZeros.mp (Finset.mem_sigma.mp hr).2).2.1

private theorem norm_modeSign_eq (m : ShellMode) : ‖modeSign m‖ = (modeOrderNat m : ℝ) := by
  rcases m with _ | (z | ⟨d, α, z⟩)
  · simp [modeSign, modeOrderNat]
  · simp [modeSign, modeOrderNat]
  · dsimp only [modeSign, modeOrderNat]
    split_ifs <;> simp

private theorem modeProfile_continuous (P M : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M) (m : ShellMode) :
    Continuous (modeProfile P M m) := by
  unfold modeProfile
  have h1 : shellProfile P M (fun p => modeChar m (p : ZMod (modeLevel m))) (modeExp m) =
      𝓕⁻ (shellDensity P M (fun p => modeChar m (p : ZMod (modeLevel m))) (modeExp m)) :=
    funext (fun β => (inverse_fourier_shellDensity hP hM _ _ β).symm)
  rw [h1]
  refine continuous_const.mul (continuous_inv_fourier ?_)
  exact (shellDensity_smooth hM _ _).continuous.integrable_of_hasCompactSupport (shellDensity_compact hP hM _ _)

private theorem arcModel_continuous (P M : ℕ) (hP : 1 ≤ P) (hM : 1 ≤ M) (T₀ : ℝ)
    (q : ℕ) [NeZero q] (a : ℕ) : Continuous (arcModel P M T₀ q a) := by
  unfold arcModel charModel
  refine continuous_finset_sum_complex _ _ (fun χ _ => continuous_const.mul ?_)
  have hsp (s : ℂ) : Continuous (shellProfile P M (fun p => χ.primitiveCharacter (p : ZMod χ.conductor)) s) := by
    have h1 : shellProfile P M (fun p => χ.primitiveCharacter (p : ZMod χ.conductor)) s =
        𝓕⁻ (shellDensity P M (fun p => χ.primitiveCharacter (p : ZMod χ.conductor)) s) :=
      funext (fun β => (inverse_fourier_shellDensity hP hM _ _ β).symm)
    rw [h1]
    exact continuous_inv_fourier
      ((shellDensity_smooth hM _ _).continuous.integrable_of_hasCompactSupport (shellDensity_compact hP hM _ _))
  exact (continuous_const.mul (hsp 1)).sub
    (continuous_finset_sum_complex _ _ (fun z _ => continuous_const.mul (hsp z)))

private theorem nonprinc_tag_inj {Q : ℕ} :
    Function.Injective (fun r : Σ c : Σ d : Fin Q, DirichletCharacter ℂ (d.val + 1), ℂ =>
      ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2) := by
  rintro ⟨⟨⟨d₁, hd₁⟩, α₁⟩, z₁⟩ ⟨⟨⟨d₂, hd₂⟩, α₂⟩, z₂⟩ h
  have h1 := Sum.inr.inj (Option.some.inj h)
  injection h1 with hd hp
  have hdeq : d₁ = d₂ := Nat.succ.inj hd
  subst hdeq
  have hpeq : (α₁, z₁) = (α₂, z₂) := eq_of_heq hp
  rcases Prod.mk.inj hpeq with ⟨rfl, rfl⟩
  rfl

private theorem eq_dite_of_pos {p : Prop} {h : Decidable p} {α : Sort*}
    {t : p → α} {e : ¬ p → α} (hp : p) {x : α} (hx : x = t hp) :
    x = dite p t e := by
  cases h with
  | isTrue hp' => exact hx
  | isFalse hnp => exact absurd hp hnp

/-- Regroup arcModel over the global finite mode set shellModes Q T₀. -/
theorem arcModel_eq_sum_modes {P M Q q : ℕ} [NeZero q] (T₀ : ℝ)
    (hqQ : q ≤ Q) (a : ℕ) (β : ℝ) :
    arcModel P M T₀ q a β =
      ∑ m ∈ shellModes Q T₀,
        if h : modeLevel m ∣ q then
          amplitude (DirichletCharacter.changeLevel h (modeChar m))⁻¹ a * modeProfile P M m β
        else 0 := by
  unfold arcModel
  let F : (r : ℕ) → DirichletCharacter ℂ r → ℂ := fun r ψ =>
    if h : r ∣ q then
      have hr0 : r ≠ 0 := fun e => NeZero.ne q (Nat.eq_zero_of_zero_dvd (e ▸ h))
      let _ : NeZero r := ⟨hr0⟩
      amplitude (DirichletCharacter.changeLevel h ψ)⁻¹ a * charModel P M T₀ ψ β
    else 0
  have hLHS : (∑ χ : DirichletCharacter ℂ q, amplitude χ⁻¹ a * charModel P M T₀ χ.primitiveCharacter β) =
      ∑ χ : DirichletCharacter ℂ q, F χ.conductor χ.primitiveCharacter := by
    apply Finset.sum_congr rfl
    intro χ _
    dsimp only [F]
    rw [dif_pos χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  rw [hLHS, sum_by_conductor q F]
  -- Split q.divisors into {1} and {r ∈ q.divisors | r ≠ 1}
  have h1mem : 1 ∈ q.divisors := Nat.one_mem_divisors.mpr (NeZero.ne q)
  rw [← Finset.add_sum_erase _ _ h1mem]
  -- Evaluate the r = 1 term
  have hr1_chars : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (fun ψ => ψ.IsPrimitive) = {1} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext x
      have hx : x = 1 := Subsingleton.elim x 1
      simp [hx]
    · rintro rfl
      change (1 : DirichletCharacter ℂ 1).conductor = 1
      exact DirichletCharacter.conductor_one
  have hTerm1 : (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (fun ψ => ψ.IsPrimitive), F 1 ψ) =
      amplitude (DirichletCharacter.changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1))⁻¹ a *
        modeProfile P M ShellMode.pole β +
      ∑ z ∈ nearZeros (1 : DirichletCharacter ℂ 1) T₀,
        amplitude (DirichletCharacter.changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1))⁻¹ a *
          modeProfile P M (ShellMode.princZero z) β := by
    rw [hr1_chars, Finset.sum_singleton]
    dsimp only [F, charModel, modeProfile, modeSign, modeChar, modeLevel, modeExp]
    rw [dite_eq_left (one_dvd q)]
    simp only [principalFlag, ite_true, one_mul]
    rw [mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine congrArg (fun S : ℂ =>
      amplitude (DirichletCharacter.changeLevel (one_dvd q) (1 : DirichletCharacter ℂ 1))⁻¹ a *
        shellProfile P M (fun p => (1 : DirichletCharacter ℂ 1) (p : ZMod 1)) 1 β + S)
      (Finset.sum_congr rfl fun z _ => ?_)
    rw [neg_mul, mul_neg]
    rfl
  -- Evaluate the nonprincipal r ≠ 1 sum on the LHS
  have hTermNonprinc :
      (∑ r ∈ q.divisors.erase 1,
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive), F r ψ) =
      ∑ tag ∈ familyZeroTags Q (1 - loss) T₀,
        if h : (tag.1.1.val + 1) ∣ q then
          amplitude (DirichletCharacter.changeLevel h tag.1.2)⁻¹ a *
            modeProfile P M (ShellMode.nonprincZero (tag.1.1.val + 1) tag.1.2 tag.2) β
        else 0 := by
    symm
    unfold familyZeroTags
    rw [Finset.sum_sigma]
    -- Map each c ∈ primitiveNonprincipalFamily Q with (c.1.val + 1) ∣ q to (r, ψ)
    let G (r : ℕ) (ψ : DirichletCharacter ℂ r) : ℂ :=
      if h : r ∣ q then
        have hr0 : r ≠ 0 := fun e => NeZero.ne q (Nat.eq_zero_of_zero_dvd (e ▸ h))
        let _ : NeZero r := ⟨hr0⟩
        ∑ z ∈ nearZeros ψ T₀,
          amplitude (DirichletCharacter.changeLevel h ψ)⁻¹ a *
            modeProfile P M (ShellMode.nonprincZero r ψ z) β
      else 0
    have hinner (c : Σ d : Fin Q, DirichletCharacter ℂ (d.val + 1)) :
        (∑ z ∈ densityZeros c.2 (1 - loss) T₀,
          if h : (c.1.val + 1) ∣ q then
            amplitude (DirichletCharacter.changeLevel h c.2)⁻¹ a *
              modeProfile P M (ShellMode.nonprincZero (c.1.val + 1) c.2 z) β
          else 0) = G (c.1.val + 1) c.2 := by
      dsimp only [G]
      by_cases h : (c.1.val + 1) ∣ q
      · rw [dite_eq_left h]
        apply Finset.sum_congr rfl
        intro z _
        rw [dite_eq_left h]
      · rw [dite_eq_right h]
        apply Finset.sum_eq_zero
        intro z _
        rw [dite_eq_right h]
    simp_rw [hinner]
    -- Filter primitiveNonprincipalFamily Q to those dividing q
    have hfilt_fam :
        (∑ c ∈ primitiveNonprincipalFamily Q, G (c.1.val + 1) c.2) =
        ∑ c ∈ (primitiveNonprincipalFamily Q).filter (fun c => (c.1.val + 1) ∣ q), G (c.1.val + 1) c.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c _ hc
      have hnd : ¬ (c.1.val + 1) ∣ q := fun hd => hc (Finset.mem_filter.mpr ⟨‹_›, hd⟩)
      dsimp only [G]; rw [dif_neg hnd]
    rw [hfilt_fam]
    -- Biject filtered family with (q.divisors.erase 1).sigma (primitive chars)
    have hLHS_sig :
        (∑ x ∈ (q.divisors.erase 1).sigma
            (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)),
          F x.1 x.2) =
        ∑ r ∈ q.divisors.erase 1,
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
            F r ψ := by
      rw [Finset.sum_sigma]
    rw [← hLHS_sig]
    refine Finset.sum_bij (fun c _ => (⟨c.1.val + 1, c.2⟩ : Σ r : ℕ, DirichletCharacter ℂ r)) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨hfam, hdvd⟩ := Finset.mem_filter.mp hc
      obtain ⟨hprim, hne1⟩ := mem_primitiveNonprincipalFamily.mp hfam
      have hne_one : c.1.val + 1 ≠ 1 := by
        intro h1
        have h0 : c.1.val = 0 := by omega
        have heq1 : c.2 = 1 := by
          ext x
          have hx : x = 1 := by
            have : Subsingleton (ZMod (c.1.val + 1)) := by rw [h1]; infer_instance
            exact Subsingleton.elim x 1
          rw [hx, Units.val_one, map_one, map_one]
        exact hne1 heq1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hne_one, Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne q⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim⟩⟩
    · intro c₁ _ c₂ _ h
      cases c₁ with | mk d₁ α₁ =>
      cases c₂ with | mk d₂ α₂ =>
      dsimp only at h
      injection h with hd hα
      have hdeq : d₁ = d₂ := Fin.ext (Nat.succ.inj hd)
      subst hdeq
      have hαeq : α₁ = α₂ := eq_of_heq hα
      subst hαeq
      rfl
    · rintro ⟨r, ψ⟩ hx
      obtain ⟨hr_er, hψ_f⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hr1, hr_div⟩ := Finset.mem_erase.mp hr_er
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hr_div
      have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ_f).2
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hdvd (NeZero.pos q)
      have hr_le : r ≤ q := Nat.le_of_dvd (NeZero.pos q) hdvd
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, r = d + 1 := ⟨r - 1, (Nat.sub_add_cancel hr_pos).symm⟩
      have hltQ : d < Q := by omega
      have hne1 : ψ ≠ 1 := by
        intro h1
        have hcond : ψ.conductor = 1 := by rw [h1]; exact DirichletCharacter.conductor_one
        have hcond2 : ψ.conductor = d + 1 := hprim
        rw [hcond] at hcond2
        exact hr1 hcond2.symm
      exact ⟨⟨⟨d, hltQ⟩, ψ⟩,
        Finset.mem_filter.mpr ⟨mem_primitiveNonprincipalFamily.mpr ⟨hprim, hne1⟩, hdvd⟩, rfl⟩
    · intro c hc
      obtain ⟨hfam, hdvd⟩ := Finset.mem_filter.mp hc
      obtain ⟨hprim, hne1⟩ := mem_primitiveNonprincipalFamily.mp hfam
      dsimp only [G, F]
      rw [dite_eq_left hdvd, dite_eq_left hdvd]
      unfold charModel
      rw [principalFlag, ite_eq_right hne1, zero_mul, zero_sub, ← Finset.sum_neg_distrib,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [modeProfile, modeSign, modeChar, modeLevel, modeExp]
      have hne0 : c.1.val + 1 ≠ 0 := Nat.succ_ne_zero _
      rw [dite_eq_left hne0, zero_sub, neg_mul]
      rfl
  -- Now expand RHS over shellModes Q T₀ using disjointness of pole, princZero, nonprincZero
  unfold shellModes
  have hpole_not : ShellMode.pole ∉
      ((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero) ∪
      ((familyZeroTags Q (1 - loss) T₀).image
        (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  have hdisj : Disjoint
      ((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero)
      ((familyZeroTags Q (1 - loss) T₀).image
        (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm2
    cases h
  rw [Finset.sum_insert hpole_not, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
    Finset.sum_image (fun _ _ _ _ h => nonprinc_tag_inj h)]
  rw [hTerm1, hTermNonprinc, add_assoc]
  congr 1
  · exact eq_dite_of_pos (one_dvd q) rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro z _
    exact eq_dite_of_pos (one_dvd q) rfl

private theorem mode_pair_singular_sum {Q q : ℕ} [NeZero q] (T₀ : ℝ) (n : ℕ)
    (m₁ m₂ : ShellMode) :
    (∑ a ∈ reducedNumerators q,
      wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
        (if h₁ : modeLevel m₁ ∣ q then amplitude (DirichletCharacter.changeLevel h₁ (modeChar m₁))⁻¹ a else 0) *
        (if h₂ : modeLevel m₂ ∣ q then amplitude (DirichletCharacter.changeLevel h₂ (modeChar m₂))⁻¹ a else 0)) =
      coefficient (modeChar m₁)⁻¹ (modeChar m₂)⁻¹ n q := by
  unfold coefficient
  rw [dif_pos (NeZero.ne q)]
  by_cases h12 : modeLevel m₁ ∣ q ∧ modeLevel m₂ ∣ q
  · rw [dif_pos h12]
    have hterm (a : ℕ) :
        wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) *
          (if h₁ : modeLevel m₁ ∣ q then amplitude (DirichletCharacter.changeLevel h₁ (modeChar m₁))⁻¹ a else 0) *
          (if h₂ : modeLevel m₂ ∣ q then amplitude (DirichletCharacter.changeLevel h₂ (modeChar m₂))⁻¹ a else 0) =
        ZMod.stdAddChar ((a : ZMod q) * (-(n : ZMod q))) *
          amplitude (DirichletCharacter.changeLevel h12.1 (modeChar m₁)⁻¹) a *
          amplitude (DirichletCharacter.changeLevel h12.2 (modeChar m₂)⁻¹) a := by
      rw [dif_pos h12.1, dif_pos h12.2]
      have hphase : wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) = ZMod.stdAddChar ((a : ZMod q) * (-(n : ZMod q))) := by
        rw [mul_neg, AddChar.map_neg_eq_inv, stdAddChar_nat_mul_eq]
        unfold wave
        rw [← Complex.exp_neg]
        congr 1
        push_cast
        ring
      have hinv1 : (DirichletCharacter.changeLevel h12.1 (modeChar m₁))⁻¹ =
          DirichletCharacter.changeLevel h12.1 (modeChar m₁)⁻¹ :=
        (map_inv (DirichletCharacter.changeLevel h12.1) (modeChar m₁)).symm
      have hinv2 : (DirichletCharacter.changeLevel h12.2 (modeChar m₂))⁻¹ =
          DirichletCharacter.changeLevel h12.2 (modeChar m₂)⁻¹ :=
        (map_inv (DirichletCharacter.changeLevel h12.2) (modeChar m₂)).symm
      rw [hphase, hinv1, hinv2]
    simp_rw [hterm]
    exact reduced_numerators (DirichletCharacter.changeLevel h12.1 (modeChar m₁)⁻¹)
      (DirichletCharacter.changeLevel h12.2 (modeChar m₂)⁻¹) n
  · rw [dif_neg h12]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h1 : modeLevel m₁ ∣ q
    · have h2 : ¬ modeLevel m₂ ∣ q := fun h => h12 ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]

set_option maxHeartbeats 800000 in
/-- Exact bilinear singular-series expansion of the major-arc model integral. -/
theorem major_model_pair_expansion {P M Q : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M) (T₀ R : ℝ) (n : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q,
      if hq : q ≠ 0 then
        let _ : NeZero q := ⟨hq⟩
        ∑ a ∈ reducedNumerators q,
          ∫ β in Set.Icc (-R) R,
            arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
      else 0) =
    ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
      (∑ q ∈ Finset.Icc 1 Q, coefficient (modeChar m₁)⁻¹ (modeChar m₂)⁻¹ n q) *
        ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β) := by
  have hstep (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (if hq0 : q ≠ 0 then
        let _ : NeZero q := ⟨hq0⟩
        ∑ a ∈ reducedNumerators q,
          ∫ β in Set.Icc (-R) R,
            arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
       else 0) =
      ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
        coefficient (modeChar m₁)⁻¹ (modeChar m₂)⁻¹ n q *
          ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β) := by
    have hq0 : q ≠ 0 := (Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    let _ : NeZero q := ⟨hq0⟩
    rw [dif_pos hq0]
    let c (m : ShellMode) (a : ℕ) : ℂ :=
      if h : modeLevel m ∣ q then amplitude (DirichletCharacter.changeLevel h (modeChar m))⁻¹ a else 0
    have ha_eq (a : ℕ) :
        (∫ β in Set.Icc (-R) R,
          arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) =
        ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
          (wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * c m₁ a * c m₂ a) *
            ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β) := by
      have hexp (β : ℝ) :
          arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
          ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
            (wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * c m₁ a * c m₂ a) *
              (modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β)) := by
        rw [arcModel_eq_sum_modes T₀ hqQ a β]
        have hwa : wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
            wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * wave (-(n : ℝ) * β) := by
          unfold wave; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hwa, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m₁ _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m₂ _
        dsimp only [c]
        by_cases h1 : modeLevel m₁ ∣ q <;> by_cases h2 : modeLevel m₂ ∣ q <;> simp [h1, h2] <;> ring
      simp_rw [hexp]
      let K (m₁ m₂ : ShellMode) : ℂ := wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * c m₁ a * c m₂ a
      let termβ (m₁ m₂ : ShellMode) (β : ℝ) : ℂ :=
        K m₁ m₂ * (modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β))
      have hcont_pair (m₁ m₂ : ShellMode) : Continuous (termβ m₁ m₂) :=
        continuous_const.mul
          (((modeProfile_continuous P M hP hM m₁).mul (modeProfile_continuous P M hP hM m₂)).mul
            (by unfold wave; fun_prop))
      have hcont_outer (m₁ : ShellMode) :
          Continuous (fun β => ∑ m₂ ∈ shellModes Q T₀, termβ m₁ m₂ β) :=
        continuous_finset_sum_complex (shellModes Q T₀) (termβ m₁) (fun m₂ _ => hcont_pair m₁ m₂)
      change (∫ β in Set.Icc (-R) R, ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀, termβ m₁ m₂ β) = _
      rw [setIntegral_Icc_finset_sum_complex (shellModes Q T₀) (-R) R
        (fun m₁ β => ∑ m₂ ∈ shellModes Q T₀, termβ m₁ m₂ β) (fun m₁ _ => hcont_outer m₁)]
      apply Finset.sum_congr rfl
      intro m₁ _
      rw [setIntegral_Icc_finset_sum_complex (shellModes Q T₀) (-R) R
        (termβ m₁) (fun m₂ _ => hcont_pair m₁ m₂)]
      apply Finset.sum_congr rfl
      intro m₂ _
      exact integral_const_mul (K m₁ m₂) _
    calc
      (∑ a ∈ reducedNumerators q,
          ∫ β in Set.Icc (-R) R,
            arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          = ∑ a ∈ reducedNumerators q, ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
              (wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * c m₁ a * c m₂ a) *
                ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β) :=
            Finset.sum_congr rfl (fun a _ => ha_eq a)
      _ = ∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀,
            (∑ a ∈ reducedNumerators q, wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ))) * c m₁ a * c m₂ a) *
              ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m₁ _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro m₂ _
            exact (Finset.sum_mul _ _ _).symm
      _ = _ := by
            apply Finset.sum_congr rfl
            intro m₁ _
            apply Finset.sum_congr rfl
            intro m₂ _
            rw [mode_pair_singular_sum (Q := Q) T₀ n m₁ m₂]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m₁ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m₂ _
  exact (Finset.sum_mul _ _ _).symm

private theorem pole_integral_im_zero {P M : ℕ} (hP : 1 ≤ P) (hM : 1 ≤ M) (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ β in Set.Icc (-R) R,
      shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β * wave (-(n : ℝ) * β)).im = 0 := by
  let g : ℝ → ℂ := fun β =>
    shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β * wave (-(n : ℝ) * β)
  have hconj_sp (β : ℝ) : starRingEnd ℂ (shellProfile P M (fun _ => 1) 1 β) = shellProfile P M (fun _ => 1) 1 (-β) := by
    rw [← inverse_fourier_shellDensity hP hM, ← inverse_fourier_shellDensity hP hM,
      Real.fourierInv_eq', Real.fourierInv_eq']
    simp only [Real.inner_apply, smul_eq_mul]
    have hreal (u : ℝ) : starRingEnd ℂ (shellDensity P M (fun _ => 1) 1 u) = shellDensity P M (fun _ => 1) 1 u := by
      unfold shellDensity smoothDensity scaledWeight
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      simp only [map_mul, mul_one, Complex.conj_ofReal, sub_self, Complex.cpow_zero]
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, hreal u]
    congr 2
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hconj_g (β : ℝ) : starRingEnd ℂ (g β) = g (-β) := by
    dsimp only [g]
    rw [map_mul, map_mul, hconj_sp]
    have hw : starRingEnd ℂ (wave (-(n : ℝ) * β)) = wave (-(n : ℝ) * (-β)) := by
      unfold wave
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [hw]
  have hstar_eq : starRingEnd ℂ (∫ β in Set.Icc (-R) R, g β) = ∫ β in Set.Icc (-R) R, g β := by
    rw [← integral_conj]
    have h1 : (∫ β in Set.Icc (-R) R, starRingEnd ℂ (g β)) = ∫ β in Set.Icc (-R) R, g (-β) :=
      setIntegral_congr_fun measurableSet_Icc (fun β _ => hconj_g β)
    rw [h1, MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    have hneg := intervalIntegral.integral_comp_neg g (a := -R) (b := R)
    simpa only [neg_neg] using hneg
  have him := congrArg Complex.im hstar_eq
  simp only [Complex.conj_im] at him
  linarith

private def liftZeroTag {Q Q2 : ℕ} (h : Q ≤ Q2) :
    (Σ _c : Σ d : Fin Q, DirichletCharacter ℂ (d.val + 1), ℂ) →
    (Σ _c : Σ d : Fin Q2, DirichletCharacter ℂ (d.val + 1), ℂ) :=
  fun r => ⟨⟨Fin.castLE h r.1.1, r.1.2⟩, r.2⟩

private theorem liftZeroTag_inj {Q Q2 : ℕ} (h : Q ≤ Q2) : Function.Injective (liftZeroTag h) := by
  rintro ⟨⟨d₁, α₁⟩, z₁⟩ ⟨⟨d₂, α₂⟩, z₂⟩ heq
  dsimp only [liftZeroTag] at heq
  injection heq with hc hz
  injection hc with hd hα
  have hdeq : d₁ = d₂ := Fin.ext (by simpa using congrArg Fin.val hd)
  subst hdeq
  have hαeq : α₁ = α₂ := eq_of_heq hα
  subst hαeq
  subst hz
  rfl

private theorem liftZeroTag_sub {Q Q2 : ℕ} {T₀ T2 : ℝ} (hQ : Q ≤ Q2) (hT : T₀ ≤ T2) :
    (familyZeroTags Q (1 - loss) T₀).image (liftZeroTag hQ) ⊆ familyZeroTags Q2 (1 - loss) T2 := by
  intro r2 hr2
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr2
  obtain ⟨hfam, hdz⟩ := Finset.mem_sigma.mp hr
  obtain ⟨hprim, hne1⟩ := mem_primitiveNonprincipalFamily.mp hfam
  have hm := GoldbachDensitySlices.mem_densityZeros.mp hdz
  exact Finset.mem_sigma.mpr ⟨mem_primitiveNonprincipalFamily.mpr ⟨hprim, hne1⟩,
    GoldbachDensitySlices.mem_densityZeros.mpr ⟨hm.1, hm.2.1, hm.2.2.1.trans hT, hm.2.2.2⟩⟩

private theorem nonprinc_modeWeight_sum_le {Q Q2 M : ℕ} {T₀ T2 ε : ℝ} (hQ : Q ≤ Q2) (hT : T₀ ≤ T2)
    (hM2 : (∑ r ∈ familyZeroTags Q2 (1 - loss) T2, (order r : ℝ) * (M : ℝ) ^ (r.2.re - 1)) ≤ ε) :
    (∑ r ∈ familyZeroTags Q (1 - loss) T₀,
      modeWeight M (ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) ≤ ε := by
  have heq : (∑ r ∈ familyZeroTags Q (1 - loss) T₀,
      modeWeight M (ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) =
      ∑ r2 ∈ (familyZeroTags Q (1 - loss) T₀).image (liftZeroTag hQ),
        (order r2 : ℝ) * (M : ℝ) ^ (r2.2.re - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => liftZeroTag_inj hQ h)]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [modeWeight, modeOrderNat, modeExp, order, liftZeroTag]
    rw [dite_eq_left (Nat.succ_ne_zero _)]
  rw [heq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (liftZeroTag_sub hQ hT) (fun _ _ _ => by positivity)).trans hM2

set_option maxHeartbeats 1600000 in
/-- Uniform positive major-arc lower bound for every even n in [Y, 1.01 Y] and every
dyadic shell P in [Y^(3/8), Y^(7/16)]. -/
theorem major_arc_lower_bound :
    ∃ (η c_maj : ℝ), 0 < η ∧ η ≤ 1 / 1000000 ∧ 0 < c_maj ∧
      ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y → ∀ P : ℕ,
        (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) → (P : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) →
        let M := Y / (3 * P)
        let Q := ⌊(Y : ℝ) ^ η⌋₊
        let R := (Y : ℝ) ^ η / (Y : ℝ)
        ∀ n : ℕ, Y ≤ n → (n : ℝ) ≤ 101 / 100 * (Y : ℝ) → Even n →
          c_maj * (Y : ℝ) ≤
            (∫ α in majorUnion Q R, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)).re := by
  obtain ⟨c_ss, hc_ss, hSS_pos⟩ := globalOrdinarySingularSeries_pos_uniform
  obtain ⟨C_ss, hC_ss, hSS_dom⟩ := finite_absolute_product_conductor_le_ordinary_signed (ε := 1 / 2) (by norm_num)
  obtain ⟨P_pole, K₀, hK₀, hPole⟩ := shellProfile_pole_window_lower
  let ε_z : ℝ := min (1 / 4 : ℝ) (1 / (1000000000 * (C_ss + 1)))
  have hε_z : 0 < ε_z := by dsimp only [ε_z]; positivity
  obtain ⟨η₁, hη₁, hη₁_sm, hPtail⟩ := principal_zero_tail_small (ε := ε_z / 2) (half_pos hε_z)
  obtain ⟨η₂, hη₂, hη₂_sm, hNtail⟩ := nonprincipal_zero_tail_small (ε := ε_z / 2) (half_pos hε_z)
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  have hη_sm : η ≤ 1 / 1000000 := (min_le_left _ _).trans hη₁_sm
  obtain ⟨Y_app, hApp⟩ := smooth_prime_sum_approx hη hη_sm
  obtain ⟨Y_ss, hSS_trunc⟩ := ordinary_singular_series_trunc_lower hη
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hPtail η hη (min_le_left _ _))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hNtail η hη (min_le_right _ _))
  -- Collect all asymptotic thresholds on Y
  have hY_ev : ∀ᶠ Y : ℕ in atTop,
      max (max Y_app Y_ss) 100000 ≤ Y ∧
      (max P_pole 1000 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) ∧
      3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ∧
      (Y : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ∧
      max M₁ M₂ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) ∧
      K₀ ≤ (Y : ℝ) ^ η ∧
      2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) ∧
      (Y : ℝ) ^ η < (Y : ℝ) ^ (3 / 8 : ℝ) ∧
      (1 : ℝ) ≤ (Y : ℝ) ^ η ∧
      2000 * (Y : ℝ) ^ (-η) ≤ c_ss / 10000000 := by
    have h1 : ∀ᶠ Y : ℕ in atTop, max (max Y_app Y_ss) 100000 ≤ Y := eventually_ge_atTop _
    have h2 : ∀ᶠ Y : ℕ in atTop, (max P_pole 1000 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ Y : ℕ in atTop, 3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 16)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 3000, eventually_ge_atTop (1 : ℕ)] with Y hY3 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hY3 (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
    have h4 : ∀ᶠ Y : ℕ in atTop, (Y : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 6, eventually_ge_atTop (1 : ℕ)] with Y hY6 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
      have h1le : (1 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hY1R (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      calc
        ((Y : ℝ) ^ (1 / 2 : ℝ) + 1) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ))
            ≤ (2 * (Y : ℝ) ^ (1 / 2 : ℝ)) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by nlinarith [Real.rpow_nonneg hY0.le (7 / 16 : ℝ)]
        _ = 6 * ((Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) := by ring
        _ ≤ (Y : ℝ) ^ (1 / 16 : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_right hY6 (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
    have h5 : ∀ᶠ Y : ℕ in atTop, max M₁ M₂ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h6 : ∀ᶠ Y : ℕ in atTop, K₀ ≤ (Y : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K₀
    have h7 : ∀ᶠ Y : ℕ in atTop, 2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - 3 * η)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with Y hY2 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) ^ (1 - 3 * η) * (Y : ℝ) ^ (3 * η) :=
          mul_lt_mul_of_pos_right hY2 (Real.rpow_pos_of_pos hY0 _)
        _ = (Y : ℝ) := by
              rw [← Real.rpow_add hY0, show (1 - 3 * η) + 3 * η = 1 by ring, Real.rpow_one]
    have h8 : ∀ᶠ Y : ℕ in atTop, (Y : ℝ) ^ η < (Y : ℝ) ^ (3 / 8 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with Y hY2
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < Y by omega)) (by linarith)
    have h9 : ∀ᶠ Y : ℕ in atTop, (1 : ℝ) ≤ (Y : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    have h10 : ∀ᶠ Y : ℕ in atTop, 2000 * (Y : ℝ) ^ (-η) ≤ c_ss / 10000000 := by
      have hlim : Tendsto (fun Y : ℕ => 2000 * (Y : ℝ) ^ (-η)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul (2000 : ℝ)
      filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < c_ss / 10000000))] with Y hY
      exact hY.le
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with Y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_ev
  refine ⟨η, c_ss / 10000000, hη, hη_sm, by positivity, Y₀, ?_⟩
  intro Y hY P hPlo hPhi
  dsimp only
  intro n hnlo hnhi heven
  obtain ⟨hYmin, hPpole, h3000, hMlo_aux, hM_tail, hK₀_le, hsep_aux, hQltP_aux, hYη1, hrep_small⟩ := hY₀ Y hY
  let M : ℕ := Y / (3 * P)
  let Q : ℕ := ⌊(Y : ℝ) ^ η⌋₊
  let R : ℝ := (Y : ℝ) ^ η / (Y : ℝ)
  let T₀ : ℝ := (Y : ℝ) ^ (6 * η)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hP_ge_pole : P_pole ≤ P := by
    have h1 : (P_pole : ℝ) ≤ (P : ℝ) := ((le_max_left (P_pole : ℝ) 1000).trans (by exact_mod_cast hPpole)).trans hPlo
    exact_mod_cast h1
  have hP1000 : 1000 ≤ P := by
    have h1 : (1000 : ℝ) ≤ (P : ℝ) := ((le_max_right (P_pole : ℝ) 1000).trans (by exact_mod_cast hPpole)).trans hPlo
    exact_mod_cast h1
  have hP1 : 1 ≤ P := by omega
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have h3000P : 3000 * P ≤ Y := by
    have h1 : 3000 * (P : ℝ) ≤ (Y : ℝ) := (mul_le_mul_of_nonneg_left hPhi (by norm_num)).trans h3000
    exact_mod_cast h1
  have hM_lo : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (M : ℝ) := by
    have hdiv : (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ≤ (Y : ℝ) / (3 * (P : ℝ)) :=
      div_le_div_of_nonneg_left hY0.le (by positivity) (by nlinarith)
    have hfl : (Y : ℝ) / (3 * (P : ℝ)) - 1 < (M : ℝ) := by
      have hnat : Y < 3 * P * (M + 1) := by
        dsimp only [M]; have := Nat.lt_div_mul_add (a := Y) (b := 3 * P) (by omega); linarith
      have hR : (Y : ℝ) < 3 * (P : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hnat
      have hlt : (Y : ℝ) / (3 * (P : ℝ)) < (M : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity : 0 < 3 * (P : ℝ))).mpr (by linarith)
      linarith
    linarith
  have hM_hi : (M : ℝ) ≤ (Y : ℝ) := by
    have hnat : M ≤ Y := Nat.div_le_self Y (3 * P)
    exact_mod_cast hnat
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    exact_mod_cast h1.trans hM_lo
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hPM_hi : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) / 3 := by
    have hnat : 3 * P * M ≤ Y := by
      dsimp only [M]; simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hR : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
    linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor hYη1
  have hQR : (Q : ℝ) ≤ (Y : ℝ) ^ η := Nat.floor_le (by positivity)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have hsep : 2 * R < 1 / (Q : ℝ) ^ 2 := by
    dsimp only [R]
    rw [← mul_div_assoc, div_lt_div_iff₀ hY0 (by positivity)]
    have hQ2 : (Q : ℝ) ^ 2 ≤ (Y : ℝ) ^ (2 * η) := by
      calc
        (Q : ℝ) ^ 2 ≤ ((Y : ℝ) ^ η) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQR 2
        _ = (Y : ℝ) ^ (2 * η) := by rw [← Real.rpow_mul_natCast hY0.le]; congr 1; ring
    calc
      2 * (Y : ℝ) ^ η * (Q : ℝ) ^ 2 ≤ 2 * (Y : ℝ) ^ η * (Y : ℝ) ^ (2 * η) := by gcongr
      _ = 2 * (Y : ℝ) ^ (3 * η) := by rw [mul_assoc, ← Real.rpow_add hY0]; congr 2; ring
      _ < 1 * (Y : ℝ) := by linarith
  have hQ_lt_P : Q < P := by
    have : (Q : ℝ) < (P : ℝ) := hQR.trans_lt (hQltP_aux.trans_le hPlo)
    exact_mod_cast this
  have hQ_lt_M : Q < M := by
    have h1 : (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have : (Q : ℝ) < (M : ℝ) := hQR.trans_lt ((hQltP_aux.trans_le h1).trans_le hM_lo)
    exact_mod_cast this
  -- Step 1: Bound Z_tot = ∑_{m ∈ shellModes Q T₀ \ {pole}} modeWeight M m <= ε_z
  have hZ_tot : (∑ m ∈ (shellModes Q T₀).erase ShellMode.pole, modeWeight M m) ≤ ε_z := by
    have hQ_le_M : Q ≤ ⌊(M : ℝ) ^ (2 * η)⌋₊ := by
      apply Nat.floor_mono
      calc
        (Y : ℝ) ^ η = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * η) := by rw [← Real.rpow_mul hY0.le]; congr 1; ring
        _ ≤ (M : ℝ) ^ (2 * η) := Real.rpow_le_rpow (by positivity) hM_lo (by positivity)
    have hT₀_le_M : T₀ ≤ (M : ℝ) ^ (12 * η) := by
      dsimp only [T₀]
      calc
        (Y : ℝ) ^ (6 * η) = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (12 * η) := by rw [← Real.rpow_mul hY0.le]; congr 1; ring
        _ ≤ (M : ℝ) ^ (12 * η) := Real.rpow_le_rpow (by positivity) hM_lo (by positivity)
    have hP_sub : nearZeros (1 : DirichletCharacter ℂ 1) T₀ ⊆ nearZeros (1 : DirichletCharacter ℂ 1) ((M : ℝ) ^ (12 * η)) := by
      intro z hz
      have hm := GoldbachDensitySlices.mem_densityZeros.mp hz
      exact GoldbachDensitySlices.mem_densityZeros.mpr ⟨hm.1, hm.2.1, hm.2.2.1.trans hT₀_le_M, hm.2.2.2⟩
    have hP_bound : (∑ z ∈ nearZeros (1 : DirichletCharacter ℂ 1) T₀, modeWeight M (ShellMode.princZero z)) ≤ ε_z / 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by unfold modeWeight; positivity)).trans ?_
      exact hM₁ (M : ℝ) ((le_max_left M₁ M₂).trans (hM_tail.trans hM_lo))
    have hN_bound : (∑ r ∈ familyZeroTags Q (1 - loss) T₀,
        modeWeight M (ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) ≤ ε_z / 2 :=
      nonprinc_modeWeight_sum_le hQ_le_M hT₀_le_M
        (hM₂ (M : ℝ) ((le_max_right M₁ M₂).trans (hM_tail.trans hM_lo)))
    have hpole_not : ShellMode.pole ∉
        ((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero) ∪
        ((familyZeroTags Q (1 - loss) T₀).image
          (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
    have hdisj : Disjoint
        ((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero)
        ((familyZeroTags Q (1 - loss) T₀).image
          (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hm2
      cases h
    have herase : (shellModes Q T₀).erase ShellMode.pole =
        ((nearZeros (1 : DirichletCharacter ℂ 1) T₀).image ShellMode.princZero) ∪
        ((familyZeroTags Q (1 - loss) T₀).image
          (fun r => ShellMode.nonprincZero (r.1.1.val + 1) r.1.2 r.2)) := by
      unfold shellModes
      exact Finset.erase_insert hpole_not
    rw [herase, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h => nonprinc_tag_inj h)]
    exact (add_le_add hP_bound hN_bound).trans_eq (add_halves ε_z)
  -- Step 2: Uniform pointwise approximation ‖shellSum (a/q + β) - arcModel q a β‖ <= 2 * Y * Y^(-4*η)
  have hpoint_err (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (β : ℝ) (hβ : β ∈ Set.Icc (-R) R) :
      let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'⟩
      ‖shellSum P M ((a : ℝ) / (q : ℝ) + β) - arcModel P M T₀ q a β‖ ≤ 2 * (Y : ℝ) * (Y : ℝ) ^ (-(4 * η)) := by
    dsimp only
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le hq1).ne'⟩
    have hqP : q < P := hqQ.trans_lt hQ_lt_P
    have hqM : q < M := hqQ.trans_lt hQ_lt_M
    rw [shellSum_majorArc_eq hqP hqM a β]
    unfold arcModel
    rw [← Finset.sum_sub_distrib]
    have hχ_err (χ : DirichletCharacter ℂ q) :
        ‖amplitude χ⁻¹ a *
            (∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              ∑ p₂ ∈ P2Band M, (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
                  phase (2 * Real.pi * (p₁ : ℝ) * β) p₂)) -
          amplitude χ⁻¹ a * charModel P M T₀ χ.primitiveCharacter β‖ ≤
        2 * (Y : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by
      rw [← mul_sub, norm_mul]
      have hamp : ‖amplitude χ⁻¹ a‖ ≤ 1 := norm_amplitude_le_one χ⁻¹ a
      -- Rewrite charModel as ∑ p₁ ∈ P1Band P, log p₁ * α p₁ * (inner model)
      have hchar_eq : charModel P M T₀ χ.primitiveCharacter β =
          ∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
            (principalFlag χ.primitiveCharacter *
                smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p₁ : ℝ) * β) (scaledWeight (M : ℝ)) 1 -
              ∑ z ∈ nearZeros χ.primitiveCharacter T₀,
                (analyticOrderNatAt (regularizedL χ.primitiveCharacter) z : ℂ) *
                  smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p₁ : ℝ) * β) (scaledWeight (M : ℝ)) z) := by
        unfold charModel shellProfile
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro p₁ _; ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro p₁ _
          apply Finset.sum_congr rfl
          intro z _
          ring
      rw [hchar_eq, ← Finset.sum_sub_distrib]
      have hd_le : (χ.conductor : ℝ) ≤ (Y : ℝ) ^ η := by
        have h1 : χ.conductor ≤ q := Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
        exact (Nat.cast_le.mpr (h1.trans hqQ)).trans hQR
      have hp1_err (p₁ : ℕ) (hp₁ : p₁ ∈ P1Band P) :
          ‖(Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              (∑ p₂ ∈ P2Band M, (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) *
                ((Real.log (p₂ : ℝ) : ℂ) * χ.primitiveCharacter (p₂ : ZMod χ.conductor) *
                  phase (2 * Real.pi * (p₁ : ℝ) * β) p₂)) -
            (Real.log (p₁ : ℝ) : ℂ) * χ.primitiveCharacter (p₁ : ZMod χ.conductor) *
              (principalFlag χ.primitiveCharacter *
                  smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p₁ : ℝ) * β) (scaledWeight (M : ℝ)) 1 -
                ∑ z ∈ nearZeros χ.primitiveCharacter T₀,
                  (analyticOrderNatAt (regularizedL χ.primitiveCharacter) z : ℂ) *
                    smoothTransform (M : ℝ) (2 * (M : ℝ)) (2 * Real.pi * (p₁ : ℝ) * β) (scaledWeight (M : ℝ)) z)‖ ≤
          Real.log (p₁ : ℝ) * ((M : ℝ) * (Y : ℝ) ^ (-(5 * η))) := by
        rw [← mul_sub, norm_mul, norm_mul]
        have hlg : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.one_le)
        rw [Complex.norm_real, Real.norm_of_nonneg hlg]
        have hβ' : |2 * Real.pi * (p₁ : ℝ) * β| ≤ 20 * (Y : ℝ) ^ η / (M : ℝ) := by
          have hp1_le : (p₁ : ℝ) ≤ 2 * (P : ℝ) := by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2
            exact_mod_cast (show p₁ ≤ 2 * P by omega)
          have hβR : |β| ≤ (Y : ℝ) ^ η / (Y : ℝ) := abs_le.mpr hβ
          have hpi : Real.pi ≤ 4 := Real.pi_le_four
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg p₁), le_div_iff₀ hM0]
          calc
            2 * Real.pi * (p₁ : ℝ) * |β| * (M : ℝ)
                ≤ 2 * 4 * (2 * (P : ℝ)) * ((Y : ℝ) ^ η / (Y : ℝ)) * (M : ℝ) := by gcongr
            _ = 16 * ((P : ℝ) * (M : ℝ)) * ((Y : ℝ) ^ η / (Y : ℝ)) := by ring
            _ ≤ 16 * ((Y : ℝ) / 3) * ((Y : ℝ) ^ η / (Y : ℝ)) := by gcongr
            _ = (16 / 3 : ℝ) * (Y : ℝ) ^ η := by field_simp [hY0.ne']
            _ ≤ 20 * (Y : ℝ) ^ η := by
                  have hnn : 0 ≤ (Y : ℝ) ^ η := Real.rpow_nonneg hY0.le η
                  linarith only [hnn]
        have happ := hApp Y ((le_max_left _ _).trans ((le_max_left _ _).trans hYmin)) M hM_lo hM_hi
          χ.conductor hd_le χ.primitiveCharacter (2 * Real.pi * (p₁ : ℝ) * β) hβ'
        have hχ1 : ‖χ.primitiveCharacter (p₁ : ZMod χ.conductor)‖ ≤ 1 := χ.primitiveCharacter.norm_le_one _
        calc
          Real.log (p₁ : ℝ) * ‖χ.primitiveCharacter (p₁ : ZMod χ.conductor)‖ * _
              ≤ Real.log (p₁ : ℝ) * 1 * ((M : ℝ) * (Y : ℝ) ^ (-(5 * η))) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left hχ1 hlg) happ (norm_nonneg _) (by positivity)
          _ = Real.log (p₁ : ℝ) * ((M : ℝ) * (Y : ℝ) ^ (-(5 * η))) := by ring
      calc
        ‖amplitude χ⁻¹ a‖ * _ ≤ 1 * (∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ) * ((M : ℝ) * (Y : ℝ) ^ (-(5 * η)))) := by
              apply mul_le_mul hamp ((norm_sum_le _ _).trans (Finset.sum_le_sum hp1_err)) (norm_nonneg _) zero_le_one
        _ = (∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ)) * (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by
              rw [one_mul, ← Finset.sum_mul]; ring
        _ ≤ (4 * (P : ℝ)) * (M : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by gcongr; exact sum_log_P1Band_le P
        _ = 4 * ((P : ℝ) * (M : ℝ)) * (Y : ℝ) ^ (-(5 * η)) := by ring
        _ ≤ 4 * ((Y : ℝ) / 3) * (Y : ℝ) ^ (-(5 * η)) := by gcongr
        _ ≤ 2 * (Y : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by
              have hnn : 0 ≤ (Y : ℝ) * (Y : ℝ) ^ (-(5 * η)) := by positivity
              linarith only [hnn]
    have hcard_char : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ (Y : ℝ) ^ η := by
      have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
        rw [← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      have h2 : q.totient ≤ q := Nat.totient_le q
      calc
        (Fintype.card (DirichletCharacter ℂ q) : ℝ) = (q.totient : ℝ) := by exact_mod_cast h1
        _ ≤ (q : ℝ) := by exact_mod_cast h2
        _ ≤ (Q : ℝ) := by exact_mod_cast hqQ
        _ ≤ (Y : ℝ) ^ η := hQR
    calc
      ‖∑ χ : DirichletCharacter ℂ q, _‖
          ≤ ∑ χ : DirichletCharacter ℂ q, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, (2 * (Y : ℝ) * (Y : ℝ) ^ (-(5 * η))) :=
            Finset.sum_le_sum (fun χ _ => hχ_err χ)
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * (2 * (Y : ℝ) * (Y : ℝ) ^ (-(5 * η))) := by
            simp [nsmul_eq_mul]
      _ ≤ (Y : ℝ) ^ η * (2 * (Y : ℝ) * (Y : ℝ) ^ (-(5 * η))) :=
            mul_le_mul_of_nonneg_right hcard_char (by positivity)
      _ = 2 * (Y : ℝ) * ((Y : ℝ) ^ η * (Y : ℝ) ^ (-(5 * η))) := by ring
      _ = 2 * (Y : ℝ) * (Y : ℝ) ^ (-(4 * η)) := by
            rw [← Real.rpow_add hY0]; congr 2; ring
  -- Step 3: Pointwise bound ‖arcModel q a β‖ <= 4 * Y and total replacement error
  have harc_norm (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (a : ℕ) (β : ℝ) :
      let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'⟩
      ‖arcModel P M T₀ q a β‖ ≤ 4 * (Y : ℝ) := by
    dsimp only
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
    let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le hq1).ne'⟩
    rw [arcModel_eq_sum_modes T₀ hqQ a β]
    have hmode_le (m : ShellMode) (hm : m ∈ shellModes Q T₀) :
        ‖if h : modeLevel m ∣ q then
            amplitude (DirichletCharacter.changeLevel h (modeChar m))⁻¹ a * modeProfile P M m β
          else 0‖ ≤ (4 / 3 : ℝ) * (Y : ℝ) * modeWeight M m := by
      split_ifs with h
      · rw [norm_mul]
        have hamp := norm_amplitude_le_one (DirichletCharacter.changeLevel h (modeChar m))⁻¹ a
        have hmp : ‖modeProfile P M m β‖ ≤ 4 * (P : ℝ) * (M : ℝ) * modeWeight M m := by
          unfold modeProfile modeWeight
          rw [norm_mul, norm_modeSign_eq]
          have hsp : ‖shellProfile P M (fun p => modeChar m (p : ZMod (modeLevel m))) (modeExp m) β‖ ≤
              4 * (P : ℝ) * (M : ℝ) ^ (modeExp m).re := by
            unfold shellProfile
            calc
              ‖∑ p ∈ P1Band P, _‖ ≤ ∑ p ∈ P1Band P, ‖_‖ := norm_sum_le _ _
              _ ≤ ∑ p ∈ P1Band P, Real.log (p : ℝ) * (M : ℝ) ^ (modeExp m).re := by
                    apply Finset.sum_le_sum
                    intro p hp
                    have hlg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
                    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlg]
                    have hc1 : ‖modeChar m (p : ZMod (modeLevel m))‖ ≤ 1 := (modeChar m).norm_le_one _
                    have hst := smoothTransform_norm_le hM1 (2 * Real.pi * (p : ℝ) * β) (modeExp_re_le_one hm)
                    calc
                      Real.log (p : ℝ) * ‖modeChar m (p : ZMod (modeLevel m))‖ * _
                          ≤ Real.log (p : ℝ) * 1 * (M : ℝ) ^ (modeExp m).re := by gcongr
                      _ = Real.log (p : ℝ) * (M : ℝ) ^ (modeExp m).re := by ring
              _ = (∑ p ∈ P1Band P, Real.log (p : ℝ)) * (M : ℝ) ^ (modeExp m).re := (Finset.sum_mul _ _ _).symm
              _ ≤ 4 * (P : ℝ) * (M : ℝ) ^ (modeExp m).re := by gcongr; exact sum_log_P1Band_le P
          have hMexp : (M : ℝ) * (M : ℝ) ^ ((modeExp m).re - 1) = (M : ℝ) ^ (modeExp m).re := by
            nth_rewrite 1 [← Real.rpow_one (M : ℝ)]
            rw [← Real.rpow_add hM0]; congr 1; ring
          calc
            (modeOrderNat m : ℝ) * ‖shellProfile P M _ _ β‖
                ≤ (modeOrderNat m : ℝ) * (4 * (P : ℝ) * (M : ℝ) ^ (modeExp m).re) :=
                  mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg _)
            _ = 4 * (P : ℝ) * ((modeOrderNat m : ℝ) * ((M : ℝ) * (M : ℝ) ^ ((modeExp m).re - 1))) := by
                  rw [hMexp]; ring
            _ = _ := by ring
        calc
          ‖amplitude _ a‖ * ‖modeProfile P M m β‖
              ≤ 1 * (4 * (P : ℝ) * (M : ℝ) * modeWeight M m) :=
                mul_le_mul hamp hmp (norm_nonneg _) zero_le_one
          _ = 4 * ((P : ℝ) * (M : ℝ)) * modeWeight M m := by ring
          _ ≤ 4 * ((Y : ℝ) / 3) * modeWeight M m := by gcongr; unfold modeWeight; positivity
          _ = (4 / 3 : ℝ) * (Y : ℝ) * modeWeight M m := by ring
      · rw [norm_zero]; unfold modeWeight; positivity
    have hsum_mw : (∑ m ∈ shellModes Q T₀, modeWeight M m) ≤ 2 := by
      have hpm : ShellMode.pole ∈ shellModes Q T₀ := by
        unfold shellModes; exact Finset.mem_insert_self _ _
      rw [← Finset.add_sum_erase _ _ hpm]
      have hpw : modeWeight M ShellMode.pole = 1 := by simp [modeWeight, modeOrderNat, modeExp]
      rw [hpw]
      have : ε_z ≤ 1 / 4 := min_le_left _ _
      linarith only [this, hZ_tot]
    calc
      ‖∑ m ∈ shellModes Q T₀, _‖ ≤ ∑ m ∈ shellModes Q T₀, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ shellModes Q T₀, (4 / 3 : ℝ) * (Y : ℝ) * modeWeight M m := Finset.sum_le_sum hmode_le
      _ = (4 / 3 : ℝ) * (Y : ℝ) * ∑ m ∈ shellModes Q T₀, modeWeight M m := by rw [← Finset.mul_sum]
      _ ≤ (4 / 3 : ℝ) * (Y : ℝ) * 2 := by gcongr
      _ ≤ 4 * (Y : ℝ) := by linarith
  -- Bound the replacement difference between major-arc integral of shellSum^2 and arcModel^2
  let M_actual : ℂ := ∫ α in majorUnion Q R, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)
  let M_model : ℂ := ∑ q ∈ Finset.Icc 1 Q,
    if hq : q ≠ 0 then
      let _ : NeZero q := ⟨hq⟩
      ∑ a ∈ reducedNumerators q,
        ∫ β in Set.Icc (-R) R,
          arcModel P M T₀ q a β * arcModel P M T₀ q a β * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
    else 0
  have hreplace : ‖M_actual - M_model‖ ≤ (c_ss / 10000000) * (Y : ℝ) := by
    have hact_eq : M_actual = ∑ q ∈ Finset.Icc 1 Q,
        if hq : q ≠ 0 then
          let _ : NeZero q := ⟨hq⟩
          ∑ a ∈ reducedNumerators q,
            ∫ β in Set.Icc (-R) R,
              shellSum P M ((a : ℝ) / (q : ℝ) + β) * shellSum P M ((a : ℝ) / (q : ℝ) + β) *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
        else 0 := by
      dsimp only [M_actual]
      have hcont_act : Continuous (fun α : ℝ => shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) :=
        ((continuous_shellSum P M).mul (continuous_shellSum P M)).mul (by unfold wave; fun_prop)
      rw [setIntegral_majorUnion hQ1 hR0.le hsep hcont_act]
      apply Finset.sum_congr rfl
      intro q hq
      have hq0 : q ≠ 0 := (Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'
      rw [dite_eq_left hq0]
    rw [hact_eq]
    dsimp only [M_model]
    rw [← Finset.sum_sub_distrib]
    have hq_diff (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
        ‖(if hq0 : q ≠ 0 then
            let _ : NeZero q := ⟨hq0⟩
            ∑ a ∈ reducedNumerators q,
              ∫ β in Set.Icc (-R) R,
                shellSum P M ((a : ℝ) / (q : ℝ) + β) * shellSum P M ((a : ℝ) / (q : ℝ) + β) *
                  wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
          else 0) -
          (if hq0 : q ≠ 0 then
            let _ : NeZero q := ⟨hq0⟩
            ∑ a ∈ reducedNumerators q,
              ∫ β in Set.Icc (-R) R,
                arcModel P M T₀ q a β * arcModel P M T₀ q a β *
                  wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))
          else 0)‖ ≤
        (q : ℝ) * (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) := by
      have hq0 : q ≠ 0 := (Nat.zero_lt_one.trans_le (Finset.mem_Icc.mp hq).1).ne'
      let _ : NeZero q := ⟨hq0⟩
      rw [dif_pos hq0, dif_pos hq0, ← Finset.sum_sub_distrib]
      have ha_diff (a : ℕ) :
          ‖(∫ β in Set.Icc (-R) R,
              shellSum P M ((a : ℝ) / (q : ℝ) + β) * shellSum P M ((a : ℝ) / (q : ℝ) + β) *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) -
            (∫ β in Set.Icc (-R) R,
              arcModel P M T₀ q a β * arcModel P M T₀ q a β *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)))‖ ≤
          2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η))) := by
        have hc1 : Continuous (fun β => shellSum P M ((a : ℝ) / (q : ℝ) + β) *
            shellSum P M ((a : ℝ) / (q : ℝ) + β) * wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by
          have hs : Continuous (fun β : ℝ => shellSum P M ((a : ℝ) / (q : ℝ) + β)) :=
            (continuous_shellSum P M).comp (continuous_const.add continuous_id)
          exact (hs.mul hs).mul (by unfold wave; fun_prop)
        have hc2 : Continuous (fun β => arcModel P M T₀ q a β * arcModel P M T₀ q a β *
            wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
          ((arcModel_continuous P M hP1 hM1 T₀ q a).mul (arcModel_continuous P M hP1 hM1 T₀ q a)).mul
            (by unfold wave; fun_prop)
        rw [← integral_sub hc1.integrableOn_Icc hc2.integrableOn_Icc]
        have hpt : ∀ᵐ β ∂volume.restrict (Set.Icc (-R) R),
            ‖shellSum P M ((a : ℝ) / (q : ℝ) + β) * shellSum P M ((a : ℝ) / (q : ℝ) + β) *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) -
              arcModel P M T₀ q a β * arcModel P M T₀ q a β *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
            20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with β hβ
          have hfac : shellSum P M ((a : ℝ) / (q : ℝ) + β) * shellSum P M ((a : ℝ) / (q : ℝ) + β) *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) -
              arcModel P M T₀ q a β * arcModel P M T₀ q a β *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
              (shellSum P M ((a : ℝ) / (q : ℝ) + β) - arcModel P M T₀ q a β) *
                (shellSum P M ((a : ℝ) / (q : ℝ) + β) + arcModel P M T₀ q a β) *
                wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by ring
          rw [hfac, norm_mul, norm_mul]
          have hW : ‖wave (-(n : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ = 1 := by
            unfold wave; exact Complex.norm_exp_ofReal_mul_I _
          rw [hW, mul_one]
          have h1 := hpoint_err q hq a β hβ
          have h2 : ‖shellSum P M ((a : ℝ) / (q : ℝ) + β)‖ ≤ 6 * (Y : ℝ) := by
            have := norm_shellSum_le P M ((a : ℝ) / (q : ℝ) + β)
            linarith
          have h3 := harc_norm q hq a β
          have hsum_norm : ‖shellSum P M ((a : ℝ) / (q : ℝ) + β) + arcModel P M T₀ q a β‖ ≤ 10 * (Y : ℝ) :=
            (norm_add_le _ _).trans (by linarith)
          calc
            ‖shellSum P M ((a : ℝ) / (q : ℝ) + β) - arcModel P M T₀ q a β‖ *
                ‖shellSum P M ((a : ℝ) / (q : ℝ) + β) + arcModel P M T₀ q a β‖
                ≤ (2 * (Y : ℝ) * (Y : ℝ) ^ (-(4 * η))) * (10 * (Y : ℝ)) :=
                  mul_le_mul h1 hsum_norm (norm_nonneg _) (by positivity)
            _ = 20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)) := by ring
        refine (norm_integral_le_of_norm_le (integrableOn_const measure_Icc_lt_top.ne) hpt).trans_eq ?_
        rw [setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      have hcard_red : ((reducedNumerators q).card : ℝ) ≤ (q : ℝ) := by
        have : (reducedNumerators q).card ≤ q := by
          unfold reducedNumerators
          exact (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      calc
        ‖∑ a ∈ reducedNumerators q, _‖ ≤ ∑ a ∈ reducedNumerators q, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ reducedNumerators q, (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) :=
              Finset.sum_le_sum (fun a _ => ha_diff a)
        _ = ((reducedNumerators q).card : ℝ) * (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) := by
              simp [nsmul_eq_mul]
        _ ≤ (q : ℝ) * (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) :=
              mul_le_mul_of_nonneg_right hcard_red (by positivity)
    have hsum_q : (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) ≤ (Y : ℝ) ^ (2 * η) := by
      calc
        (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) :=
          Finset.sum_le_sum (fun q hq => by exact_mod_cast (Finset.mem_Icc.mp hq).2)
        _ = ((Finset.Icc 1 Q).card : ℝ) * (Q : ℝ) := by simp [nsmul_eq_mul]
        _ = (Q : ℝ) * (Q : ℝ) := by rw [Nat.card_Icc]; simp
        _ ≤ (Y : ℝ) ^ η * (Y : ℝ) ^ η := mul_le_mul hQR hQR (Nat.cast_nonneg _) (by positivity)
        _ = (Y : ℝ) ^ (2 * η) := by rw [← Real.rpow_add hY0]; congr 1; ring
    calc
      ‖∑ q ∈ Finset.Icc 1 Q, _‖ ≤ ∑ q ∈ Finset.Icc 1 Q, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) :=
            Finset.sum_le_sum hq_diff
      _ = (∑ q ∈ Finset.Icc 1 Q, (q : ℝ)) * (2 * R * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (Y : ℝ) ^ (2 * η) * (2 * ((Y : ℝ) ^ η / (Y : ℝ)) * (20 * (Y : ℝ) ^ 2 * (Y : ℝ) ^ (-(4 * η)))) :=
            mul_le_mul_of_nonneg_right hsum_q (by positivity)
      _ = 40 * (Y : ℝ) * ((Y : ℝ) ^ (2 * η) * (Y : ℝ) ^ η * (Y : ℝ) ^ (-(4 * η))) := by
            field_simp [hY0.ne']; ring
      _ = 40 * (Y : ℝ) ^ (-η) * (Y : ℝ) := by
            rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
            have hexp : 2 * η + η + -(4 * η) = -η := by ring
            rw [hexp]; ring
      _ ≤ (2000 * (Y : ℝ) ^ (-η)) * (Y : ℝ) := by
            have hnn : 0 ≤ (Y : ℝ) ^ (-η) * (Y : ℝ) := by positivity
            linarith only [hnn]
      _ ≤ (c_ss / 10000000) * (Y : ℝ) := mul_le_mul_of_nonneg_right hrep_small hY0.le
  -- Step 4: Lower bound M_model.re using the bilinear singular-series expansion
  have hM_model_lower : (3 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ) ≤ M_model.re := by
    dsimp only [M_model]
    rw [major_model_pair_expansion hP1 hM1 T₀ R n]
    let term (m₁ m₂ : ShellMode) : ℂ :=
      (∑ q ∈ Finset.Icc 1 Q, coefficient (modeChar m₁)⁻¹ (modeChar m₂)⁻¹ n q) *
        ∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β)
    have hpm : ShellMode.pole ∈ shellModes Q T₀ := by
      unfold shellModes; exact Finset.mem_insert_self _ _
    let E := (shellModes Q T₀).erase ShellMode.pole
    have hsplit_pair :
        (∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀, term m₁ m₂) =
        term ShellMode.pole ShellMode.pole +
          ((∑ m₂ ∈ E, term ShellMode.pole m₂) +
           (∑ m₁ ∈ E, term m₁ ShellMode.pole) +
           (∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂)) := by
      rw [← Finset.add_sum_erase _ _ hpm]
      conv_lhs => arg 1; rw [← Finset.add_sum_erase _ _ hpm]
      have h2 : (∑ m₁ ∈ E, ∑ m₂ ∈ shellModes Q T₀, term m₁ m₂) =
          (∑ m₁ ∈ E, term m₁ ShellMode.pole) + (∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m₁ _
        exact (Finset.add_sum_erase _ _ hpm).symm
      rw [h2]
      ring
    change (∑ m₁ ∈ shellModes Q T₀, ∑ m₂ ∈ shellModes Q T₀, term m₁ m₂).re ≥ _
    rw [ge_iff_le, hsplit_pair, Complex.add_re]
    -- Pole-pole lower bound
    have hn_pos : 0 < n := by omega
    have hn_le_2Y : n ≤ 2 * Y := by
      have : (n : ℝ) ≤ 2 * (Y : ℝ) := by linarith
      exact_mod_cast this
    have hSS_pos_n : 0 < globalOrdinarySingularSeries n := hc_ss.trans (hSS_pos n hn_pos heven)
    have hSS_tr := hSS_trunc Y ((le_max_right _ _).trans ((le_max_left _ _).trans hYmin)) n hn_pos hn_le_2Y heven
    have hI_pole := hPole Y P n R hP_ge_pole h3000P (by exact_mod_cast hnlo) hnhi hR0 (by
      dsimp only [R]; field_simp [hY0.ne']; exact hK₀_le)
    have hI_im : (∫ β in Set.Icc (-R) R,
        shellProfile P M (fun _ => 1) 1 β * shellProfile P M (fun _ => 1) 1 β * wave (-(n : ℝ) * β)).im = 0 :=
      pole_integral_im_zero hP1 hM1 n hR0.le
    have hpole_re : (5 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ) ≤
        (term ShellMode.pole ShellMode.pole).re := by
      dsimp only [term]
      have hmp : ∀ β, modeProfile P M ShellMode.pole β = shellProfile P M (fun _ => 1) 1 β := by
        intro β
        dsimp only [modeProfile, modeSign, modeChar, modeLevel, modeExp]
        rw [one_mul]
        unfold shellProfile
        apply Finset.sum_congr rfl
        intro p _
        have hu : IsUnit (p : ZMod 1) := by
          have : (p : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [this]; exact isUnit_one
        dsimp only
        congr 2
        exact MulChar.one_apply hu
      simp_rw [hmp]
      have hcoeff_eq : (∑ q ∈ Finset.Icc 1 Q, coefficient (modeChar ShellMode.pole)⁻¹ (modeChar ShellMode.pole)⁻¹ n q) =
          ∑ q ∈ Finset.Icc 1 Q, coefficient (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n q := by
        apply Finset.sum_congr rfl
        intro q _
        change coefficient (1 : DirichletCharacter ℂ 1)⁻¹ (1 : DirichletCharacter ℂ 1)⁻¹ n q = _
        rw [inv_one]
      rw [hcoeff_eq, Complex.mul_re, hI_im, mul_zero, sub_zero]
      calc
        (5 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ)
            = ((1 / 2 : ℝ) * globalOrdinarySingularSeries n) * ((1 / 1000000 : ℝ) * (Y : ℝ)) := by ring
        _ ≤ _ := mul_le_mul hSS_tr hI_pole (by positivity) (by linarith)
    -- Bound every pair term (m₁, m₂)
    have hpair_bound (m₁ m₂ : ShellMode) (hm₁ : m₁ ∈ shellModes Q T₀) (hm₂ : m₂ ∈ shellModes Q T₀) :
        ‖term m₁ m₂‖ ≤ C_ss * globalOrdinarySingularSeries n *
          (12 * (Y : ℝ) * modeWeight M m₁ * modeWeight M m₂) := by
      dsimp only [term]
      rw [norm_mul]
      have h1 : ‖∑ q ∈ Finset.Icc 1 Q, coefficient (modeChar m₁)⁻¹ (modeChar m₂)⁻¹ n q‖ ≤
          C_ss * globalOrdinarySingularSeries n := by
        have hnz1 : NeZero (modeLevel m₁) := ⟨(modeLevel_pos hm₁).ne'⟩
        have hnz2 : NeZero (modeLevel m₂) := ⟨(modeLevel_pos hm₂).ne'⟩
        have hdom := hSS_dom (modeChar m₁)⁻¹ (modeChar m₂)⁻¹
          (modeChar_isPrimitive hm₁).inv (modeChar_isPrimitive hm₂).inv n hn_pos heven (Finset.Icc 1 Q)
        have hpow0 : (((((modeChar m₁)⁻¹.mul (modeChar m₂)⁻¹).conductor : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) - 1 / 2) = 1 := by
          rw [sub_self, Real.rpow_zero]
        rw [hpow0, mul_one] at hdom
        exact (norm_sum_le _ _).trans hdom
      have h2 : ‖∫ β in Set.Icc (-R) R, modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β)‖ ≤
          12 * (Y : ℝ) * modeWeight M m₁ * modeWeight M m₂ := by
        have hfac : (fun β => modeProfile P M m₁ β * modeProfile P M m₂ β * wave (-(n : ℝ) * β)) =
            fun β => (modeSign m₁ * modeSign m₂) *
              (shellProfile P M (fun p => modeChar m₁ (p : ZMod (modeLevel m₁))) (modeExp m₁) β *
               shellProfile P M (fun p => modeChar m₂ (p : ZMod (modeLevel m₂))) (modeExp m₂) β *
               wave (-(n : ℝ) * β)) := by
          funext β; unfold modeProfile; ring
        rw [hfac, integral_const_mul, norm_mul, norm_mul, norm_modeSign_eq, norm_modeSign_eq]
        have hwin := shellProfile_pair_window_le hP1 hM1
          (fun p _ => (modeChar m₁).norm_le_one (p : ZMod (modeLevel m₁)))
          (fun p _ => (modeChar m₂).norm_le_one (p : ZMod (modeLevel m₂)))
          (modeExp_re_le_one hm₁) (modeExp_re_le_one hm₂) (n : ℝ) R
        have h32 : 32 * (P : ℝ) * (M : ℝ) ≤ 12 * (Y : ℝ) := by linarith
        unfold modeWeight
        calc
          (modeOrderNat m₁ : ℝ) * (modeOrderNat m₂ : ℝ) * _
              ≤ (modeOrderNat m₁ : ℝ) * (modeOrderNat m₂ : ℝ) *
                  (32 * (P : ℝ) * (M : ℝ) * (M : ℝ) ^ ((modeExp m₁).re - 1) * (M : ℝ) ^ ((modeExp m₂).re - 1)) := by
                gcongr
          _ ≤ (modeOrderNat m₁ : ℝ) * (modeOrderNat m₂ : ℝ) *
                  (12 * (Y : ℝ) * (M : ℝ) ^ ((modeExp m₁).re - 1) * (M : ℝ) ^ ((modeExp m₂).re - 1)) := by
                gcongr
          _ = _ := by ring
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    -- Sum all non-(pole, pole) terms
    have hE_sub : ∀ m ∈ E, m ∈ shellModes Q T₀ := fun m hm => Finset.mem_of_mem_erase hm
    have hpw : modeWeight M ShellMode.pole = 1 := by simp [modeWeight, modeOrderNat, modeExp]
    have hrest_norm :
        ‖(∑ m₂ ∈ E, term ShellMode.pole m₂) + (∑ m₁ ∈ E, term m₁ ShellMode.pole) +
          (∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂)‖ ≤
        (2 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ) := by
      have hS1 : ‖∑ m₂ ∈ E, term ShellMode.pole m₂‖ ≤
          C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z := by
        calc
          ‖∑ m₂ ∈ E, term ShellMode.pole m₂‖ ≤ ∑ m₂ ∈ E, ‖term ShellMode.pole m₂‖ := norm_sum_le _ _
          _ ≤ ∑ m₂ ∈ E, C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ) * 1 * modeWeight M m₂) := by
                apply Finset.sum_le_sum
                intro m₂ hm₂
                simpa only [hpw] using hpair_bound ShellMode.pole m₂ hpm (hE_sub m₂ hm₂)
          _ = C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ∑ m₂ ∈ E, modeWeight M m₂ := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ ≤ C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z := by gcongr
      have hS2 : ‖∑ m₁ ∈ E, term m₁ ShellMode.pole‖ ≤
          C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z := by
        calc
          ‖∑ m₁ ∈ E, term m₁ ShellMode.pole‖ ≤ ∑ m₁ ∈ E, ‖term m₁ ShellMode.pole‖ := norm_sum_le _ _
          _ ≤ ∑ m₁ ∈ E, C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ) * modeWeight M m₁ * 1) := by
                apply Finset.sum_le_sum
                intro m₁ hm₁
                simpa only [hpw] using hpair_bound m₁ ShellMode.pole (hE_sub m₁ hm₁) hpm
          _ = C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ∑ m₁ ∈ E, modeWeight M m₁ := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ ≤ C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z := by gcongr
      have hS3 : ‖∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂‖ ≤
          C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z ^ 2 := by
        calc
          ‖∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂‖ ≤ ∑ m₁ ∈ E, ∑ m₂ ∈ E, ‖term m₁ m₂‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
          _ ≤ ∑ m₁ ∈ E, ∑ m₂ ∈ E, C_ss * globalOrdinarySingularSeries n *
                (12 * (Y : ℝ) * modeWeight M m₁ * modeWeight M m₂) :=
                Finset.sum_le_sum (fun m₁ hm₁ => Finset.sum_le_sum (fun m₂ hm₂ =>
                  hpair_bound m₁ m₂ (hE_sub m₁ hm₁) (hE_sub m₂ hm₂)))
          _ = C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) *
                ((∑ m₁ ∈ E, modeWeight M m₁) * (∑ m₂ ∈ E, modeWeight M m₂)) := by
                rw [Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro m₁ _
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro m₂ _
                ring
          _ ≤ C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * (ε_z * ε_z) := by
                have hnn : 0 ≤ ∑ m ∈ E, modeWeight M m := Finset.sum_nonneg (fun _ _ => by unfold modeWeight; positivity)
                gcongr
          _ = C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z ^ 2 := by ring
      have hε_prod : C_ss * (12 * (2 * ε_z + ε_z ^ 2)) ≤ 2 / 10000000 := by
        have h1 : ε_z ≤ 1 / 4 := min_le_left _ _
        have h2 : ε_z ≤ 1 / (1000000000 * (C_ss + 1)) := min_le_right _ _
        have h3 : 2 * ε_z + ε_z ^ 2 ≤ 3 * ε_z := by nlinarith only [hε_z, h1]
        have h4 : C_ss * ε_z ≤ 1 / 1000000000 := by
          have hmul := (le_div_iff₀ (by positivity : 0 < 1000000000 * (C_ss + 1))).mp h2
          nlinarith only [hmul, hε_z, hC_ss]
        nlinarith only [h3, h4, hC_ss]
      calc
        ‖(∑ m₂ ∈ E, term ShellMode.pole m₂) + (∑ m₁ ∈ E, term m₁ ShellMode.pole) +
            (∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂)‖
            ≤ ‖(∑ m₂ ∈ E, term ShellMode.pole m₂) + (∑ m₁ ∈ E, term m₁ ShellMode.pole)‖ +
              ‖∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂‖ := norm_add_le _ _
        _ ≤ ‖∑ m₂ ∈ E, term ShellMode.pole m₂‖ + ‖∑ m₁ ∈ E, term m₁ ShellMode.pole‖ +
              ‖∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂‖ := by gcongr; exact norm_add_le _ _
        _ ≤ C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z +
            C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z +
            C_ss * globalOrdinarySingularSeries n * (12 * (Y : ℝ)) * ε_z ^ 2 := by
              linarith only [hS1, hS2, hS3]
        _ = (C_ss * (12 * (2 * ε_z + ε_z ^ 2))) * globalOrdinarySingularSeries n * (Y : ℝ) := by ring
        _ ≤ (2 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ) := by gcongr
    have hrest_re : -((2 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ)) ≤
        ((∑ m₂ ∈ E, term ShellMode.pole m₂) + (∑ m₁ ∈ E, term m₁ ShellMode.pole) +
          (∑ m₁ ∈ E, ∑ m₂ ∈ E, term m₁ m₂)).re := by
      have hre_le := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrest_norm)).1
      linarith only [hre_le]
    linarith only [hpole_re, hrest_re]
  -- Step 5: Combine M_model.re and ‖M_actual - M_model‖
  have hSS_gt : c_ss * (Y : ℝ) ≤ globalOrdinarySingularSeries n * (Y : ℝ) :=
    mul_le_mul_of_nonneg_right (hSS_pos n (by omega) heven).le hY0.le
  have hM_re_diff : |M_actual.re - M_model.re| ≤ (c_ss / 10000000) * (Y : ℝ) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hreplace
  have hM_mod_c : 3 * ((c_ss / 10000000) * (Y : ℝ)) ≤ M_model.re := by
    have h1 : (3 / 10000000 : ℝ) * (c_ss * (Y : ℝ)) ≤ (3 / 10000000 : ℝ) * (globalOrdinarySingularSeries n * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left hSS_gt (by norm_num)
    have h2 : 3 * ((c_ss / 10000000) * (Y : ℝ)) = (3 / 10000000 : ℝ) * (c_ss * (Y : ℝ)) := by ring
    have h3 : (3 / 10000000 : ℝ) * (globalOrdinarySingularSeries n * (Y : ℝ)) =
        (3 / 10000000 : ℝ) * globalOrdinarySingularSeries n * (Y : ℝ) := by ring
    linarith only [h1, h2, h3, hM_model_lower]
  have hpos_c : 0 ≤ (c_ss / 10000000) * (Y : ℝ) := by positivity
  change (c_ss / 10000000) * (Y : ℝ) ≤ M_actual.re
  linarith only [hM_mod_c, (abs_le.mp hM_re_diff).1, hpos_c]

end MajorArcs

/-! ### Section 7: Minor-Arc Bilinear Bound, Bessel Inequality, and Shell Exceptional Sets -/

section MinorArcs

open Goldbach GoldbachSmoothWindow
open GoldbachPolynomialMinor205 (wave)
open scoped ComplexConjugate Classical

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

private theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

private theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

private theorem distToInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distToInt x ≤ |x - (m : ℝ)| := by
  unfold distToInt
  by_cases hm : round x = m
  · rw [hm]
  · have h1 : (1 : ℝ) ≤ |(round x : ℝ) - (m : ℝ)| := by
      have : (1 : ℤ) ≤ |round x - m| := Int.one_le_abs (sub_ne_zero.mpr hm)
      exact_mod_cast this
    have htri : |(round x : ℝ) - (m : ℝ)| ≤ |x - (round x : ℝ)| + |x - (m : ℝ)| := by
      calc
        |(round x : ℝ) - (m : ℝ)| = |((round x : ℝ) - x) + (x - (m : ℝ))| := by ring_nf
        _ ≤ |(round x : ℝ) - x| + |x - (m : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (m : ℝ)| := by rw [abs_sub_comm]
    have hr := abs_sub_round x
    linarith

private theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

private theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int (-x) (-(round x))
    push_cast at h
    refine h.trans_eq ?_
    rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]
    rfl
  · have h := distToInt_le_abs_sub_int x (-(round (-x)))
    push_cast at h
    refine h.trans_eq ?_
    rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]
    rfl

private theorem distToInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  apply le_antisymm
  · simpa using distToInt_le_abs_sub_int x 0
  · unfold distToInt
    by_cases hm : round x = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        have : (1 : ℤ) ≤ |round x| := Int.one_le_abs hm
        exact_mod_cast this
      have htri : |(round x : ℝ)| ≤ |x - (round x : ℝ)| + |x| := by
        calc
          |(round x : ℝ)| = |(round x : ℝ) - x + x| := by ring_nf
          _ ≤ |(round x : ℝ) - x| + |x| := abs_add_le _ _
          _ = |x - (round x : ℝ)| + |x| := by rw [abs_sub_comm]
      linarith

private theorem distToInt_sub_le_add (x y : ℝ) : distToInt x - |y| ≤ distToInt (x + y) := by
  have h1 := distToInt_le_abs_sub_int x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |x + y - (round (x + y) : ℝ)| + |y| := by
    calc
      |x - (round (x + y) : ℝ)| = |(x + y - (round (x + y) : ℝ)) + (-y)| := by ring_nf
      _ ≤ |x + y - (round (x + y) : ℝ)| + |-y| := abs_add_le _ _
      _ = |x + y - (round (x + y) : ℝ)| + |y| := by rw [abs_neg]
  unfold distToInt at *
  linarith

/-- Capped inverse distance min(B, 1 / (2 * ‖θ‖)). -/
noncomputable def invDist (B θ : ℝ) : ℝ :=
  if distToInt θ = 0 then B else min B (1 / (2 * distToInt θ))

private theorem invDist_nonneg {B : ℝ} (hB : 0 ≤ B) (θ : ℝ) : 0 ≤ invDist B θ := by
  unfold invDist
  split_ifs with h
  · exact hB
  · exact le_min hB (div_nonneg zero_le_one (mul_nonneg (by norm_num) (distToInt_nonneg θ)))

private theorem invDist_le_left (B θ : ℝ) : invDist B θ ≤ B := by
  unfold invDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem invDist_le_inv {B θ : ℝ} (hpos : 0 < distToInt θ) :
    invDist B θ ≤ 1 / (2 * distToInt θ) := by
  unfold invDist
  rw [ite_eq_right hpos.ne']
  exact min_le_right _ _

private theorem invDist_neg (B θ : ℝ) : invDist B (-θ) = invDist B θ := by
  simp only [invDist, distToInt_neg]

private theorem invDist_add_int (B θ : ℝ) (m : ℤ) : invDist B (θ + (m : ℝ)) = invDist B θ := by
  simp only [invDist, distToInt_add_int]

private theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem wave_int (m : ℤ) : wave (m : ℝ) = 1 := by
  unfold wave
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * I) = (m : ℂ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_wave_sub_one_ge (θ : ℝ) : 4 * distToInt θ ≤ ‖wave θ - 1‖ := by
  let u : ℝ := θ - (round θ : ℝ)
  have hwu : wave θ = wave u := by
    have h1 : θ = u + (round θ : ℝ) := by dsimp only [u]; ring
    rw [h1, wave_add, wave_int, mul_one]
  rw [hwu]
  have hsin : Complex.exp (((Real.pi * u : ℝ) : ℂ) * I) -
      Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * I) =
      2 * I * (Real.sin (Real.pi * u) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hfac : wave u - 1 =
      Complex.exp (((Real.pi * u : ℝ) : ℂ) * I) * (2 * I * (Real.sin (Real.pi * u) : ℂ)) := by
    rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    unfold wave
    congr 1
    · congr 1; push_cast; ring
    · have hz : ((Real.pi * u : ℝ) : ℂ) * I + ((-(Real.pi * u) : ℝ) : ℂ) * I = 0 := by
        push_cast; ring
      rw [hz, Complex.exp_zero]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have habs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    have hu_le : |u| ≤ 1 / 2 := abs_sub_round θ
    have hpiu : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have hpiu_hi : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpiu (by linarith [Real.pi_pos])
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg hu] at hsin_nn ⊢
      rw [show Real.pi * (-u) = -(Real.pi * u) by ring, Real.sin_neg] at hsin_nn ⊢
      rw [← abs_neg, abs_of_nonneg hsin_nn]
  rw [habs]
  have hpiu_le : Real.pi * |u| ≤ Real.pi / 2 := by
    have := abs_sub_round θ
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg u)) hpiu_le
  have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp [Real.pi_pos.ne']
  rw [hsimp] at hjordan
  change 4 * |u| ≤ 2 * Real.sin (Real.pi * |u|)
  linarith

private theorem norm_geom_wave_Icc_le {a b : ℕ} (hab : a ≤ b) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc a b, wave ((n : ℝ) * θ)‖ ≤ invDist ((b + 1 - a : ℕ) : ℝ) θ := by
  let L : ℕ := b + 1 - a
  have htriv : ‖∑ n ∈ Finset.Icc a b, wave ((n : ℝ) * θ)‖ ≤ (L : ℝ) := by
    calc
      ‖∑ n ∈ Finset.Icc a b, wave ((n : ℝ) * θ)‖
          ≤ ∑ n ∈ Finset.Icc a b, ‖wave ((n : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc a b, (1 : ℝ) := Finset.sum_congr rfl (fun _ _ => norm_wave _)
      _ = (L : ℝ) := by simp [L, Nat.card_Icc]
  unfold invDist
  split_ifs with h0
  · exact htriv
  · apply le_min htriv
    have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    have hne : wave θ - 1 ≠ 0 := by
      intro h
      have hge := norm_wave_sub_one_ge θ
      rw [h, norm_zero] at hge
      linarith
    have heq : Finset.Icc a b = (Finset.range L).map (addLeftEmbedding a) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨n - a, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    have hsum_eq : (∑ n ∈ Finset.Icc a b, wave ((n : ℝ) * θ)) =
        wave ((a : ℝ) * θ) * ∑ j ∈ Finset.range L, (wave θ) ^ j := by
      rw [heq, Finset.sum_map, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [addLeftEmbedding_apply, Nat.cast_add, add_mul, wave_add]
      congr 1
      unfold wave
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hgeom : (∑ j ∈ Finset.range L, (wave θ) ^ j) = ((wave θ) ^ L - 1) / (wave θ - 1) :=
      geom_sum_eq (sub_ne_zero.mp hne) L
    rw [hsum_eq, hgeom, norm_mul, norm_wave, one_mul, norm_div]
    have hnum : ‖(wave θ) ^ L - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_wave, one_pow, norm_one]
      norm_num
    have hden := norm_wave_sub_one_ge θ
    calc
      ‖(wave θ) ^ L - 1‖ / ‖wave θ - 1‖
          ≤ 2 / (4 * distToInt θ) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 1 / (2 * distToInt θ) := by field_simp [hpos.ne']; ring

private theorem sum_inv_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hnot]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hdiv_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
      rw [Real.log_div (by positivity) hm0.ne', inv_div] at hlog
      have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hm1.ne']; ring
      linarith
    linarith

set_option maxHeartbeats 800000 in
/-- Elementary Cauchy-Schwarz reduction of ‖shellSum P M α‖^2 to linear exponential sums
over the full interval (P, 2P]. -/
theorem shellSum_sq_le_invDist {P M : ℕ} (hP : 2 ≤ P) (hM : 2 ≤ M) (α : ℝ) :
    ‖shellSum P M α‖ ^ 2 ≤
      4 * (P : ℝ) * (M : ℝ) * (1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ))) ^ 3 *
        ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  let L : ℝ := 1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ))
  have hL_ge1 : 1 ≤ L := by
    have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have : 0 ≤ Real.log (2 * (P : ℝ) + 2 * (M : ℝ)) := Real.log_nonneg (by linarith)
    dsimp only [L]; linarith
  let c₂ (p₂ : ℕ) : ℂ := (scaledWeight (M : ℝ) (p₂ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ)
  let inner (p₁ : ℕ) : ℂ := ∑ p₂ ∈ P2Band M, c₂ p₂ * wave (((p₁ * p₂ : ℕ) : ℝ) * α)
  have hshell_eq : shellSum P M α = ∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ) : ℂ) * inner p₁ := by
    unfold shellSum
    apply Finset.sum_congr rfl
    intro p₁ _
    dsimp only [inner, c₂]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p₂ _
    ring
  have hcs : ‖shellSum P M α‖ ^ 2 ≤
      (∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ)) ^ 2) * ∑ p₁ ∈ P1Band P, ‖inner p₁‖ ^ 2 := by
    have htri : ‖shellSum P M α‖ ≤ ∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ) * ‖inner p₁‖ := by
      rw [hshell_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₁ hp₁ => ?_)
      have hlg : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp₁).2.one_le)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlg]
    calc
      ‖shellSum P M α‖ ^ 2 ≤ (∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ) * ‖inner p₁‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq (P1Band P) (fun p₁ => Real.log (p₁ : ℝ)) (fun p₁ => ‖inner p₁‖)
  have hfirst : (∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ)) ^ 2) ≤ 4 * (P : ℝ) * L := by
    have hterm (p₁ : ℕ) (hp₁ : p₁ ∈ P1Band P) : (Real.log (p₁ : ℝ)) ^ 2 ≤ L * Real.log (p₁ : ℝ) := by
      have hpr := (Finset.mem_filter.mp hp₁).2
      have hlg0 : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hp1_le : (p₁ : ℝ) ≤ 2 * (P : ℝ) + 2 * (M : ℝ) := by
        have h1 : p₁ ≤ 2 * P := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2; omega
        have h2 : (p₁ : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast h1
        linarith
      have hlgL : Real.log (p₁ : ℝ) ≤ L := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp1_le
        dsimp only [L]; linarith
      rw [sq]
      exact mul_le_mul_of_nonneg_right hlgL hlg0
    calc
      (∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ)) ^ 2) ≤ ∑ p₁ ∈ P1Band P, L * Real.log (p₁ : ℝ) :=
        Finset.sum_le_sum hterm
      _ = L * ∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ L * (4 * (P : ℝ)) := mul_le_mul_of_nonneg_left (sum_log_P1Band_le P) (by linarith)
      _ = 4 * (P : ℝ) * L := by ring
  -- Enlarge P1Band P to Icc (P + 1) (2 * P) and expand ‖inner p₁‖^2
  have hP1_sub : P1Band P ⊆ Finset.Icc (P + 1) (2 * P) := by
    intro p₁ hp₁
    have hm := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsecond : (∑ p₁ ∈ P1Band P, ‖inner p₁‖ ^ 2) ≤
      (M : ℝ) * L ^ 2 * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by
    have henlarge : (∑ p₁ ∈ P1Band P, ‖inner p₁‖ ^ 2) ≤
        ∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), ‖inner p₁‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hP1_sub (fun _ _ _ => sq_nonneg _)
    -- Expand ‖inner p₁‖^2 = (inner p₁ * conj (inner p₁)).re
    have hexpand :
        (∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), ‖inner p₁‖ ^ 2) =
        (∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
          (c₂ p₂ * starRingEnd ℂ (c₂ q₂)) *
            ∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))).re := by
      have hpt (p₁ : ℕ) : (‖inner p₁‖ ^ 2 : ℝ) =
          (∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
            (c₂ p₂ * starRingEnd ℂ (c₂ q₂)) * wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))).re := by
        have hsq : ((‖inner p₁‖ ^ 2 : ℝ) : ℂ) = inner p₁ * starRingEnd ℂ (inner p₁) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hre := congrArg Complex.re hsq
        rw [Complex.ofReal_re] at hre
        rw [hre]
        congr 1
        dsimp only [inner]
        rw [map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p₂ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q₂ _
        rw [map_mul]
        have hconj_w : starRingEnd ℂ (wave (((p₁ * q₂ : ℕ) : ℝ) * α)) = wave (-(((p₁ * q₂ : ℕ) : ℝ) * α)) := by
          unfold wave
          rw [← Complex.exp_conj]
          congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        rw [hconj_w]
        have hprod : wave (((p₁ * p₂ : ℕ) : ℝ) * α) * wave (-(((p₁ * q₂ : ℕ) : ℝ) * α)) =
            wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α)) := by
          rw [← wave_add]; congr 1; push_cast; ring
        calc
          c₂ p₂ * wave (((p₁ * p₂ : ℕ) : ℝ) * α) * (starRingEnd ℂ (c₂ q₂) * wave (-(((p₁ * q₂ : ℕ) : ℝ) * α)))
              = (c₂ p₂ * starRingEnd ℂ (c₂ q₂)) *
                  (wave (((p₁ * p₂ : ℕ) : ℝ) * α) * wave (-(((p₁ * q₂ : ℕ) : ℝ) * α))) := by ring
          _ = _ := by rw [hprod]
      simp_rw [hpt, ← Complex.re_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q₂ _
      exact (Finset.mul_sum _ _ _).symm
    have hc2_le (p₂ : ℕ) (hp₂ : p₂ ∈ P2Band M) : ‖c₂ p₂‖ ≤ L := by
      have hpr := (Finset.mem_filter.mp hp₂).2
      have hlg0 : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hp2_le : (p₂ : ℝ) ≤ 2 * (P : ℝ) + 2 * (M : ℝ) := by
        have h1 : p₂ ≤ 2 * M := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).2; omega
        have h2 : (p₂ : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h1
        linarith
      have hlgL : Real.log (p₂ : ℝ) ≤ L := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hpr.pos) hp2_le
        dsimp only [L]; linarith
      dsimp only [c₂]; unfold scaledWeight
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (weight_range _).1, Real.norm_of_nonneg hlg0]
      exact (mul_le_of_le_one_left hlg0 (weight_range _).2).trans hlgL
    have hP2_card : (P2Band M).card ≤ M := by
      have hsub : P2Band M ⊆ Finset.Ioc M (2 * M - 1) := Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc]; omega)
    have hdiag_and_off :
        (∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
          ‖∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖) ≤
        (M : ℝ) * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by
      have hgeom_pair (p₂ q₂ : ℕ) :
          ‖∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖ ≤
            invDist (P : ℝ) ((((p₂ : ℝ) - (q₂ : ℝ)) * α)) := by
        have h := norm_geom_wave_Icc_le (a := P + 1) (b := 2 * P) (by omega) (((p₂ : ℝ) - (q₂ : ℝ)) * α)
        simpa only [show 2 * P + 1 - (P + 1) = P by omega] using h
      have hrow (p₂ : ℕ) (hp₂ : p₂ ∈ P2Band M) :
          (∑ q₂ ∈ P2Band M, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) ≤
            (P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) := by
        -- Split q₂ into q₂ = p₂, q₂ < p₂, q₂ > p₂
        let Slt := (P2Band M).filter (fun q₂ => q₂ < p₂)
        let Sgt := (P2Band M).filter (fun q₂ => p₂ < q₂)
        have hpart : (∑ q₂ ∈ P2Band M, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) =
            invDist (P : ℝ) 0 +
              (∑ q₂ ∈ Slt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) +
              (∑ q₂ ∈ Sgt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) := by
          rw [← Finset.add_sum_erase _ _ hp₂, sub_self, zero_mul, add_assoc]
          congr 1
          have her : (P2Band M).erase p₂ = Slt ∪ Sgt := by
            ext q₂
            simp only [Finset.mem_erase, Finset.mem_union, Slt, Sgt, Finset.mem_filter]
            constructor
            · rintro ⟨hne, hmem⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inl ⟨hmem, hlt⟩
              · exact Or.inr ⟨hmem, hgt⟩
            · rintro (⟨hmem, hlt⟩ | ⟨hmem, hgt⟩)
              · exact ⟨hlt.ne, hmem⟩
              · exact ⟨hgt.ne', hmem⟩
          have hdj : Disjoint Slt Sgt := by
            rw [Finset.disjoint_left]; intro q₂ h1 h2
            simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
          rw [her, Finset.sum_union hdj]
        rw [hpart]
        have h0 : invDist (P : ℝ) 0 ≤ (P : ℝ) := invDist_le_left _ _
        have hlt_le : (∑ q₂ ∈ Slt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) ≤
            ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) := by
          have hinj : Set.InjOn (fun q₂ => p₂ - q₂) (Slt : Set ℕ) := by
            intro a ha b hb h
            simp only [Slt, Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at h
            omega
          have hsub : Slt.image (fun q₂ => p₂ - q₂) ⊆ Finset.Icc 1 M := by
            intro h hh
            obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hh
            have hm1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
            have hm2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
            have hlt := (Finset.mem_filter.mp hq₂).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ q₂ ∈ Slt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) =
              ∑ h ∈ Slt.image (fun q₂ => p₂ - q₂), invDist (P : ℝ) ((h : ℝ) * α) := by
            rw [Finset.sum_image hinj]
            apply Finset.sum_congr rfl
            intro q₂ hq₂
            have hlt : q₂ ≤ p₂ := (Finset.mem_filter.mp hq₂).2.le
            rw [Nat.cast_sub hlt]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => invDist_nonneg hP0.le _)
        have hgt_le : (∑ q₂ ∈ Sgt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) ≤
            ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) := by
          have hinj : Set.InjOn (fun q₂ => q₂ - p₂) (Sgt : Set ℕ) := by
            intro a ha b hb h
            simp only [Sgt, Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at h
            omega
          have hsub : Sgt.image (fun q₂ => q₂ - p₂) ⊆ Finset.Icc 1 M := by
            intro h hh
            obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hh
            have hm1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
            have hm2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1
            have hgt := (Finset.mem_filter.mp hq₂).2
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have heq : (∑ q₂ ∈ Sgt, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α)) =
              ∑ h ∈ Sgt.image (fun q₂ => q₂ - p₂), invDist (P : ℝ) ((h : ℝ) * α) := by
            rw [Finset.sum_image hinj]
            apply Finset.sum_congr rfl
            intro q₂ hq₂
            have hgt : p₂ ≤ q₂ := (Finset.mem_filter.mp hq₂).2.le
            rw [← invDist_neg, show -(((p₂ : ℝ) - (q₂ : ℝ)) * α) = (((q₂ - p₂ : ℕ) : ℝ) * α) by
              rw [Nat.cast_sub hgt]; ring]
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => invDist_nonneg hP0.le _)
        linarith
      calc
        (∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
            ‖∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖)
            ≤ ∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M, invDist (P : ℝ) (((p₂ : ℝ) - (q₂ : ℝ)) * α) :=
              Finset.sum_le_sum (fun p₂ _ => Finset.sum_le_sum (fun q₂ _ => hgeom_pair p₂ q₂))
        _ ≤ ∑ _p₂ ∈ P2Band M, ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) :=
              Finset.sum_le_sum hrow
        _ = ((P2Band M).card : ℝ) * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hP2_card)
              have : 0 ≤ ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) :=
                Finset.sum_nonneg (fun _ _ => invDist_nonneg hP0.le _)
              linarith
    calc
      (∑ p₁ ∈ P1Band P, ‖inner p₁‖ ^ 2)
          ≤ ∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), ‖inner p₁‖ ^ 2 := henlarge
      _ ≤ ‖∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
            (c₂ p₂ * starRingEnd ℂ (c₂ q₂)) *
              ∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖ := by
            rw [hexpand]; exact Complex.re_le_norm _
      _ ≤ ∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
            L ^ 2 * ‖∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun q₂ hq₂ => ?_))
            rw [norm_mul, norm_mul, RCLike.norm_conj]
            have h12 : ‖c₂ p₂‖ * ‖c₂ q₂‖ ≤ L ^ 2 := by
              rw [sq]; exact mul_le_mul (hc2_le p₂ hp₂) (hc2_le q₂ hq₂) (norm_nonneg _) (by linarith)
            exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      _ = L ^ 2 * ∑ p₂ ∈ P2Band M, ∑ q₂ ∈ P2Band M,
            ‖∑ p₁ ∈ Finset.Icc (P + 1) (2 * P), wave ((p₁ : ℝ) * (((p₂ : ℝ) - (q₂ : ℝ)) * α))‖ := by
            simp_rw [← Finset.mul_sum]
      _ ≤ L ^ 2 * ((M : ℝ) * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α))) :=
            mul_le_mul_of_nonneg_left hdiag_and_off (sq_nonneg _)
      _ = (M : ℝ) * L ^ 2 * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by ring
  calc
    ‖shellSum P M α‖ ^ 2
        ≤ (∑ p₁ ∈ P1Band P, (Real.log (p₁ : ℝ)) ^ 2) * ∑ p₁ ∈ P1Band P, ‖inner p₁‖ ^ 2 := hcs
    _ ≤ (4 * (P : ℝ) * L) *
          ((M : ℝ) * L ^ 2 * ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α))) :=
          mul_le_mul hfirst hsecond (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = 4 * (P : ℝ) * (M : ℝ) * L ^ 3 *
          ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := by ring

private theorem sum_invDist_block_le {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (a : ℤ) (hcop : IsCoprime a (q : ℤ)) {β : ℝ} (hβ : |β| ≤ 1 / ((q : ℝ) ^ 2)) (k : ℕ) :
    (∑ r ∈ Finset.range q, invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β))) ≤
      5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le hq).ne'⟩
  let θ_k : ℝ := ((k * q : ℕ) : ℝ) * β
  let m : ℤ := round ((q : ℝ) * θ_k)
  let δ : ℝ := θ_k - (m : ℝ) / (q : ℝ)
  have hδ : |δ| ≤ 1 / (2 * (q : ℝ)) := by
    have h1 := abs_sub_round ((q : ℝ) * θ_k)
    have hrew : θ_k - (round ((q : ℝ) * θ_k) : ℝ) / (q : ℝ) =
        ((q : ℝ) * θ_k - (round ((q : ℝ) * θ_k) : ℝ)) / (q : ℝ) := by
      field_simp [hq0.ne']
    dsimp only [δ, m]
    rw [hrew, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
    calc
      |(q : ℝ) * θ_k - (round ((q : ℝ) * θ_k) : ℝ)| ≤ 1 / 2 := h1
      _ = 1 / (2 * (q : ℝ)) * (q : ℝ) := by field_simp [hq0.ne']
  -- Map r ∈ range q bijectively to s = ((r * a + m) mod q).toNat ∈ range q
  let sMap (r : ℕ) : ℕ := (((r : ZMod q) * (a : ZMod q) + (m : ZMod q))).val
  have hsMap_mem (r : ℕ) : sMap r ∈ Finset.range q := Finset.mem_range.mpr (ZMod.val_lt _)
  obtain ⟨u, v, huv⟩ := hcop
  have hua : (u : ZMod q) * (a : ZMod q) = 1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) huv
    push_cast at hcast
    simpa only [ZMod.natCast_self, mul_zero, add_zero] using hcast
  have hsMap_inj : Set.InjOn sMap (Finset.range q : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hval : ((r₁ : ZMod q) * (a : ZMod q) + (m : ZMod q)) =
        ((r₂ : ZMod q) * (a : ZMod q) + (m : ZMod q)) := by
      have := congrArg (fun n : ℕ => (n : ZMod q)) heq
      simpa only [sMap, ZMod.natCast_zmod_val] using this
    have hmul : (r₁ : ZMod q) * (a : ZMod q) = (r₂ : ZMod q) * (a : ZMod q) := add_right_cancel hval
    have hreq : (r₁ : ZMod q) = (r₂ : ZMod q) := by
      calc
        (r₁ : ZMod q) = (r₁ : ZMod q) * ((u : ZMod q) * (a : ZMod q)) := by rw [hua, mul_one]
        _ = ((r₁ : ZMod q) * (a : ZMod q)) * (u : ZMod q) := by ring
        _ = ((r₂ : ZMod q) * (a : ZMod q)) * (u : ZMod q) := by rw [hmul]
        _ = (r₂ : ZMod q) * ((u : ZMod q) * (a : ZMod q)) := by ring
        _ = (r₂ : ZMod q) := by rw [hua, mul_one]
    have h1 := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hr₁))
    have h2 := ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hr₂))
    rw [← h1, ← h2, hreq]
  have hterm_le (r : ℕ) (hr : r ∈ Finset.range q) :
      invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) ≤
        if sMap r ≤ 2 ∨ q - 2 ≤ sMap r then (P : ℝ)
        else (q : ℝ) / (2 * (min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) - 2)) := by
    split_ifs with hbad
    · exact invDist_le_left _ _
    · have ⟨hs_gt2, hs_lt⟩ : ¬ sMap r ≤ 2 ∧ ¬ q - 2 ≤ sMap r := not_or.mp hbad
      let s : ℕ := sMap r
      -- Show (k*q + r)*(a/q + β) = integer + s/q + (δ + r*β)
      have hmod_int : ∃ t : ℤ, ((r : ℤ) * a + m : ℤ) = (s : ℤ) + (q : ℤ) * t := by
        have hcast : (r : ZMod q) * (a : ZMod q) + (m : ZMod q) = (s : ZMod q) := by
          dsimp only [s, sMap]
          exact (ZMod.natCast_zmod_val _).symm
        have hsub0 : ((((r : ℤ) * a + m - (s : ℤ)) : ℤ) : ZMod q) = 0 := by
          push_cast; exact sub_eq_zero.mpr hcast
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub0
        exact ⟨t, by linarith⟩
      obtain ⟨t, ht⟩ := hmod_int
      have hshift_eq : ((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β) =
          (((k : ℤ) * a + t : ℤ) : ℝ) + ((s : ℝ) / (q : ℝ) + (δ + (r : ℝ) * β)) := by
        have htR : (r : ℝ) * (a : ℝ) + (m : ℝ) = (s : ℝ) + (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
        dsimp only [δ, θ_k]
        push_cast
        field_simp [hq0.ne']
        nlinarith only [htR, hq0]
      have hdist_eq : distToInt (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
          distToInt ((s : ℝ) / (q : ℝ) + (δ + (r : ℝ) * β)) := by
        rw [hshift_eq, add_comm, distToInt_add_int]
      have hdist_sq : distToInt ((s : ℝ) / (q : ℝ)) = min (s : ℝ) ((q : ℝ) - (s : ℝ)) / (q : ℝ) := by
        have hs_lt_q : s < q := ZMod.val_lt _
        by_cases hhalf : 2 * s ≤ q
        · have hhalfR : 2 * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhalf
          have h1 : |(s : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
            rw [abs_of_nonneg (by positivity), div_le_iff₀ hq0]
            linarith only [hhalfR]
          rw [distToInt_eq_abs_of_le_half h1, abs_of_nonneg (by positivity),
            min_eq_left (by linarith only [hhalfR])]
        · have h2 : (q : ℝ) < 2 * (s : ℝ) := by exact_mod_cast (show q < 2 * s by omega)
          have h3 : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs_lt_q.le
          have h1 : |((s : ℝ) / (q : ℝ) - 1)| ≤ 1 / 2 := by
            rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hq0]; exact h3), neg_sub,
              show 1 - (s : ℝ) / (q : ℝ) = ((q : ℝ) - (s : ℝ)) / (q : ℝ) by field_simp [hq0.ne'],
              div_le_iff₀ hq0]
            linarith only [h2]
          have hshift1 : distToInt ((s : ℝ) / (q : ℝ)) = distToInt ((s : ℝ) / (q : ℝ) - 1) := by
            simpa only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] using
              (distToInt_add_int ((s : ℝ) / (q : ℝ)) (-1)).symm
          rw [hshift1, distToInt_eq_abs_of_le_half h1]
          rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hq0]; exact h3), neg_sub,
            show 1 - (s : ℝ) / (q : ℝ) = ((q : ℝ) - (s : ℝ)) / (q : ℝ) by field_simp [hq0.ne'],
            min_eq_right (by linarith only [h2])]
      have herr_small : |δ + (r : ℝ) * β| ≤ 3 / (2 * (q : ℝ)) := by
        have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr).le
        have hrβ : |(r : ℝ) * β| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          calc
            (r : ℝ) * |β| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) := mul_le_mul hr_le hβ (abs_nonneg _) hq0.le
            _ = 1 / (q : ℝ) := by field_simp [hq0.ne']
        refine (abs_add_le δ ((r : ℝ) * β)).trans ?_
        have : 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) = 3 / (2 * (q : ℝ)) := by field_simp [hq0.ne']; ring
        linarith
      have hmin_ge3 : (3 : ℝ) ≤ min (s : ℝ) ((q : ℝ) - (s : ℝ)) := by
        apply le_min
        · exact_mod_cast (show 3 ≤ s by omega)
        · have : 3 + s ≤ q := by omega
          have hR : 3 + (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          linarith
      have hdist_lo : (min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2) / (q : ℝ) ≤
          distToInt (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
        rw [hdist_eq]
        have hsub := distToInt_sub_le_add ((s : ℝ) / (q : ℝ)) (δ + (r : ℝ) * β)
        rw [hdist_sq] at hsub
        have hstep : 3 / (2 * (q : ℝ)) ≤ 2 / (q : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hq0]; linarith
        rw [sub_div]
        linarith
      have hpos_lo : 0 < (min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2) / (q : ℝ) := by
        apply div_pos (by linarith) hq0
      have hinv := invDist_le_inv (B := (P : ℝ)) (hpos_lo.trans_le hdist_lo)
      refine hinv.trans ?_
      have heq2 : (q : ℝ) / (2 * (min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2)) =
          1 / (2 * ((min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2) / (q : ℝ))) := by
        field_simp [hq0.ne', (show min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2 ≠ 0 by linarith)]
      rw [heq2]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- Sum over r ∈ range q and reindex by s = sMap r ∈ range q
  let g (s : ℕ) : ℝ :=
    if s ≤ 2 ∨ q - 2 ≤ s then (P : ℝ)
    else (q : ℝ) / (2 * (min (s : ℝ) ((q : ℝ) - (s : ℝ)) - 2))
  have hg_nonneg (s : ℕ) : 0 ≤ g s := by
    dsimp only [g]
    split_ifs with h
    · exact hP0.le
    · have ⟨hnot1, hnot2⟩ : ¬ s ≤ 2 ∧ ¬ q - 2 ≤ s := not_or.mp h
      have h1 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
      have h2 : (3 : ℝ) ≤ (q : ℝ) - (s : ℝ) := by
        have : 3 + s ≤ q := by omega
        have : 3 + (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
        linarith
      have hmin : (3 : ℝ) ≤ min (s : ℝ) ((q : ℝ) - (s : ℝ)) := le_min h1 h2
      exact div_nonneg hq0.le (by linarith)
  have hsum_img : (∑ r ∈ Finset.range q, g (sMap r)) ≤ ∑ s ∈ Finset.range q, g s := by
    rw [← Finset.sum_image hsMap_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => hg_nonneg s)
    intro s hs
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hs
    exact hsMap_mem r
  -- Split ∑ s ∈ range q, g s into bad (card <= 5) and good (3 <= s <= q - 3)
  let Bbad := (Finset.range q).filter (fun s => s ≤ 2 ∨ q - 2 ≤ s)
  let Bgood := (Finset.range q).filter (fun s => ¬ (s ≤ 2 ∨ q - 2 ≤ s))
  have hBbad_card : Bbad.card ≤ 5 := by
    have hsub : Bbad ⊆ ({0, 1, 2, q - 2, q - 1} : Finset ℕ) := by
      intro s hs
      have hm := Finset.mem_filter.mp hs
      have hlt := Finset.mem_range.mp hm.1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (by
      calc
        ({0, 1, 2, q - 2, q - 1} : Finset ℕ).card ≤ ({1, 2, q - 2, q - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({2, q - 2, q - 1} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({q - 2, q - 1} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({q - 1} : Finset ℕ).card + 1 + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 5 := by simp)
  have hBbad_sum : (∑ s ∈ Bbad, g s) ≤ 5 * (P : ℝ) := by
    calc
      (∑ s ∈ Bbad, g s) = ∑ _s ∈ Bbad, (P : ℝ) :=
        Finset.sum_congr rfl (fun s hs => by dsimp only [g]; rw [ite_eq_left (Finset.mem_filter.mp hs).2])
      _ = (Bbad.card : ℝ) * (P : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (P : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hBbad_card) hP0.le
  have hBgood_sum : (∑ s ∈ Bgood, g s) ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
    let G1 := Bgood.filter (fun s => 2 * s ≤ q)
    let G2 := Bgood.filter (fun s => ¬ 2 * s ≤ q)
    rw [← Finset.sum_filter_add_sum_filter_not Bgood (fun s => 2 * s ≤ q)]
    have hG1 : (∑ s ∈ G1, g s) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hterm1 (s : ℕ) (hs : s ∈ G1) : g s = ((q : ℝ) / 2) * (1 / ((s - 2 : ℕ) : ℝ)) := by
        have h1 := Finset.mem_filter.mp hs
        have h2 := Finset.mem_filter.mp h1.1
        have hnot := h2.2
        have h1R : 2 * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast h1.2
        dsimp only [g]
        rw [ite_eq_right hnot]
        have hmin : min (s : ℝ) ((q : ℝ) - (s : ℝ)) = (s : ℝ) := min_eq_left (by linarith only [h1R])
        rw [hmin, Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]
        have hs2 : (s : ℝ) - 2 ≠ 0 := by
          have h3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 3 ≤ s by omega)
          linarith only [h3]
        field_simp [hs2]
      have hinj1 : Set.InjOn (fun s : ℕ => s - 2) (G1 : Set ℕ) := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).2
        dsimp only at h
        omega
      have hsub1 : G1.image (fun s : ℕ => s - 2) ⊆ Finset.Icc 1 q := by
        intro j hj
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
        have hlt := Finset.mem_range.mp h2.1
        have hnot := h2.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        (∑ s ∈ G1, g s) = ∑ s ∈ G1, ((q : ℝ) / 2) * (1 / ((s - 2 : ℕ) : ℝ)) := Finset.sum_congr rfl hterm1
        _ = ((q : ℝ) / 2) * ∑ j ∈ G1.image (fun s : ℕ => s - 2), (1 : ℝ) / (j : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_image hinj1]
        _ ≤ ((q : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_Icc_le hq) (by positivity)
        _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
              have hlg : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
              nlinarith only [hq0, hlg]
    have hG2 : (∑ s ∈ G2, g s) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
      have hterm2 (s : ℕ) (hs : s ∈ G2) : g s = ((q : ℝ) / 2) * (1 / ((q - s - 2 : ℕ) : ℝ)) := by
        have h1 := Finset.mem_filter.mp hs
        have h2 := Finset.mem_filter.mp h1.1
        have hnot := h2.2
        have h1R : (q : ℝ) < 2 * (s : ℝ) := by exact_mod_cast (show q < 2 * s by omega)
        dsimp only [g]
        rw [ite_eq_right hnot]
        have hmin : min (s : ℝ) ((q : ℝ) - (s : ℝ)) = (q : ℝ) - (s : ℝ) := min_eq_right (by linarith only [h1R])
        rw [hmin, Nat.cast_sub (by omega : 2 ≤ q - s), Nat.cast_sub (by omega : s ≤ q), Nat.cast_ofNat]
        have hqs2 : (q : ℝ) - (s : ℝ) - 2 ≠ 0 := by
          have h3 : (3 : ℝ) + (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 + s ≤ q by omega)
          linarith only [h3]
        field_simp [hqs2]
      have hinj2 : Set.InjOn (fun s : ℕ => q - s - 2) (G2 : Set ℕ) := by
        intro a ha b hb h
        have ha' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).2
        have halt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
        have hblt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
        dsimp only at h
        omega
      have hsub2 : G2.image (fun s : ℕ => q - s - 2) ⊆ Finset.Icc 1 q := by
        intro j hj
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
        have hnot := h2.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc
        (∑ s ∈ G2, g s) = ∑ s ∈ G2, ((q : ℝ) / 2) * (1 / ((q - s - 2 : ℕ) : ℝ)) := Finset.sum_congr rfl hterm2
        _ = ((q : ℝ) / 2) * ∑ j ∈ G2.image (fun s : ℕ => q - s - 2), (1 : ℝ) / (j : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_image hinj2]
        _ ≤ ((q : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)) (by positivity)
        _ ≤ ((q : ℝ) / 2) * (1 + Real.log (q : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_inv_Icc_le hq) (by positivity)
        _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
              have hlg : 0 ≤ 1 + Real.log (q : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hq : (1 : ℝ) ≤ (q : ℝ))]
              nlinarith only [hq0, hlg]
    linarith only [hG1, hG2]
  calc
    (∑ r ∈ Finset.range q, invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        ≤ ∑ r ∈ Finset.range q, g (sMap r) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ s ∈ Finset.range q, g s := hsum_img
    _ = (∑ s ∈ Bbad, g s) + ∑ s ∈ Bgood, g s := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ 5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := add_le_add hBbad_sum hBgood_sum

set_option maxHeartbeats 1200000 in
/-- Pointwise minor-arc and major-arc-skirt bound for ‖shellSum P M α‖^2. -/
theorem minor_arc_pointwise_bound {η : ℝ} (hη : 0 < η) (hη_sm : η ≤ 1 / 1000000) :
    ∃ Y₁ : ℕ, ∀ Y : ℕ, Y₁ ≤ Y → ∀ P : ℕ,
      (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) → (P : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) →
      let M := Y / (3 * P)
      let Q := ⌊(Y : ℝ) ^ η⌋₊
      let R := (Y : ℝ) ^ η / (Y : ℝ)
      ∀ α : ℝ, α ∈ Set.Icc (-R) (1 - R) \ majorUnion Q R →
        ‖shellSum P M α‖ ^ 2 ≤ 400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4 := by
  have hY_ev : ∀ᶠ Y : ℕ in atTop,
      100000 ≤ Y ∧
      (4 : ℝ) ≤ (Y : ℝ) ^ η ∧
      100 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (1 / 4 : ℝ) ∧
      (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ^ (1 - η) ∧
      (Y : ℝ) ^ (5 / 8 : ℝ) ≤ (Y : ℝ) ^ (1 - η) ∧
      64 * (Y : ℝ) ^ (η + 5 / 8) < (Y : ℝ) := by
    have h1 : ∀ᶠ Y : ℕ in atTop, 100000 ≤ Y := eventually_ge_atTop _
    have h2 : ∀ᶠ Y : ℕ in atTop, (4 : ℝ) ≤ (Y : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
    have h3 : ∀ᶠ Y : ℕ in atTop, 100 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 4 - η)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 100, eventually_ge_atTop (1 : ℕ)] with Y hY100 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        100 * (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (1 / 4 - η) * (Y : ℝ) ^ η :=
          mul_le_mul_of_nonneg_right hY100 (by positivity)
        _ = (Y : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hY0]; ring_nf
    have h4 : ∀ᶠ Y : ℕ in atTop, 64 * (Y : ℝ) ^ (η + 5 / 8) < (Y : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 / 8 - η)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 64, eventually_ge_atTop (1 : ℕ)] with Y hY64 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        64 * (Y : ℝ) ^ (η + 5 / 8) < (Y : ℝ) ^ (3 / 8 - η) * (Y : ℝ) ^ (η + 5 / 8) :=
          mul_lt_mul_of_pos_right hY64 (Real.rpow_pos_of_pos hY0 _)
        _ = (Y : ℝ) := by
              rw [← Real.rpow_add hY0, show (3 / 8 - η) + (η + 5 / 8) = 1 by ring, Real.rpow_one]
    filter_upwards [h1, h2, h3, h4] with Y a1 a2 a3 a4
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    exact ⟨a1, a2, a3,
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith),
      Real.rpow_le_rpow_of_exponent_le hY1 (by linarith), a4⟩
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp hY_ev
  refine ⟨Y₁, ?_⟩
  intro Y hY P hPlo hPhi
  dsimp only
  intro α hα
  obtain ⟨hY100, hYη4, h100Yη, hP_le_1mη, h58_le_1mη, h64_lt⟩ := hY₁ Y hY
  let M : ℕ := Y / (3 * P)
  let Q : ℕ := ⌊(Y : ℝ) ^ η⌋₊
  let R : ℝ := (Y : ℝ) ^ η / (Y : ℝ)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hP2 : 2 ≤ P := by
    have h1 : (2 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := by
      have h2 : (Y : ℝ) ^ η ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      linarith
    exact_mod_cast h1.trans hPlo
  have hP1 : 1 ≤ P := by omega
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have hPM_hi : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) / 3 := by
    have hnat : 3 * P * M ≤ Y := by
      dsimp only [M]; simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hR : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
    linarith
  have hM_le_58 : (M : ℝ) ≤ (Y : ℝ) ^ (5 / 8 : ℝ) := by
    have h1 : (Y : ℝ) ^ (3 / 8 : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by nlinarith
    calc
      (M : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ (3 / 8 : ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = (Y : ℝ) ^ (5 / 8 : ℝ) := by
            nth_rewrite 1 [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_sub hY0]; norm_num
  have hM2 : 2 ≤ M := by
    have h1 : (10 : ℝ) * (P : ℝ) ≤ (Y : ℝ) := by
      have h716 : 10 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) := by
        have hY9 : (10 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) := by
          have h1 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
          linarith
        calc
          10 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hY9 (by positivity)
          _ = (Y : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
      linarith [mul_le_mul_of_nonneg_left hPhi (by norm_num : (0 : ℝ) ≤ 10)]
    have hnat : 10 * P ≤ Y := by exact_mod_cast h1
    dsimp only [M]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 3 * P)).mpr (by omega)
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hQ_ge : (Y : ℝ) ^ η / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Y : ℝ) ^ η)
    dsimp only [Q]; linarith
  have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_num; linarith)
  have hQR : (Q : ℝ) ≤ (Y : ℝ) ^ η := Nat.floor_le (by positivity)
  -- Dirichlet approximation with cutoff D_dir = ⌊Y / (8 * Y^η)⌋₊
  let D_dir : ℕ := ⌊(Y : ℝ) / (8 * (Y : ℝ) ^ η)⌋₊
  have hD_ge : (Y : ℝ) / (16 * (Y : ℝ) ^ η) ≤ (D_dir : ℝ) := by
    have h1 : (Y : ℝ) / (8 * (Y : ℝ) ^ η) ≥ 2 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      have h2 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      linarith
    have hlt := Nat.lt_floor_add_one ((Y : ℝ) / (8 * (Y : ℝ) ^ η))
    have hhalf : (Y : ℝ) / (16 * (Y : ℝ) ^ η) = (1 / 2 : ℝ) * ((Y : ℝ) / (8 * (Y : ℝ) ^ η)) := by ring
    dsimp only [D_dir]
    linarith only [h1, hlt, hhalf]
  have hD_le : (D_dir : ℝ) ≤ (Y : ℝ) / (8 * (Y : ℝ) ^ η) := Nat.floor_le (by positivity)
  have hD_pos : 0 < D_dir := by
    have : (1 : ℝ) ≤ (D_dir : ℝ) := by
      have h2 : (Y : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have : (1 : ℝ) ≤ (Y : ℝ) / (16 * (Y : ℝ) ^ η) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast this
  obtain ⟨rRat, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hD_pos
  let q : ℕ := rRat.den
  let a : ℤ := rRat.num
  let β : ℝ := α - (a : ℝ) / (q : ℝ)
  have hq1 : 1 ≤ q := rRat.pos
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hqD : q ≤ D_dir := hr_den
  have hcopZ : IsCoprime a (q : ℤ) := by
    have hgcd : Nat.Coprime a.natAbs q := rRat.reduced
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact hgcd
  have hβ_le : |β| ≤ 1 / ((D_dir : ℝ) * (q : ℝ)) := by
    have hr_cast : (rRat : ℝ) = (a : ℝ) / (q : ℝ) := by
      dsimp only [a, q]; exact Rat.cast_def rRat
    rw [hr_cast] at hr_approx
    refine hr_approx.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    have hD1 : (D_dir : ℝ) ≤ (D_dir : ℝ) + 1 := by linarith
    nlinarith
  have hβ_Y : |β| ≤ 16 * (Y : ℝ) ^ η / ((q : ℝ) * (Y : ℝ)) := by
    refine hβ_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (Y : ℝ) ≤ 16 * (Y : ℝ) ^ η * (D_dir : ℝ) := by
      have := (div_le_iff₀ (by positivity : 0 < 16 * (Y : ℝ) ^ η)).mp hD_ge
      linarith
    nlinarith
  -- Bound ∑ h ∈ Icc 1 M, invDist P (h * α) <= 20 * Y^(1 - η) * (1 + log (2*Y))
  have hsum_invDist :
      (∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) ≤
        20 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
    have hlog2Y_nn : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    have hq_le_Y : (q : ℝ) ≤ (Y : ℝ) := by
      have h1 : (q : ℝ) ≤ (D_dir : ℝ) := by exact_mod_cast hqD
      have h2 : (Y : ℝ) / (8 * (Y : ℝ) ^ η) ≤ (Y : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hlogq_le : Real.log (q : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
      Real.log_le_log hq0 (by linarith)
    by_cases hqQ : Q < q
    · -- Case A: Q < q <= D_dir
      have hβ_qsq : |β| ≤ 1 / ((q : ℝ) ^ 2) := by
        refine hβ_le.trans ?_
        apply one_div_le_one_div_of_le (by positivity)
        have : (q : ℝ) ≤ (D_dir : ℝ) := by exact_mod_cast hqD
        nlinarith
      -- Cover Icc 1 M by blocks k = 0, ..., M / q of length q
      let K : ℕ := M / q + 1
      have hsub : Finset.Icc 1 M ⊆ ((Finset.range K) ×ˢ (Finset.range q)).image (fun kr => kr.1 * q + kr.2) := by
        intro h hh
        have hm := Finset.mem_Icc.mp hh
        refine Finset.mem_image.mpr ⟨(h / q, h.mod q), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm.2))
        · exact Finset.mem_range.mpr (Nat.mod_lt h (by omega))
        · exact (Nat.div_add_mod' h q)
      have hcover : (∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) ≤
          ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q, invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * α) := by
        have hinj : Set.InjOn (fun kr : ℕ × ℕ => kr.1 * q + kr.2)
            (((Finset.range K) ×ˢ (Finset.range q) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          rintro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
          have hr1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2
          have hr2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2
          dsimp only at heq
          have hqeq : k₁ = k₂ := by
            have hd1 : (k₁ * q + r₁) / q = k₁ := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, add_zero]
            have hd2 : (k₂ * q + r₂) / q = k₂ := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, add_zero]
            rw [← hd1, ← hd2, heq]
          subst hqeq
          exact Prod.ext rfl (by omega)
        calc
          (∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α))
              ≤ ∑ h ∈ ((Finset.range K) ×ˢ (Finset.range q)).image (fun kr => kr.1 * q + kr.2),
                  invDist (P : ℝ) ((h : ℝ) * α) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => invDist_nonneg hP0.le _)
          _ = ∑ kr ∈ (Finset.range K) ×ˢ (Finset.range q), invDist (P : ℝ) (((kr.1 * q + kr.2 : ℕ) : ℝ) * α) :=
                Finset.sum_image hinj
          _ = _ := Finset.sum_product _ _ _
      have hα_eq : α = (a : ℝ) / (q : ℝ) + β := by dsimp only [β]; ring
      have hK_le : (K : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
        dsimp only [K]; push_cast
        have : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := Nat.cast_div_le
        linarith
      have hq_lo : (Y : ℝ) ^ η / 2 ≤ (q : ℝ) := by
        have : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ.le
        linarith
      have hY1mη : (Y : ℝ) / (Y : ℝ) ^ η = (Y : ℝ) ^ (1 - η) := by
        nth_rewrite 1 [← Real.rpow_one (Y : ℝ)]
        rw [← Real.rpow_sub hY0]
      have hPM_q : 5 * (P : ℝ) * (M : ℝ) / (q : ℝ) ≤ 4 * (Y : ℝ) ^ (1 - η) := by
        calc
          5 * (P : ℝ) * (M : ℝ) / (q : ℝ)
              ≤ 5 * ((Y : ℝ) / 3) / ((Y : ℝ) ^ η / 2) := by
                have h1 : 5 * (P : ℝ) * (M : ℝ) ≤ 5 * ((Y : ℝ) / 3) := by linarith
                exact div_le_div₀ (by positivity) h1 (by positivity) hq_lo
          _ = (10 / 3 : ℝ) * ((Y : ℝ) / (Y : ℝ) ^ η) := by ring
          _ ≤ 4 * (Y : ℝ) ^ (1 - η) := by rw [hY1mη]; linarith [Real.rpow_nonneg hY0.le (1 - η)]
      have hq_hi : (q : ℝ) ≤ (Y : ℝ) ^ (1 - η) / 8 := by
        have h1 : (q : ℝ) ≤ (D_dir : ℝ) := by exact_mod_cast hqD
        rw [← hY1mη]
        linarith [show (Y : ℝ) / (8 * (Y : ℝ) ^ η) = (Y : ℝ) / (Y : ℝ) ^ η / 8 by ring]
      calc
        (∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α))
            ≤ ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range q,
                invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ) + β)) := by
              rw [← hα_eq]; exact hcover
        _ ≤ ∑ _k ∈ Finset.range K, (5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
              Finset.sum_le_sum (fun k _ => sum_invDist_block_le hP1 hq1 a hcopZ hβ_qsq k)
        _ = (K : ℝ) * (5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (2 * (Y : ℝ)))) := by
              have hlgq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))
              have hnn : 0 ≤ 5 * (P : ℝ) + 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by nlinarith only [hP0, hq0, hlgq]
              apply mul_le_mul hK_le (by gcongr) hnn (by positivity)
        _ = 5 * (P : ℝ) * (M : ℝ) / (q : ℝ) + 5 * (P : ℝ) +
            2 * (M : ℝ) * (1 + Real.log (2 * (Y : ℝ))) +
            2 * (q : ℝ) * (1 + Real.log (2 * (Y : ℝ))) := by
              field_simp [hq0.ne']; ring
        _ ≤ 4 * (Y : ℝ) ^ (1 - η) + 5 * (Y : ℝ) ^ (1 - η) +
            2 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) +
            2 * ((Y : ℝ) ^ (1 - η) / 8) * (1 + Real.log (2 * (Y : ℝ))) := by
              have hP1m : (P : ℝ) ≤ (Y : ℝ) ^ (1 - η) := hPhi.trans hP_le_1mη
              have hM1m : (M : ℝ) ≤ (Y : ℝ) ^ (1 - η) := hM_le_58.trans h58_le_1mη
              have hLnn : 0 ≤ 1 + Real.log (2 * (Y : ℝ)) := by linarith only [hlog2Y_nn]
              nlinarith only [hPM_q, hP1m, hM1m, hq_hi, hLnn]
        _ ≤ 20 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
              have hY1m : 0 ≤ (Y : ℝ) ^ (1 - η) := Real.rpow_nonneg hY0.le _
              nlinarith only [hY1m, hlog2Y_nn]
    · -- Case B: 1 <= q <= Q, so α outside majorUnion Q R implies R <= |β|
      push Not at hqQ
      have hMβ_small : (M : ℝ) * |β| < 1 / (4 * (q : ℝ)) := by
        calc
          (M : ℝ) * |β| ≤ (Y : ℝ) ^ (5 / 8 : ℝ) * (16 * (Y : ℝ) ^ η / ((q : ℝ) * (Y : ℝ))) :=
            mul_le_mul hM_le_58 hβ_Y (abs_nonneg _) (by positivity)
          _ = 16 * (Y : ℝ) ^ (η + 5 / 8) / ((q : ℝ) * (Y : ℝ)) := by
                rw [Real.rpow_add hY0]; ring
          _ < 1 / (4 * (q : ℝ)) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                nlinarith only [h64_lt, hq0]
      have hβ_lo_R : R ≤ |β| := by
        have hβ_lt_4q : |β| < 1 / (4 * (q : ℝ)) := by
          have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          nlinarith only [hMβ_small, hM1R, abs_nonneg β]
        have hR_lt_4Q : R < 1 / (4 * (Q : ℝ)) := by
          dsimp only [R]
          rw [div_lt_div_iff₀ hY0 (by positivity)]
          have h1 : 4 * (Y : ℝ) ^ η * (Q : ℝ) ≤ 4 * (Y : ℝ) ^ (2 * η) := by
            have h2 : (Y : ℝ) ^ η * (Y : ℝ) ^ η = (Y : ℝ) ^ (2 * η) := by
              rw [← Real.rpow_add hY0]; congr 1; ring
            nlinarith only [hQR, h2, Real.rpow_nonneg hY0.le η]
          have h3 : 4 * (Y : ℝ) ^ (2 * η) < (Y : ℝ) := by
            have h4 : (Y : ℝ) ^ (2 * η) ≤ (Y : ℝ) ^ (η + 5 / 8) :=
              Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
            linarith
          linarith
        have hα_Icc := hα.1
        have hα_not := hα.2
        have ha_nonneg : 0 ≤ a := by
          by_contra hneg
          have ha_le : a ≤ -1 := by omega
          have haR : (a : ℝ) ≤ -1 := by exact_mod_cast ha_le
          have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
          have h1 : (a : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
            rw [div_le_iff₀ hq0]; field_simp [hq0.ne']; linarith
          have h2 : α ≤ (a : ℝ) / (q : ℝ) + |β| := by
            have := (abs_le.mp (le_refl |β|)).2; dsimp only [β] at this; linarith
          have h3 : 1 / (Q : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq0 hqQ_R
          have h4Q : 1 / (4 * (Q : ℝ)) = (1 / 4 : ℝ) * (1 / (Q : ℝ)) := by ring
          have h4q : 1 / (4 * (q : ℝ)) = (1 / 4 : ℝ) * (1 / (q : ℝ)) := by ring
          have hqinv : 0 < 1 / (q : ℝ) := by positivity
          linarith only [hα_Icc.1, hR_lt_4Q, hβ_lt_4q, h1, h2, h3, h4Q, h4q, hqinv]
        have ha_le_q : a ≤ (q : ℤ) := by
          by_contra hbig
          have ha_ge : (q : ℤ) + 1 ≤ a := by omega
          have haR : (q : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha_ge
          have h1 : 1 + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
            rw [le_div_iff₀ hq0]; field_simp [hq0.ne']; linarith
          have h2 : (a : ℝ) / (q : ℝ) - |β| ≤ α := by
            have := (abs_le.mp (le_refl |β|)).1; dsimp only [β] at this; linarith
          have hR0 : 0 < R := by dsimp only [R]; positivity
          have h4q : 1 / (4 * (q : ℝ)) = (1 / 4 : ℝ) * (1 / (q : ℝ)) := by ring
          have hqinv : 0 < 1 / (q : ℝ) := by positivity
          linarith only [hα_Icc.2, hβ_lt_4q, h1, h2, hR0, h4q, hqinv]
        by_cases ha_eq_q : a = (q : ℤ)
        · have hdiv1 : (a : ℝ) / (q : ℝ) = 1 := by
            rw [ha_eq_q, Int.cast_natCast, div_self hq0.ne']
          have hβ_eq : β = α - 1 := by dsimp only [β]; rw [hdiv1]
          rw [hβ_eq, abs_of_nonpos (by linarith [hα_Icc.2, show (0 : ℝ) < R by dsimp only [R]; positivity])]
          linarith [hα_Icc.2]
        · have ha_lt_q : a < (q : ℤ) := lt_of_le_of_ne ha_le_q ha_eq_q
          let aN : ℕ := a.toNat
          have haN_cast : (aN : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
          have haN_lt : aN < q := by omega
          have haN_cop : q.Coprime aN := by
            have h1 : a.natAbs = aN := by omega
            have h2 := rRat.reduced
            dsimp only [a, q] at h1 ⊢
            rw [h1] at h2
            exact h2.symm
          have hmem_red : aN ∈ reducedNumerators q :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haN_lt, haN_cop⟩
          have hmem_Icc : q ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq1, hqQ⟩
          by_contra hltR
          push Not at hltR
          apply hα_not
          unfold majorUnion
          refine Set.mem_iUnion₂.mpr ⟨q, hmem_Icc, Set.mem_iUnion₂.mpr ⟨aN, hmem_red, ?_⟩⟩
          have haR : (aN : ℝ) = (a : ℝ) := by exact_mod_cast haN_cast
          unfold majorArc
          rw [haR]
          have habs := abs_le.mp hltR.le
          dsimp only [β] at habs
          exact ⟨by linarith, by linarith⟩
      -- Split Icc 1 M into multiples of q and non-multiples of q
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun h => q ∣ h)]
      -- Part B1: Multiples of q (h = q * k, 1 <= k <= M / q): NO wrap-around!
      have hB1 : (∑ h ∈ (Finset.Icc 1 M).filter (fun h => q ∣ h), invDist (P : ℝ) ((h : ℝ) * α)) ≤
          (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
        have hY1mη : (Y : ℝ) / (Y : ℝ) ^ η = (Y : ℝ) ^ (1 - η) := by
          nth_rewrite 1 [← Real.rpow_one (Y : ℝ)]
          rw [← Real.rpow_sub hY0]
        have hterm (h : ℕ) (hh : h ∈ (Finset.Icc 1 M).filter (fun h => q ∣ h)) :
            invDist (P : ℝ) ((h : ℝ) * α) ≤ ((Y : ℝ) ^ (1 - η) / 2) * (1 / ((h / q : ℕ) : ℝ)) := by
          obtain ⟨hIcc, ⟨k, hk_eq⟩⟩ := Finset.mem_filter.mp hh
          have hk_pos : 1 ≤ k := by
            have := (Finset.mem_Icc.mp hIcc).1; nlinarith
          have hdiv_eq : h / q = k := by rw [hk_eq, Nat.mul_div_cancel_left k (by omega)]
          rw [hdiv_eq]
          have hα_h : (h : ℝ) * α = ((k : ℤ) * a : ℤ) + (h : ℝ) * β := by
            rw [hk_eq]; dsimp only [β]; push_cast; field_simp [hq0.ne']; ring
          have hdist_eq : distToInt ((h : ℝ) * α) = (h : ℝ) * |β| := by
            rw [hα_h, add_comm, distToInt_add_int]
            have hle_half : |(h : ℝ) * β| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
              have hhM : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hIcc).2
              have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              have h1 : 1 / (4 * (q : ℝ)) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
              calc
                (h : ℝ) * |β| ≤ (M : ℝ) * |β| := mul_le_mul_of_nonneg_right hhM (abs_nonneg _)
                _ ≤ 1 / (4 * (q : ℝ)) := hMβ_small.le
                _ ≤ 1 / 2 := h1
            rw [distToInt_eq_abs_of_le_half hle_half, abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
          have hR0 : 0 < R := by dsimp only [R]; positivity
          have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          have hh0 : (0 : ℝ) < (h : ℝ) := by rw [hk_eq]; push_cast; positivity
          have hpos_d : 0 < distToInt ((h : ℝ) * α) := by
            rw [hdist_eq]; exact mul_pos hh0 (hR0.trans_le hβ_lo_R)
          refine (invDist_le_inv hpos_d).trans ?_
          rw [hdist_eq, hk_eq, Nat.cast_mul]
          have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          calc
            1 / (2 * ((q : ℝ) * (k : ℝ) * |β|))
                ≤ 1 / (2 * (1 * (k : ℝ) * R)) := by
                  apply one_div_le_one_div_of_le (by positivity)
                  have h1 : 1 * (k : ℝ) * R ≤ (q : ℝ) * (k : ℝ) * |β| := by
                    have h2 : (k : ℝ) * R ≤ (q : ℝ) * (k : ℝ) * R := by
                      simpa only [one_mul, mul_assoc] using
                        mul_le_mul_of_nonneg_right hq1R (mul_nonneg hk0.le hR0.le)
                    have h3 : (q : ℝ) * (k : ℝ) * R ≤ (q : ℝ) * (k : ℝ) * |β| :=
                      mul_le_mul_of_nonneg_left hβ_lo_R (by positivity)
                    linarith only [h2, h3]
                  linarith only [h1]
            _ = ((Y : ℝ) / (Y : ℝ) ^ η / 2) * (1 / (k : ℝ)) := by
                  dsimp only [R]; field_simp [hY0.ne', hk0.ne', (show (Y : ℝ) ^ η ≠ 0 by positivity)]
            _ = ((Y : ℝ) ^ (1 - η) / 2) * (1 / (k : ℝ)) := by rw [hY1mη]
        have hinj : Set.InjOn (fun h => h / q) (((Finset.Icc 1 M).filter (fun h => q ∣ h)) : Set ℕ) := by
          intro h₁ hh₁ h₂ hh₂ heq
          obtain ⟨_, ⟨k₁, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)
          obtain ⟨_, ⟨k₂, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)
          dsimp only at heq
          rw [Nat.mul_div_cancel_left k₁ (by omega), Nat.mul_div_cancel_left k₂ (by omega)] at heq
          rw [heq]
        have hsub : ((Finset.Icc 1 M).filter (fun h => q ∣ h)).image (fun h => h / q) ⊆ Finset.Icc 1 M := by
          intro k hk
          obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hIcc, ⟨m, hm_eq⟩⟩ := Finset.mem_filter.mp hh
          have h1 := (Finset.mem_Icc.mp hIcc).1
          have h2 := (Finset.mem_Icc.mp hIcc).2
          have hm1 : 1 ≤ m := by nlinarith
          have hdiv_eq : h / q = m := by rw [hm_eq, Nat.mul_div_cancel_left m (by omega)]
          exact Finset.mem_Icc.mpr ⟨by omega, (Nat.div_le_self h q).trans h2⟩
        have hlogM_le : Real.log (M : ℝ) ≤ Real.log (2 * (Y : ℝ)) := by
          have hMY : (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.div_le_self Y (3 * P)
          exact Real.log_le_log hM0 (by linarith only [hMY, hY0])
        calc
          (∑ h ∈ (Finset.Icc 1 M).filter (fun h => q ∣ h), invDist (P : ℝ) ((h : ℝ) * α))
              ≤ ∑ h ∈ (Finset.Icc 1 M).filter (fun h => q ∣ h), ((Y : ℝ) ^ (1 - η) / 2) * (1 / ((h / q : ℕ) : ℝ)) :=
                Finset.sum_le_sum hterm
          _ = ((Y : ℝ) ^ (1 - η) / 2) *
                ∑ k ∈ ((Finset.Icc 1 M).filter (fun h => q ∣ h)).image (fun h => h / q), (1 : ℝ) / (k : ℝ) := by
                rw [← Finset.mul_sum, Finset.sum_image hinj]
          _ ≤ ((Y : ℝ) ^ (1 - η) / 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)
          _ ≤ ((Y : ℝ) ^ (1 - η) / 2) * (1 + Real.log (M : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_inv_Icc_le hM1) (by positivity)
          _ ≤ (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
                have h1 : 0 ≤ (Y : ℝ) ^ (1 - η) := Real.rpow_nonneg hY0.le _
                nlinarith only [h1, hlogM_le, hlog2Y_nn]
      -- Part B2: Non-multiples of q (q ∤ h): since |h * β| < 1 / (4 * q), distToInt (h * α) >= (1/2) * distToInt (h * a / q)
      have hB2 : (∑ h ∈ (Finset.Icc 1 M).filter (fun h => ¬ q ∣ h), invDist (P : ℝ) ((h : ℝ) * α)) ≤
          4 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
        let K : ℕ := M / q + 1
        let Rnz := (Finset.range q).filter (fun r => r ≠ 0)
        have hsub : (Finset.Icc 1 M).filter (fun h => ¬ q ∣ h) ⊆
            ((Finset.range K) ×ˢ Rnz).image (fun kr => kr.1 * q + kr.2) := by
          intro h hh
          obtain ⟨hIcc, hnd⟩ := Finset.mem_filter.mp hh
          have hmod_ne : h.mod q ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
          refine Finset.mem_image.mpr ⟨(h / q, h.mod q), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.div_add_mod' h q⟩
          · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hIcc).2))
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt h (by omega)), hmod_ne⟩
        -- Bound each single term h in filter: distToInt (h * α) >= (1/2) * min(s, q - s) / q
        let _ : NeZero q := ⟨(Nat.zero_lt_one.trans_le hq1).ne'⟩
        obtain ⟨uZ, vZ, huvZ⟩ := hcopZ
        have huaZ : (uZ : ZMod q) * (a : ZMod q) = 1 := by
          have hcast := congrArg (Int.cast : ℤ → ZMod q) huvZ
          push_cast at hcast
          simpa only [ZMod.natCast_self, mul_zero, add_zero] using hcast
        have ha_cancel : ∀ x y : ZMod q, x * (a : ZMod q) = y * (a : ZMod q) → x = y := by
          intro x y h
          calc
            x = x * ((uZ : ZMod q) * (a : ZMod q)) := by rw [huaZ, mul_one]
            _ = (x * (a : ZMod q)) * (uZ : ZMod q) := by ring
            _ = (y * (a : ZMod q)) * (uZ : ZMod q) := by rw [h]
            _ = y * ((uZ : ZMod q) * (a : ZMod q)) := by ring
            _ = y := by rw [huaZ, mul_one]
        let sMap (r : ℕ) : ℕ := ((r : ZMod q) * (a : ZMod q)).val
        have hblock_nz (k : ℕ) :
            (∑ r ∈ Rnz, if k * q + r ≤ M then invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * α) else 0) ≤
              2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
          let g (s : ℕ) : ℝ := (q : ℝ) / min (s : ℝ) ((q : ℝ) - (s : ℝ))
          have hterm_nz (r : ℕ) (hr : r ∈ Rnz) :
              (if k * q + r ≤ M then invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * α) else 0) ≤ g (sMap r) := by
            have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
            have hr_ne := (Finset.mem_filter.mp hr).2
            have hs_lt : sMap r < q := ZMod.val_lt _
            have hs_ne : sMap r ≠ 0 := by
              intro h0
              have hz : (r : ZMod q) * (a : ZMod q) = 0 := by
                have := congrArg (fun n : ℕ => (n : ZMod q)) h0
                simpa only [sMap, ZMod.natCast_zmod_val, Nat.cast_zero] using this
              have hr0 : (r : ZMod q) = 0 := ha_cancel _ 0 (hz.trans (zero_mul _).symm)
              have hdvd := (ZMod.natCast_eq_zero_iff r q).mp hr0
              exact hr_ne (Nat.eq_zero_of_dvd_of_lt hdvd hr_lt)
            have hmin_ge1 : (1 : ℝ) ≤ min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) := by
              apply le_min
              · exact_mod_cast (show 1 ≤ sMap r by omega)
              · have : 1 + sMap r ≤ q := by omega
                have : 1 + (sMap r : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
                linarith
            split_ifs with hleM
            · have hmod_int : ∃ t : ℤ, ((r : ℤ) * a : ℤ) = (sMap r : ℤ) + (q : ℤ) * t := by
                have hcast : (r : ZMod q) * (a : ZMod q) = (sMap r : ZMod q) := by
                  dsimp only [sMap]; exact (ZMod.natCast_zmod_val _).symm
                have hsub0 : ((((r : ℤ) * a - (sMap r : ℤ)) : ℤ) : ZMod q) = 0 := by
                  push_cast; exact sub_eq_zero.mpr hcast
                obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub0
                exact ⟨t, by linarith⟩
              obtain ⟨t, ht⟩ := hmod_int
              have hshift : ((k * q + r : ℕ) : ℝ) * α =
                  (((k : ℤ) * a + t : ℤ) : ℝ) + ((sMap r : ℝ) / (q : ℝ) + ((k * q + r : ℕ) : ℝ) * β) := by
                have htR : (r : ℝ) * (a : ℝ) = (sMap r : ℝ) + (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
                dsimp only [β]; push_cast; field_simp [hq0.ne']; nlinarith only [htR, hq0]
              have hdist_eq : distToInt (((k * q + r : ℕ) : ℝ) * α) =
                  distToInt ((sMap r : ℝ) / (q : ℝ) + ((k * q + r : ℕ) : ℝ) * β) := by
                rw [hshift, add_comm, distToInt_add_int]
              have hdist_sq : distToInt ((sMap r : ℝ) / (q : ℝ)) =
                  min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (q : ℝ) := by
                by_cases hhalf : 2 * sMap r ≤ q
                · have hhalfR : 2 * (sMap r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhalf
                  have h1 : |(sMap r : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
                    rw [abs_of_nonneg (by positivity), div_le_iff₀ hq0]
                    linarith only [hhalfR]
                  rw [distToInt_eq_abs_of_le_half h1, abs_of_nonneg (by positivity),
                    min_eq_left (by linarith only [hhalfR])]
                · have h2 : (q : ℝ) < 2 * (sMap r : ℝ) := by exact_mod_cast (show q < 2 * sMap r by omega)
                  have h3 : (sMap r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hs_lt.le
                  have h1 : |((sMap r : ℝ) / (q : ℝ) - 1)| ≤ 1 / 2 := by
                    rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hq0]; exact h3), neg_sub,
                      show 1 - (sMap r : ℝ) / (q : ℝ) = ((q : ℝ) - (sMap r : ℝ)) / (q : ℝ) by field_simp [hq0.ne'],
                      div_le_iff₀ hq0]
                    linarith only [h2]
                  have hshift1 : distToInt ((sMap r : ℝ) / (q : ℝ)) = distToInt ((sMap r : ℝ) / (q : ℝ) - 1) := by
                    simpa only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] using
                      (distToInt_add_int ((sMap r : ℝ) / (q : ℝ)) (-1)).symm
                  rw [hshift1, distToInt_eq_abs_of_le_half h1]
                  rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hq0]; exact h3), neg_sub,
                    show 1 - (sMap r : ℝ) / (q : ℝ) = ((q : ℝ) - (sMap r : ℝ)) / (q : ℝ) by field_simp [hq0.ne'],
                    min_eq_right (by linarith only [h2])]
              have herr : |((k * q + r : ℕ) : ℝ) * β| ≤ 1 / (4 * (q : ℝ)) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                have : ((k * q + r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hleM
                exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans hMβ_small.le
              have hdist_lo : (min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ))) / (2 * (q : ℝ)) ≤
                  distToInt (((k * q + r : ℕ) : ℝ) * α) := by
                rw [hdist_eq]
                have hsub := distToInt_sub_le_add ((sMap r : ℝ) / (q : ℝ)) (((k * q + r : ℕ) : ℝ) * β)
                rw [hdist_sq] at hsub
                have h1 : 1 / (4 * (q : ℝ)) ≤ min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (2 * (q : ℝ)) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith only [hmin_ge1, hq0]
                have h2 : min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (q : ℝ) =
                    2 * (min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (2 * (q : ℝ))) := by ring
                linarith only [hsub, herr, h1, h2]
              have hpos_lo : 0 < min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (2 * (q : ℝ)) :=
                div_pos (by linarith only [hmin_ge1]) (by positivity)
              refine (invDist_le_inv (hpos_lo.trans_le hdist_lo)).trans ?_
              dsimp only [g]
              have heq2 : (q : ℝ) / min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) =
                  1 / (2 * (min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) / (2 * (q : ℝ)))) := by
                field_simp [hq0.ne', (show min (sMap r : ℝ) ((q : ℝ) - (sMap r : ℝ)) ≠ 0 by linarith only [hmin_ge1])]
              rw [heq2]
              exact one_div_le_one_div_of_le (mul_pos two_pos hpos_lo) (by linarith only [hdist_lo])
            · dsimp only [g]; exact div_nonneg hq0.le (by linarith only [hmin_ge1])
          have hsMap_inj : Set.InjOn sMap (Rnz : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
            have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
            have hval : (r₁ : ZMod q) * (a : ZMod q) = (r₂ : ZMod q) * (a : ZMod q) := by
              have := congrArg (fun n : ℕ => (n : ZMod q)) heq
              simpa only [sMap, ZMod.natCast_zmod_val] using this
            have hreq := ha_cancel _ _ hval
            rw [← ZMod.val_natCast_of_lt h1, ← ZMod.val_natCast_of_lt h2, hreq]
          have hsMap_sub : Rnz.image sMap ⊆ Finset.Ico 1 q := by
            intro s hs
            obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
            have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
            have hr_ne := (Finset.mem_filter.mp hr).2
            have hs_ne : sMap r ≠ 0 := by
              intro h0
              have hz : (r : ZMod q) * (a : ZMod q) = 0 := by
                have := congrArg (fun n : ℕ => (n : ZMod q)) h0
                simpa only [sMap, ZMod.natCast_zmod_val, Nat.cast_zero] using this
              have hr0 : (r : ZMod q) = 0 := ha_cancel _ 0 (hz.trans (zero_mul _).symm)
              exact hr_ne (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff r q).mp hr0) hr_lt)
            exact Finset.mem_Ico.mpr ⟨by omega, ZMod.val_lt _⟩
          have hg_nn : ∀ s ∈ Finset.Ico 1 q, 0 ≤ g s := by
            intro s hs
            have h1 := (Finset.mem_Ico.mp hs).1
            have h2 := (Finset.mem_Ico.mp hs).2
            dsimp only [g]
            have : (1 : ℝ) ≤ min (s : ℝ) ((q : ℝ) - (s : ℝ)) := by
              apply le_min
              · exact_mod_cast h1
              · have : 1 + s ≤ q := by omega
                have : 1 + (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
                linarith
            exact div_nonneg hq0.le (by linarith)
          have hIco_sum : (∑ s ∈ Finset.Ico 1 q, g s) ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 q) (fun s => 2 * s ≤ q)]
            have hA : (∑ s ∈ (Finset.Ico 1 q).filter (fun s => 2 * s ≤ q), g s) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
              have hte (s : ℕ) (hs : s ∈ (Finset.Ico 1 q).filter (fun s => 2 * s ≤ q)) :
                  g s = (q : ℝ) * (1 / (s : ℝ)) := by
                have h2 : 2 * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
                dsimp only [g]
                rw [min_eq_left (by linarith only [h2])]
                ring
              have hsubA : (Finset.Ico 1 q).filter (fun s => 2 * s ≤ q) ⊆ Finset.Icc 1 q := by
                intro s hs; have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
                exact Finset.mem_Icc.mpr ⟨hm.1, hm.2.le⟩
              calc
                _ = (q : ℝ) * ∑ s ∈ (Finset.Ico 1 q).filter (fun s => 2 * s ≤ q), (1 : ℝ) / (s : ℝ) := by
                      rw [Finset.sum_congr rfl hte, ← Finset.mul_sum]
                _ ≤ (q : ℝ) * ∑ s ∈ Finset.Icc 1 q, (1 : ℝ) / (s : ℝ) :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsubA (fun _ _ _ => by positivity)) hq0.le
                _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le hq1) hq0.le
            have hB : (∑ s ∈ (Finset.Ico 1 q).filter (fun s => ¬ 2 * s ≤ q), g s) ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := by
              let S2 := (Finset.Ico 1 q).filter (fun s => ¬ 2 * s ≤ q)
              have hte (s : ℕ) (hs : s ∈ S2) : g s = (q : ℝ) * (1 / ((q - s : ℕ) : ℝ)) := by
                have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
                have h2 := (Finset.mem_filter.mp hs).2
                have h2R : (q : ℝ) < 2 * (s : ℝ) := by exact_mod_cast (show q < 2 * s by omega)
                dsimp only [g]
                rw [min_eq_right (by linarith only [h2R]), Nat.cast_sub h1.2.le]
                ring
              have hinj2 : Set.InjOn (fun s => q - s) (S2 : Set ℕ) := by
                intro x hx y hy h
                have hx1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).2
                have hy1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).2
                dsimp only at h
                omega
              have hsub2 : S2.image (fun s => q - s) ⊆ Finset.Icc 1 q := by
                intro j hj
                obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
                have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              calc
                _ = (q : ℝ) * ∑ j ∈ S2.image (fun s => q - s), (1 : ℝ) / (j : ℝ) := by
                      rw [Finset.sum_congr rfl hte, ← Finset.mul_sum, Finset.sum_image hinj2]
                _ ≤ (q : ℝ) * ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)) hq0.le
                _ ≤ (q : ℝ) * (1 + Real.log (q : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le hq1) hq0.le
            linarith only [hA, hB]
          calc
            _ ≤ ∑ r ∈ Rnz, g (sMap r) := Finset.sum_le_sum hterm_nz
            _ = ∑ s ∈ Rnz.image sMap, g s := (Finset.sum_image hsMap_inj).symm
            _ ≤ ∑ s ∈ Finset.Ico 1 q, g s := Finset.sum_le_sum_of_subset_of_nonneg hsMap_sub (fun s hs _ => hg_nn s hs)
            _ ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := hIco_sum
        have hinj_kr : Set.InjOn (fun kr : ℕ × ℕ => kr.1 * q + kr.2)
            (((Finset.range K) ×ˢ Rnz : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          rintro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
          have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2).1
          have hr2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2).1
          dsimp only at heq
          have hqeq : k₁ = k₂ := by
            have hd1 : (k₁ * q + r₁) / q = k₁ := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr1, add_zero]
            have hd2 : (k₂ * q + r₂) / q = k₂ := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr2, add_zero]
            rw [← hd1, ← hd2, heq]
          subst hqeq
          exact Prod.ext rfl (by omega)
        have hK_le : (K : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
          dsimp only [K]; push_cast
          have : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := Nat.cast_div_le
          linarith
        have hsum_le_blk : (∑ h ∈ (Finset.Icc 1 M).filter (fun h => ¬ q ∣ h), invDist (P : ℝ) ((h : ℝ) * α)) ≤
            ∑ k ∈ Finset.range K, ∑ r ∈ Rnz,
              if k * q + r ≤ M then invDist (P : ℝ) (((k * q + r : ℕ) : ℝ) * α) else 0 := by
          have h1 : (∑ h ∈ (Finset.Icc 1 M).filter (fun h => ¬ q ∣ h), invDist (P : ℝ) ((h : ℝ) * α)) =
              ∑ h ∈ (Finset.Icc 1 M).filter (fun h => ¬ q ∣ h),
                if h ≤ M then invDist (P : ℝ) ((h : ℝ) * α) else 0 :=
            Finset.sum_congr rfl (fun h hh => by rw [ite_eq_left (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2])
          rw [h1]
          calc
            _ ≤ ∑ h ∈ ((Finset.range K) ×ˢ Rnz).image (fun kr => kr.1 * q + kr.2),
                  if h ≤ M then invDist (P : ℝ) ((h : ℝ) * α) else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => by
                  split_ifs
                  · exact invDist_nonneg hP0.le _
                  · exact le_rfl)
            _ = ∑ kr ∈ (Finset.range K) ×ˢ Rnz,
                  if kr.1 * q + kr.2 ≤ M then invDist (P : ℝ) (((kr.1 * q + kr.2 : ℕ) : ℝ) * α) else 0 :=
                Finset.sum_image hinj_kr
            _ = _ := Finset.sum_product _ _ _
        have hq_le_1mη : (q : ℝ) ≤ (Y : ℝ) ^ (1 - η) := by
          have h1 : (q : ℝ) ≤ (Y : ℝ) ^ η := (Nat.cast_le.mpr hqQ).trans hQR
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hη, hη_sm]))
        have hM_le_1mη : (M : ℝ) ≤ (Y : ℝ) ^ (1 - η) := hM_le_58.trans h58_le_1mη
        calc
          _ ≤ ∑ _k ∈ Finset.range K, (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) :=
                hsum_le_blk.trans (Finset.sum_le_sum (fun k _ => hblock_nz k))
          _ = (K : ℝ) * (2 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
          _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (2 * (q : ℝ) * (1 + Real.log (2 * (Y : ℝ)))) := by
                have hlgq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))
                have hnn : 0 ≤ 2 * (q : ℝ) * (1 + Real.log (q : ℝ)) := by nlinarith only [hq0, hlgq]
                apply mul_le_mul hK_le (by gcongr) hnn (by positivity)
          _ = 2 * ((M : ℝ) + (q : ℝ)) * (1 + Real.log (2 * (Y : ℝ))) := by field_simp [hq0.ne']
          _ ≤ 4 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) := by
                have hLnn : 0 ≤ 1 + Real.log (2 * (Y : ℝ)) := by linarith only [hlog2Y_nn]
                nlinarith only [hq_le_1mη, hM_le_1mη, hLnn]
      have hY1m_nn : 0 ≤ (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) :=
        mul_nonneg (Real.rpow_nonneg hY0.le _) (by linarith only [hlog2Y_nn])
      linarith only [hB1, hB2, hY1m_nn]
  -- Plug hsum_invDist into shellSum_sq_le_invDist
  have hL_le : 1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ)) ≤ 1 + Real.log (2 * (Y : ℝ)) := by
    have hPM_sum : 2 * (P : ℝ) + 2 * (M : ℝ) ≤ 2 * (Y : ℝ) := by
      have h1 : (P : ℝ) ≤ (Y : ℝ) / 2 := by
        have h716 : (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) / 2 := by
          have h2le : (2 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) := by
            have hle := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hη, hη_sm] : η ≤ 9 / 16)
            linarith only [hYη4, hle]
          have hmul : 2 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
          rw [← Real.rpow_add hY0, show (9 / 16 : ℝ) + 7 / 16 = 1 by norm_num, Real.rpow_one] at hmul
          linarith only [hmul]
        linarith only [hPhi, h716]
      have h2 : (M : ℝ) ≤ (Y : ℝ) / 2 := by
        have hnat : 2 * M ≤ Y := by
          dsimp only [M]
          have hdiv := Nat.div_mul_le_self Y (3 * P)
          have : 2 ≤ 3 * P := by omega
          calc
            2 * (Y / (3 * P)) ≤ (3 * P) * (Y / (3 * P)) := Nat.mul_le_mul_right _ this
            _ = (Y / (3 * P)) * (3 * P) := mul_comm _ _
            _ ≤ Y := hdiv
        have hR : 2 * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      linarith only [h1, h2]
    have hlog := Real.log_le_log (by positivity) hPM_sum
    linarith only [hlog]
  have hcs_bound := shellSum_sq_le_invDist hP2 hM2 α
  have hP1m : (P : ℝ) ≤ (Y : ℝ) ^ (1 - η) := hPhi.trans hP_le_1mη
  have hlog_ge1 : 1 ≤ 1 + Real.log (2 * (Y : ℝ)) := by
    have := Real.log_nonneg (by linarith only [hY1] : (1 : ℝ) ≤ 2 * (Y : ℝ))
    linarith only [this]
  have hY2mη : (Y : ℝ) * (Y : ℝ) ^ (1 - η) = (Y : ℝ) ^ (2 - η) := by
    nth_rewrite 1 [← Real.rpow_one (Y : ℝ)]
    rw [← Real.rpow_add hY0]
    congr 1; ring
  calc
    ‖shellSum P M α‖ ^ 2
        ≤ 4 * (P : ℝ) * (M : ℝ) * (1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ))) ^ 3 *
            ((P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α)) := hcs_bound
    _ ≤ 4 * ((Y : ℝ) / 3) * (1 + Real.log (2 * (Y : ℝ))) ^ 3 *
          ((Y : ℝ) ^ (1 - η) + 2 * (20 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))))) := by
          have h1 : 4 * (P : ℝ) * (M : ℝ) ≤ 4 * ((Y : ℝ) / 3) := by linarith only [hPM_hi]
          have h2 : 0 ≤ 1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ)) := by
            have h1le : (1 : ℝ) ≤ 2 * (P : ℝ) + 2 * (M : ℝ) := by
              have : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
              linarith only [this, hM0]
            linarith only [Real.log_nonneg h1le]
          have h3 : (1 + Real.log (2 * (P : ℝ) + 2 * (M : ℝ))) ^ 3 ≤ (1 + Real.log (2 * (Y : ℝ))) ^ 3 :=
            pow_le_pow_left₀ h2 hL_le 3
          have h4 : (P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) ≤
              (Y : ℝ) ^ (1 - η) + 2 * (20 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ)))) := by
            linarith only [hP1m, hsum_invDist]
          have h5 : 0 ≤ (P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) := by
            have hsn : 0 ≤ ∑ h ∈ Finset.Icc 1 M, invDist (P : ℝ) ((h : ℝ) * α) :=
              Finset.sum_nonneg (fun h _ => invDist_nonneg hP0.le ((h : ℝ) * α))
            linarith only [hP0, hsn]
          exact mul_le_mul (mul_le_mul h1 h3 (by positivity) (by positivity)) h4 h5 (by positivity)
    _ ≤ 4 * ((Y : ℝ) / 3) * (1 + Real.log (2 * (Y : ℝ))) ^ 3 *
          (41 * (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ)))) := by
          have hmul1 : (Y : ℝ) ^ (1 - η) ≤ (Y : ℝ) ^ (1 - η) * (1 + Real.log (2 * (Y : ℝ))) :=
            le_mul_of_one_le_right (Real.rpow_nonneg hY0.le _) hlog_ge1
          have hfac_nn : 0 ≤ 4 * ((Y : ℝ) / 3) * (1 + Real.log (2 * (Y : ℝ))) ^ 3 := by positivity
          exact mul_le_mul_of_nonneg_left (by linarith only [hmul1]) hfac_nn
    _ = (164 / 3 : ℝ) * ((Y : ℝ) * (Y : ℝ) ^ (1 - η)) * (1 + Real.log (2 * (Y : ℝ))) ^ 4 := by ring
    _ ≤ 400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4 := by
          rw [hY2mη]
          have hnn : 0 ≤ (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4 := by positivity
          linarith only [hnn]

/-- Orthogonality of wave (k * α) on any unit interval [a, a + 1]. -/
theorem integral_wave_int_Icc (a : ℝ) (k : ℤ) :
    (∫ α in Set.Icc a (a + 1), wave ((k : ℝ) * α)) = if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, ite_true]
    have hw0 : wave 0 = 1 := by unfold wave; simp
    simp [hw0]
  · rw [ite_eq_right hk]
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun α => wave ((k : ℝ) * α) / c
    have hderiv : ∀ α ∈ Set.uIcc a (a + 1), HasDerivAt F (wave ((k : ℝ) * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => (((2 * Real.pi * ((k : ℝ) * x) : ℝ) : ℂ) * I)) c α := by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * c) c α := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
            (Complex.ofRealCLM.hasDerivAt (x := α)).mul_const c
        refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [c]; push_cast; ring
      have hexp := h1.cexp
      have hdiv := hexp.div_const c
      refine hdiv.congr_deriv ?_
      change wave ((k : ℝ) * α) * c / c = wave ((k : ℝ) * α)
      exact mul_div_cancel_right₀ _ hc
    have hcont : Continuous (fun α : ℝ => wave ((k : ℝ) * α)) := by unfold wave; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have hper : wave ((k : ℝ) * (a + 1)) = wave ((k : ℝ) * a) := by
      rw [mul_add, mul_one, wave_add, wave_int, mul_one]
    rw [hper, sub_self]

/-- Bessel's inequality on [a, a + 1] for any L^2 function g. -/
theorem bessel_Icc (a : ℝ) {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc a (a + 1)))
    (hg2 : IntegrableOn (fun α => ‖g α‖ ^ 2) (Set.Icc a (a + 1))) (T : Finset ℕ) :
    (∑ n ∈ T, ‖∫ α in Set.Icc a (a + 1), g α * wave (-(n : ℝ) * α)‖ ^ 2) ≤
      ∫ α in Set.Icc a (a + 1), ‖g α‖ ^ 2 := by
  let S := Set.Icc a (a + 1)
  let c (n : ℕ) : ℂ := ∫ α in S, g α * wave (-(n : ℝ) * α)
  let P (α : ℝ) : ℂ := ∑ n ∈ T, c n * wave ((n : ℝ) * α)
  have hP_cont : Continuous P :=
    continuous_finset_sum_complex T _ (fun n _ => continuous_const.mul (by unfold wave; fun_prop))
  have hP_int : IntegrableOn P S := hP_cont.integrableOn_Icc
  have hP2_int : IntegrableOn (fun α => ‖P α‖ ^ 2) S := (hP_cont.norm.pow 2).integrableOn_Icc
  have hconj_w (n : ℕ) (α : ℝ) : starRingEnd ℂ (wave ((n : ℝ) * α)) = wave (-(n : ℝ) * α) := by
    unfold wave; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hcross_int : IntegrableOn (fun α => (g α * starRingEnd ℂ (P α)).re) S := by
    have hbd : ∃ B : ℝ, ∀ α ∈ S, ‖P α‖ ≤ B := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
      exact ⟨max B 0, fun α hα => (hB α hα).trans (le_max_left _ _)⟩
    obtain ⟨B, hB⟩ := hbd
    have hprod : IntegrableOn (fun α => g α * starRingEnd ℂ (P α)) S := by
      refine (hg.norm.const_mul (max B 0)).mono'
        (hg.aestronglyMeasurable.mul (Complex.continuous_conj.comp hP_cont).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hB α hα).trans (le_max_left _ _)) (norm_nonneg (g α))
    exact hprod.re
  have hnonneg : 0 ≤ ∫ α in S, ‖g α - P α‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun _ _ => sq_nonneg _)
  have hexp_pt (α : ℝ) : ‖g α - P α‖ ^ 2 =
      ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (P α)).re + ‖P α‖ ^ 2 := by
    have h1 : ((‖g α - P α‖ ^ 2 : ℝ) : ℂ) = (g α - P α) * starRingEnd ℂ (g α - P α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : ((‖g α‖ ^ 2 : ℝ) : ℂ) = g α * starRingEnd ℂ (g α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h3 : ((‖P α‖ ^ 2 : ℝ) : ℂ) = P α * starRingEnd ℂ (P α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h4 : (g α - P α) * starRingEnd ℂ (g α - P α) =
        g α * starRingEnd ℂ (g α) - (g α * starRingEnd ℂ (P α) + starRingEnd ℂ (g α * starRingEnd ℂ (P α))) +
          P α * starRingEnd ℂ (P α) := by
      simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    have hre := congrArg Complex.re (h1.trans h4)
    rw [Complex.ofReal_re, Complex.add_re, Complex.sub_re, ← h2, ← h3, Complex.ofReal_re, Complex.ofReal_re,
      Complex.add_re, Complex.conj_re] at hre
    linarith
  have hcross_val : (∫ α in S, (g α * starRingEnd ℂ (P α)).re) = ∑ n ∈ T, ‖c n‖ ^ 2 := by
    have hsum_int : (∫ α in S, g α * starRingEnd ℂ (P α)) = ∑ n ∈ T, starRingEnd ℂ (c n) * c n := by
      have hterm_int (n : ℕ) : IntegrableOn (fun α => starRingEnd ℂ (c n) * (g α * wave (-(n : ℝ) * α))) S := by
        have hg_w : IntegrableOn (fun α => g α * wave (-(n : ℝ) * α)) S := by
          refine hg.norm.mono'
            (hg.aestronglyMeasurable.mul (by unfold wave; fun_prop : Continuous (fun α => wave (-(n : ℝ) * α))).aestronglyMeasurable) ?_
          filter_upwards with α
          rw [norm_mul, norm_wave, mul_one]
        exact hg_w.const_mul _
      have hrew (α : ℝ) : g α * starRingEnd ℂ (P α) =
          ∑ n ∈ T, starRingEnd ℂ (c n) * (g α * wave (-(n : ℝ) * α)) := by
        dsimp only [P]
        rw [map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [map_mul, hconj_w]
        ring
      simp_rw [hrew]
      have hint_sum (s : Finset ℕ) :
          (∫ α in S, ∑ n ∈ s, starRingEnd ℂ (c n) * (g α * wave (-(n : ℝ) * α))) =
          ∑ n ∈ s, ∫ α in S, starRingEnd ℂ (c n) * (g α * wave (-(n : ℝ) * α)) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert m t hm ih =>
          simp_rw [Finset.sum_insert hm]
          have ht_int : IntegrableOn (fun α => ∑ n ∈ t, starRingEnd ℂ (c n) * (g α * wave (-(n : ℝ) * α))) S := by
            clear hm ih
            induction t using Finset.induction_on with
            | empty => simp
            | insert k u hk ihu =>
              simp_rw [Finset.sum_insert hk]
              exact (hterm_int k).add ihu
          rw [integral_add (hterm_int m) ht_int, ih]
      rw [hint_sum T]
      apply Finset.sum_congr rfl
      intro n _
      rw [integral_const_mul]
    have hre := congrArg Complex.re hsum_int
    have hcomm_re : (∫ α in S, g α * starRingEnd ℂ (P α)).re = ∫ α in S, (g α * starRingEnd ℂ (P α)).re := by
      have hprod : IntegrableOn (fun α => g α * starRingEnd ℂ (P α)) S := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont.continuousOn
        refine (hg.norm.const_mul (max B 0)).mono'
          (hg.aestronglyMeasurable.mul (Complex.continuous_conj.comp hP_cont).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
        rw [norm_mul, RCLike.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB α hα).trans (le_max_left _ _)) (norm_nonneg (g α))
      exact (integral_re hprod).symm
    rw [← hcomm_re, hre, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hP2_val : (∫ α in S, ‖P α‖ ^ 2) = ∑ n ∈ T, ‖c n‖ ^ 2 := by
    have hrew (α : ℝ) : ((‖P α‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ T, ∑ n₂ ∈ T, (c n₁ * starRingEnd ℂ (c n₂)) * wave ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
      have hsq : ((‖P α‖ ^ 2 : ℝ) : ℂ) = P α * starRingEnd ℂ (P α) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      dsimp only [P]
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n₁ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n₂ _
      rw [map_mul, hconj_w]
      have hw : wave ((n₁ : ℝ) * α) * wave (-(n₂ : ℝ) * α) =
          wave ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α) := by
        rw [← wave_add]; congr 1; push_cast; ring
      calc
        c n₁ * wave ((n₁ : ℝ) * α) * (starRingEnd ℂ (c n₂) * wave (-(n₂ : ℝ) * α))
            = (c n₁ * starRingEnd ℂ (c n₂)) * (wave ((n₁ : ℝ) * α) * wave (-(n₂ : ℝ) * α)) := by ring
        _ = _ := by rw [hw]
    have hintC : (∫ α in S, ((‖P α‖ ^ 2 : ℝ) : ℂ)) = ∑ n ∈ T, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hrew]
      let termB (n₁ n₂ : ℕ) (α : ℝ) : ℂ :=
        (c n₁ * starRingEnd ℂ (c n₂)) * wave ((((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ) * α)
      have hcont_t (n₁ n₂ : ℕ) : Continuous (termB n₁ n₂) :=
        continuous_const.mul (by unfold wave; fun_prop)
      change (∫ α in Set.Icc a (a + 1), ∑ n₁ ∈ T, ∑ n₂ ∈ T, termB n₁ n₂ α) = _
      rw [setIntegral_Icc_finset_sum_complex T a (a + 1)
        (fun n₁ α => ∑ n₂ ∈ T, termB n₁ n₂ α)
        (fun n₁ _ => continuous_finset_sum_complex T (termB n₁) (fun n₂ _ => hcont_t n₁ n₂))]
      apply Finset.sum_congr rfl
      intro n₁ hn₁
      rw [setIntegral_Icc_finset_sum_complex T a (a + 1) (termB n₁) (fun n₂ _ => hcont_t n₁ n₂)]
      have hinner (n₂ : ℕ) : (∫ α in Set.Icc a (a + 1), termB n₁ n₂ α) =
          if n₂ = n₁ then ((‖c n₁‖ ^ 2 : ℝ) : ℂ) else 0 := by
        dsimp only [termB]
        rw [integral_const_mul, integral_wave_int_Icc]
        by_cases h12 : n₂ = n₁
        · subst h12
          simp only [sub_self, ite_true, mul_one]
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · have hne : (n₁ : ℤ) - (n₂ : ℤ) ≠ 0 := by omega
          simp [hne, h12]
      simp_rw [hinner]
      simp [hn₁]
    have hre := congrArg Complex.re hintC
    rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  have hsplit : (∫ α in S, ‖g α - P α‖ ^ 2) =
      (∫ α in S, ‖g α‖ ^ 2) - 2 * (∫ α in S, (g α * starRingEnd ℂ (P α)).re) + ∫ α in S, ‖P α‖ ^ 2 := by
    simp_rw [hexp_pt]
    have hsub_int : IntegrableOn (fun α => ‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (P α)).re) S :=
      hg2.sub (hcross_int.const_mul 2)
    have h2_int : IntegrableOn (fun α => 2 * (g α * starRingEnd ℂ (P α)).re) S :=
      hcross_int.const_mul 2
    rw [integral_add hsub_int hP2_int, integral_sub hg2 h2_int, integral_const_mul]
  rw [hsplit, hcross_val, hP2_val] at hnonneg
  linarith

private theorem semiprime_pair_inj {P M : ℕ} (hPM : 2 * P < M)
    {x y : ℕ × ℕ} (hx : x ∈ (P1Band P) ×ˢ (P2Band M)) (hy : y ∈ (P1Band P) ×ˢ (P2Band M))
    (heq : x.1 * x.2 = y.1 * y.2) : x = y := by
  rcases x with ⟨p₁, p₂⟩
  rcases y with ⟨q₁, q₂⟩
  dsimp only at heq
  have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hx).1
  have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hx).2
  have hq1 := Finset.mem_filter.mp (Finset.mem_product.mp hy).1
  have hq2 := Finset.mem_filter.mp (Finset.mem_product.mp hy).2
  have hp1_le : p₁ ≤ 2 * P := by have := (Finset.mem_Ioc.mp hp1.1).2; omega
  have hq2_gt : M < q₂ := (Finset.mem_Ioc.mp hq2.1).1
  have hdvd : p₁ ∣ q₁ * q₂ := ⟨p₂, heq.symm⟩
  rcases hp1.2.dvd_mul.mp hdvd with h | h
  · have he1 : p₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hp1.2 hq1.2).mp h
    subst he1
    have he2 : p₂ = q₂ := Nat.eq_of_mul_eq_mul_left hp1.2.pos heq
    exact Prod.ext rfl he2
  · have he1 : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp1.2 hq2.2).mp h
    omega

/-- L^2 Parseval bound for shellSum on [a, a + 1] whenever 2 * P < M. -/
theorem shellSum_L2_Icc {P M : ℕ} (hP : 2 ≤ P) (hM : 2 ≤ M) (hPM : 2 * P < M) (a : ℝ) :
    (∫ α in Set.Icc a (a + 1), ‖shellSum P M α‖ ^ 2) ≤
      16 * (P : ℝ) * (M : ℝ) * (Real.log (2 * (P : ℝ) + 2 * (M : ℝ))) ^ 2 := by
  let S := Set.Icc a (a + 1)
  let Pairs := (P1Band P) ×ˢ (P2Band M)
  let w (pq : ℕ × ℕ) : ℝ := scaledWeight (M : ℝ) (pq.2 : ℝ) * Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)
  have hshell_eq (α : ℝ) : shellSum P M α = ∑ pq ∈ Pairs, (w pq : ℂ) * wave (((pq.1 * pq.2 : ℕ) : ℝ) * α) := by
    unfold shellSum
    dsimp only [Pairs]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p₁ _
    apply Finset.sum_congr rfl
    intro p₂ _
    dsimp only [w]
    push_cast; ring
  have hparseval : (∫ α in S, ‖shellSum P M α‖ ^ 2) = ∑ pq ∈ Pairs, (w pq) ^ 2 := by
    have hexp (α : ℝ) : ((‖shellSum P M α‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ Pairs, ∑ y ∈ Pairs,
          ((w x * w y : ℝ) : ℂ) * wave ((((x.1 * x.2 : ℕ) : ℤ) - ((y.1 * y.2 : ℕ) : ℤ) : ℤ) * α) := by
      have hsq : ((‖shellSum P M α‖ ^ 2 : ℝ) : ℂ) = shellSum P M α * starRingEnd ℂ (shellSum P M α) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hshell_eq, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [map_mul, Complex.conj_ofReal]
      have hcw : starRingEnd ℂ (wave (((y.1 * y.2 : ℕ) : ℝ) * α)) = wave (-(((y.1 * y.2 : ℕ) : ℝ) * α)) := by
        unfold wave; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hcw]
      have hw : wave (((x.1 * x.2 : ℕ) : ℝ) * α) * wave (-(((y.1 * y.2 : ℕ) : ℝ) * α)) =
          wave ((((x.1 * x.2 : ℕ) : ℤ) - ((y.1 * y.2 : ℕ) : ℤ) : ℤ) * α) := by
        rw [← wave_add]; congr 1; push_cast; ring
      calc
        (w x : ℂ) * wave (((x.1 * x.2 : ℕ) : ℝ) * α) * ((w y : ℂ) * wave (-(((y.1 * y.2 : ℕ) : ℝ) * α)))
            = ((w x * w y : ℝ) : ℂ) * (wave (((x.1 * x.2 : ℕ) : ℝ) * α) * wave (-(((y.1 * y.2 : ℕ) : ℝ) * α))) := by
              push_cast; ring
        _ = _ := by rw [hw]
    have hintC : (∫ α in S, ((‖shellSum P M α‖ ^ 2 : ℝ) : ℂ)) = ∑ x ∈ Pairs, ((w x ^ 2 : ℝ) : ℂ) := by
      simp_rw [hexp]
      let termL (x y : ℕ × ℕ) (α : ℝ) : ℂ :=
        ((w x * w y : ℝ) : ℂ) * wave ((((x.1 * x.2 : ℕ) : ℤ) - ((y.1 * y.2 : ℕ) : ℤ) : ℤ) * α)
      have hcont_t (x y : ℕ × ℕ) : Continuous (termL x y) :=
        continuous_const.mul (by unfold wave; fun_prop)
      change (∫ α in Set.Icc a (a + 1), ∑ x ∈ Pairs, ∑ y ∈ Pairs, termL x y α) = _
      rw [setIntegral_Icc_finset_sum_complex Pairs a (a + 1)
        (fun x α => ∑ y ∈ Pairs, termL x y α)
        (fun x _ => continuous_finset_sum_complex Pairs (termL x) (fun y _ => hcont_t x y))]
      apply Finset.sum_congr rfl
      intro x hx
      rw [setIntegral_Icc_finset_sum_complex Pairs a (a + 1) (termL x) (fun y _ => hcont_t x y)]
      have hinner (y : ℕ × ℕ) (hy : y ∈ Pairs) :
          (∫ α in Set.Icc a (a + 1), termL x y α) =
          if y = x then ((w x ^ 2 : ℝ) : ℂ) else 0 := by
        dsimp only [termL]
        rw [integral_const_mul, integral_wave_int_Icc]
        by_cases hyx : y = x
        · subst hyx
          simp only [sub_self, ite_true, mul_one, sq]
        · have hne_prod : x.1 * x.2 ≠ y.1 * y.2 := fun h => hyx ((semiprime_pair_inj hPM hx hy h).symm)
          have hneZ : ((x.1 * x.2 : ℕ) : ℤ) - ((y.1 * y.2 : ℕ) : ℤ) ≠ 0 := by omega
          rw [ite_eq_right hneZ, mul_zero, ite_eq_right hyx]
      rw [Finset.sum_congr rfl hinner]
      simp [hx]
    have hre := congrArg Complex.re hintC
    rw [integral_complex_ofReal, Complex.ofReal_re, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  rw [hparseval]
  let L := Real.log (2 * (P : ℝ) + 2 * (M : ℝ))
  have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hterm (pq : ℕ × ℕ) (hpq : pq ∈ Pairs) : (w pq) ^ 2 ≤ L ^ 2 * (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) := by
    have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hpq).1
    have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hpq).2
    have hl1 : 0 ≤ Real.log (pq.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp1.2.one_le)
    have hl2 : 0 ≤ Real.log (pq.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hp2.2.one_le)
    have hl1L : Real.log (pq.1 : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr hp1.2.pos) (by
      have h1 : pq.1 ≤ 2 * P := by have := (Finset.mem_Ioc.mp hp1.1).2; omega
      have h2 : (pq.1 : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast h1
      linarith [show (0 : ℝ) ≤ 2 * (M : ℝ) by positivity])
    have hl2L : Real.log (pq.2 : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr hp2.2.pos) (by
      have h1 : pq.2 ≤ 2 * M := by have := (Finset.mem_Ioc.mp hp2.1).2; omega
      have h2 : (pq.2 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h1
      linarith [show (0 : ℝ) ≤ 2 * (P : ℝ) by positivity])
    have hw_nn : 0 ≤ w pq := by
      dsimp only [w]; unfold scaledWeight; exact mul_nonneg (mul_nonneg (weight_range _).1 hl1) hl2
    have hw_le : w pq ≤ Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ) := by
      dsimp only [w]; unfold scaledWeight
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg hl1 hl2) (weight_range _).2
    calc
      (w pq) ^ 2 ≤ (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
      _ = (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) * (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) := sq _
      _ ≤ (L * L) * (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hl1L hl2L hl2 hL0) (mul_nonneg hl1 hl2)
      _ = L ^ 2 * (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) := by ring
  calc
    (∑ pq ∈ Pairs, (w pq) ^ 2) ≤ ∑ pq ∈ Pairs, L ^ 2 * (Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = L ^ 2 * ((∑ p₁ ∈ P1Band P, Real.log (p₁ : ℝ)) * ∑ p₂ ∈ P2Band M, Real.log (p₂ : ℝ)) := by
          rw [← Finset.mul_sum]; congr 1
          dsimp only [Pairs]; rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ L ^ 2 * ((4 * (P : ℝ)) * (4 * (M : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact mul_le_mul (sum_log_P1Band_le P) (sum_log_P2Band_le M)
            (Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
            (by positivity)
    _ = 16 * (P : ℝ) * (M : ℝ) * L ^ 2 := by ring

/-- Weighted bilinear shell representation count for target n. -/
noncomputable def shellWeightedCount (P M n : ℕ) : ℝ :=
  ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
    if p₁ * p₂ + q₁ * q₂ = n then
      (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
        (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))
    else 0

theorem shell_rep_integral_eq (P M n : ℕ) (a : ℝ) :
    (∫ α in Set.Icc a (a + 1), shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)).re =
      shellWeightedCount P M n := by
  let S := Set.Icc a (a + 1)
  let Pairs := (P1Band P) ×ˢ (P2Band M)
  let w (pq : ℕ × ℕ) : ℝ := scaledWeight (M : ℝ) (pq.2 : ℝ) * Real.log (pq.1 : ℝ) * Real.log (pq.2 : ℝ)
  have hshell_eq (α : ℝ) : shellSum P M α = ∑ pq ∈ Pairs, (w pq : ℂ) * wave (((pq.1 * pq.2 : ℕ) : ℝ) * α) := by
    unfold shellSum; dsimp only [Pairs]; rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro p₁ _
    apply Finset.sum_congr rfl; intro p₂ _
    dsimp only [w]; push_cast; ring
  have hexp (α : ℝ) : shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α) =
      ∑ x ∈ Pairs, ∑ y ∈ Pairs,
        ((w x * w y : ℝ) : ℂ) * wave ((((x.1 * x.2 + y.1 * y.2 : ℕ) : ℤ) - (n : ℤ) : ℤ) * α) := by
    rw [hshell_eq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    have hw : wave (((x.1 * x.2 : ℕ) : ℝ) * α) * wave (((y.1 * y.2 : ℕ) : ℝ) * α) * wave (-(n : ℝ) * α) =
        wave ((((x.1 * x.2 + y.1 * y.2 : ℕ) : ℤ) - (n : ℤ) : ℤ) * α) := by
      rw [← wave_add, ← wave_add]; congr 1; push_cast; ring
    calc
      (w x : ℂ) * wave (((x.1 * x.2 : ℕ) : ℝ) * α) *
          ((w y : ℂ) * wave (((y.1 * y.2 : ℕ) : ℝ) * α)) * wave (-(n : ℝ) * α)
          = ((w x * w y : ℝ) : ℂ) *
              (wave (((x.1 * x.2 : ℕ) : ℝ) * α) * wave (((y.1 * y.2 : ℕ) : ℝ) * α) * wave (-(n : ℝ) * α)) := by
            push_cast; ring
      _ = _ := by rw [hw]
  have hintC : (∫ α in S, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) =
      ∑ x ∈ Pairs, ∑ y ∈ Pairs, if x.1 * x.2 + y.1 * y.2 = n then ((w x * w y : ℝ) : ℂ) else 0 := by
    simp_rw [hexp]
    let termR (x y : ℕ × ℕ) (α : ℝ) : ℂ :=
      ((w x * w y : ℝ) : ℂ) * wave ((((x.1 * x.2 + y.1 * y.2 : ℕ) : ℤ) - (n : ℤ) : ℤ) * α)
    have hcont_t (x y : ℕ × ℕ) : Continuous (termR x y) :=
      continuous_const.mul (by unfold wave; fun_prop)
    change (∫ α in Set.Icc a (a + 1), ∑ x ∈ Pairs, ∑ y ∈ Pairs, termR x y α) = _
    rw [setIntegral_Icc_finset_sum_complex Pairs a (a + 1)
      (fun x α => ∑ y ∈ Pairs, termR x y α)
      (fun x _ => continuous_finset_sum_complex Pairs (termR x) (fun y _ => hcont_t x y))]
    apply Finset.sum_congr rfl
    intro x _
    rw [setIntegral_Icc_finset_sum_complex Pairs a (a + 1) (termR x) (fun y _ => hcont_t x y)]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [termR]
    rw [integral_const_mul, integral_wave_int_Icc]
    by_cases hxy : x.1 * x.2 + y.1 * y.2 = n
    · simp [hxy]
    · have hne : ((x.1 * x.2 + y.1 * y.2 : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by omega
      rw [ite_eq_right hne, mul_zero, ite_eq_right hxy]
  rw [hintC, Complex.re_sum]
  unfold shellWeightedCount
  dsimp only [Pairs]
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p₁ _
  apply Finset.sum_congr rfl
  intro p₂ _
  rw [Complex.re_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro q₂ _
  split_ifs
  · exact Complex.ofReal_re _
  · exact Complex.zero_re

/-- Power-saving exceptional set count for each dyadic shell (Y, P). -/
theorem shell_exceptional_count :
    ∃ (η c_maj : ℝ), 0 < η ∧ η ≤ 1 / 1000000 ∧ 0 < c_maj ∧
      ∃ Y₂ : ℕ, ∀ Y : ℕ, Y₂ ≤ Y → ∀ P : ℕ,
        (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) → (P : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) →
        let M := Y / (3 * P)
        let Bad := ((Finset.Icc Y ⌊(101 / 100 : ℝ) * (Y : ℝ)⌋₊).filter Even).filter
          (fun n => shellWeightedCount P M n < (c_maj / 2) * (Y : ℝ))
        (Bad.card : ℝ) ≤ (Y : ℝ) ^ (1 - η / 2) := by
  obtain ⟨η, c_maj, hη, hη_sm, hc_maj, Y₀, hMaj⟩ := major_arc_lower_bound
  obtain ⟨Y₁, hMin⟩ := minor_arc_pointwise_bound hη hη_sm
  have hY_ev : ∀ᶠ Y : ℕ in atTop,
      max (max Y₀ Y₁) 100000 ≤ Y ∧
      2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) ∧
      (1 : ℝ) ≤ (Y : ℝ) ^ η ∧
      2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1 < (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ∧
      (16000 / c_maj ^ 2) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 ≤ (Y : ℝ) ^ (η / 2) := by
    have h1 : ∀ᶠ Y : ℕ in atTop, max (max Y₀ Y₁) 100000 ≤ Y := eventually_ge_atTop _
    have h2 : ∀ᶠ Y : ℕ in atTop, 2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - 3 * η)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with Y hY2 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        2 * (Y : ℝ) ^ (3 * η) < (Y : ℝ) ^ (1 - 3 * η) * (Y : ℝ) ^ (3 * η) :=
          mul_lt_mul_of_pos_right hY2 (Real.rpow_pos_of_pos hY0 _)
        _ = (Y : ℝ) := by
              rw [← Real.rpow_add hY0, show (1 - 3 * η) + 3 * η = 1 by ring, Real.rpow_one]
    have h3 : ∀ᶠ Y : ℕ in atTop, (1 : ℝ) ≤ (Y : ℝ) ^ η :=
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    have h4 : ∀ᶠ Y : ℕ in atTop, 2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1 < (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 9, eventually_ge_atTop (1 : ℕ)] with Y hY9 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have hY1R : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
      have h1le : (1 : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) := Real.one_le_rpow hY1R (by norm_num)
      rw [lt_div_iff₀ (by positivity)]
      calc
        (2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ))
            ≤ (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by nlinarith
        _ = 9 * ((Y : ℝ) ^ (7 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) := by ring
        _ < (Y : ℝ) ^ (1 / 8 : ℝ) * ((Y : ℝ) ^ (7 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) :=
              mul_lt_mul_of_pos_right hY9 (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
    have h5 : ∀ᶠ Y : ℕ in atTop, (16000 / c_maj ^ 2) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 ≤ (Y : ℝ) ^ (η / 2) := by
      obtain ⟨Cl, hCl, hCl_le⟩ := GoldbachSpectralGeometry.log_power_le_small_power 6 (show 0 < η / 4 by positivity)
      have hlim : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (η / 4)) atTop atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < η / 4)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually_ge_atTop ((16000 / c_maj ^ 2) * Cl * 2), eventually_ge_atTop (2 : ℕ)] with Y hYCl hY2
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have h2r : (2 : ℝ) ^ (η / 4) ≤ 2 := by
        calc
          (2 : ℝ) ^ (η / 4) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      calc
        (16000 / c_maj ^ 2) * (1 + Real.log (2 * (Y : ℝ))) ^ 6
            ≤ (16000 / c_maj ^ 2) * (Cl * (2 * (Y : ℝ)) ^ (η / 4)) :=
              mul_le_mul_of_nonneg_left (hCl_le (2 * (Y : ℝ)) (by exact_mod_cast (show 1 ≤ 2 * Y by omega))) (by positivity)
        _ = ((16000 / c_maj ^ 2) * Cl * (2 : ℝ) ^ (η / 4)) * (Y : ℝ) ^ (η / 4) := by
              rw [Real.mul_rpow (by norm_num) hY0.le]; ring
        _ ≤ ((16000 / c_maj ^ 2) * Cl * 2) * (Y : ℝ) ^ (η / 4) := by gcongr
        _ ≤ (Y : ℝ) ^ (η / 4) * (Y : ℝ) ^ (η / 4) := mul_le_mul_of_nonneg_right hYCl (by positivity)
        _ = (Y : ℝ) ^ (η / 2) := by rw [← Real.rpow_add hY0]; congr 1; ring
    filter_upwards [h1, h2, h3, h4, h5] with Y a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp hY_ev
  refine ⟨η, c_maj, hη, hη_sm, hc_maj, Y₂, ?_⟩
  intro Y hY P hPlo hPhi
  dsimp only
  obtain ⟨hYmin, hsep_aux, hYη1, hPM_aux, hlog_kill⟩ := hY₂ Y hY
  let M : ℕ := Y / (3 * P)
  let Q : ℕ := ⌊(Y : ℝ) ^ η⌋₊
  let R : ℝ := (Y : ℝ) ^ η / (Y : ℝ)
  let Bad := ((Finset.Icc Y ⌊(101 / 100 : ℝ) * (Y : ℝ)⌋₊).filter Even).filter
    (fun n => shellWeightedCount P M n < (c_maj / 2) * (Y : ℝ))
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hQ1 : 1 ≤ Q := Nat.le_floor hYη1
  have hQR : (Q : ℝ) ≤ (Y : ℝ) ^ η := Nat.floor_le (by positivity)
  have hR0 : 0 < R := by dsimp only [R]; positivity
  have hsep : 2 * R < 1 / (Q : ℝ) ^ 2 := by
    dsimp only [R]
    rw [← mul_div_assoc, div_lt_div_iff₀ hY0 (by positivity)]
    have hQ2 : (Q : ℝ) ^ 2 ≤ (Y : ℝ) ^ (2 * η) := by
      calc
        (Q : ℝ) ^ 2 ≤ ((Y : ℝ) ^ η) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQR 2
        _ = (Y : ℝ) ^ (2 * η) := by rw [← Real.rpow_mul_natCast hY0.le]; congr 1; ring
    calc
      2 * (Y : ℝ) ^ η * (Q : ℝ) ^ 2 ≤ 2 * (Y : ℝ) ^ η * (Y : ℝ) ^ (2 * η) := by gcongr
      _ = 2 * (Y : ℝ) ^ (3 * η) := by rw [mul_assoc, ← Real.rpow_add hY0]; congr 2; ring
      _ < 1 * (Y : ℝ) := by linarith
  have hP2 : 2 ≤ P := by
    have h1 : (2 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := by
      have hY100 : (100000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hYmin)
      have h28 : (2 : ℝ) ^ 8 ≤ (Y : ℝ) ^ 3 :=
        (by norm_num : (2 : ℝ) ^ 8 ≤ (100000 : ℝ) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hY100 3)
      have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 8) h28 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast_mul hY0.le] at hpow
      norm_num at hpow
      exact hpow
    exact_mod_cast h1.trans hPlo
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have h2PM : 2 * P < M := by
    have hdiv : (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ≤ (Y : ℝ) / (3 * (P : ℝ)) :=
      div_le_div_of_nonneg_left hY0.le (by positivity) (by nlinarith)
    have hfl : (Y : ℝ) / (3 * (P : ℝ)) - 1 < (M : ℝ) := by
      have hnat : Y < 3 * P * (M + 1) := by
        dsimp only [M]; have := Nat.lt_div_mul_add (a := Y) (b := 3 * P) (by omega); linarith
      have hR : (Y : ℝ) < 3 * (P : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hnat
      have hlt : (Y : ℝ) / (3 * (P : ℝ)) < (M : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity : 0 < 3 * (P : ℝ))).mpr (by linarith)
      linarith
    have h1 : 2 * (P : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast h1
  have hM2 : 2 ≤ M := by omega
  have hPM_hi : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) / 3 := by
    have hnat : 3 * P * M ≤ Y := by
      dsimp only [M]; simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hR : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
    linarith
  -- Define MinorSet and minor-arc function g
  let Fund := Set.Icc (-R) (-R + 1)
  have hFund_eq : Fund = Set.Icc (-R) (1 - R) := by dsimp only [Fund]; rw [show -R + 1 = 1 - R by ring]
  let MinSet := Set.Icc (-R) (1 - R) \ majorUnion Q R
  have hMaj_sub : majorUnion Q R ⊆ Set.Icc (-R) (1 - R) := majorUnion_subset_fund hQ1 hR0 hsep
  have hMaj_meas : MeasurableSet (majorUnion Q R) := measurableSet_majorUnion Q R
  have hMin_meas : MeasurableSet MinSet := measurableSet_Icc.diff hMaj_meas
  let g : ℝ → ℂ := Set.indicator MinSet (fun α => shellSum P M α * shellSum P M α)
  have hcont_sq : Continuous (fun α => shellSum P M α * shellSum P M α) :=
    (continuous_shellSum P M).mul (continuous_shellSum P M)
  have hg_int : IntegrableOn g Fund := by
    rw [hFund_eq]
    exact (hcont_sq.integrableOn_Icc).indicator hMin_meas
  have hg2_int : IntegrableOn (fun α => ‖g α‖ ^ 2) Fund := by
    rw [hFund_eq]
    have hrew : (fun α => ‖g α‖ ^ 2) = Set.indicator MinSet (fun α => ‖shellSum P M α * shellSum P M α‖ ^ 2) := by
      funext α; dsimp only [g]; by_cases h : α ∈ MinSet <;> simp [h]
    rw [hrew]
    exact ((hcont_sq.norm.pow 2).integrableOn_Icc).indicator hMin_meas
  -- For every n ∈ Bad, (c_maj / 2) * Y <= ‖E_n‖
  have hBad_err (n : ℕ) (hn : n ∈ Bad) :
      ((c_maj / 2) * (Y : ℝ)) ^ 2 ≤ ‖∫ α in Fund, g α * wave (-(n : ℝ) * α)‖ ^ 2 := by
    obtain ⟨hn_even, hn_lt⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn_Icc, heven⟩ := Finset.mem_filter.mp hn_even
    have hn_lo : Y ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    have hn_hi : (n : ℝ) ≤ 101 / 100 * (Y : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hn_Icc).2).trans (Nat.floor_le (by positivity))
    have hMaj_n := hMaj Y ((le_max_left _ _).trans ((le_max_left _ _).trans hYmin)) P hPlo hPhi n hn_lo hn_hi heven
    -- Split ∫_{Fund} = ∫_{majorUnion} + ∫_{MinSet}
    have hcont_n : Continuous (fun α => shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) :=
      hcont_sq.mul (by unfold wave; fun_prop)
    have hsplit_int :
        (∫ α in Fund, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) =
        (∫ α in majorUnion Q R, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) +
        (∫ α in Fund, g α * wave (-(n : ℝ) * α)) := by
      have h1 : (∫ α in Fund, g α * wave (-(n : ℝ) * α)) =
          ∫ α in MinSet, shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α) := by
        rw [hFund_eq]
        have hrew : (fun α => g α * wave (-(n : ℝ) * α)) =
            Set.indicator MinSet (fun α => shellSum P M α * shellSum P M α * wave (-(n : ℝ) * α)) := by
          funext α; dsimp only [g]; by_cases h : α ∈ MinSet <;> simp [h]
        rw [hrew, setIntegral_indicator hMin_meas, Set.inter_eq_right.mpr Set.sdiff_subset]
      rw [h1, hFund_eq]
      have hunion : Set.Icc (-R) (1 - R) = majorUnion Q R ∪ MinSet := (Set.union_sdiff_cancel hMaj_sub).symm
      have hdisj : Disjoint (majorUnion Q R) MinSet := disjoint_sdiff_self_right
      rw [hunion, setIntegral_union hdisj hMin_meas
        (hcont_n.integrableOn_Icc.mono_set hMaj_sub)
        (hcont_n.integrableOn_Icc.mono_set Set.sdiff_subset)]
    have hre_split := congrArg Complex.re hsplit_int
    rw [shell_rep_integral_eq, Complex.add_re] at hre_split
    have hE_ge : (c_maj / 2) * (Y : ℝ) ≤ |(∫ α in Fund, g α * wave (-(n : ℝ) * α)).re| := by
      have : (∫ α in Fund, g α * wave (-(n : ℝ) * α)).re ≤ -((c_maj / 2) * (Y : ℝ)) := by linarith
      rw [abs_of_nonpos (by linarith [show 0 < (c_maj / 2) * (Y : ℝ) by positivity])]
      linarith
    exact pow_le_pow_left₀ (by positivity) (hE_ge.trans (Complex.abs_re_le_norm _)) 2
  -- Bound ∫_{Fund} ‖g α‖^2 via minor_arc_pointwise_bound * shellSum_L2_Icc
  have hg2_bound :
      (∫ α in Fund, ‖g α‖ ^ 2) ≤ 4000 * (Y : ℝ) ^ (3 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 := by
    have hpt_bound : ∀ α ∈ Fund,
        ‖g α‖ ^ 2 ≤ (400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4) * ‖shellSum P M α‖ ^ 2 := by
      intro α _
      dsimp only [g]
      by_cases hα : α ∈ MinSet
      · rw [Set.indicator_of_mem hα, norm_mul, mul_pow]
        have hm := hMin Y ((le_max_right _ _).trans ((le_max_left _ _).trans hYmin)) P hPlo hPhi α hα
        exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      · rw [Set.indicator_of_notMem hα, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        positivity
    have hL2 := shellSum_L2_Icc hP2 hM2 h2PM (-R)
    have hL_le : Real.log (2 * (P : ℝ) + 2 * (M : ℝ)) ≤ 1 + Real.log (2 * (Y : ℝ)) := by
      have hPM_sum : 2 * (P : ℝ) + 2 * (M : ℝ) ≤ 2 * (Y : ℝ) := by
        have h1 : 2 * (P : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2PM.le
        have h2 : 3 * (M : ℝ) ≤ (Y : ℝ) := by
          have hnat : 3 * M ≤ Y := by dsimp only [M]; have := Nat.div_mul_le_self Y (3 * P); nlinarith
          exact_mod_cast hnat
        linarith
      linarith [Real.log_le_log (by positivity) hPM_sum]
    have hL2_Y : (∫ α in Fund, ‖shellSum P M α‖ ^ 2) ≤ 6 * (Y : ℝ) * (1 + Real.log (2 * (Y : ℝ))) ^ 2 := by
      refine hL2.trans ?_
      have h1 : 16 * (P : ℝ) * (M : ℝ) ≤ 6 * (Y : ℝ) := by linarith
      have hP2R : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
      have h2 : (Real.log (2 * (P : ℝ) + 2 * (M : ℝ))) ^ 2 ≤ (1 + Real.log (2 * (Y : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M])) hL_le 2
      exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hY3 : (Y : ℝ) ^ (2 - η) * (Y : ℝ) = (Y : ℝ) ^ (3 - η) := by
      nth_rewrite 2 [← Real.rpow_one (Y : ℝ)]
      rw [← Real.rpow_add hY0]; congr 1; ring
    have hrhs_int : IntegrableOn
        (fun α => (400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4) * ‖shellSum P M α‖ ^ 2) Fund :=
      (continuous_const.mul ((continuous_shellSum P M).norm.pow 2)).integrableOn_Icc
    calc
      (∫ α in Fund, ‖g α‖ ^ 2)
          ≤ ∫ α in Fund, (400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4) * ‖shellSum P M α‖ ^ 2 :=
            setIntegral_mono_on hg2_int hrhs_int measurableSet_Icc hpt_bound
      _ = (400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4) * ∫ α in Fund, ‖shellSum P M α‖ ^ 2 :=
            integral_const_mul _ _
      _ ≤ (400 * (Y : ℝ) ^ (2 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 4) *
            (6 * (Y : ℝ) * (1 + Real.log (2 * (Y : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_left hL2_Y (by positivity)
      _ = 2400 * ((Y : ℝ) ^ (2 - η) * (Y : ℝ)) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 := by ring
      _ ≤ 4000 * (Y : ℝ) ^ (3 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 := by
            rw [hY3]
            have hnn : 0 ≤ (Y : ℝ) ^ (3 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 := by positivity
            linarith only [hnn]
  -- Apply Bessel's inequality to Bad
  have hbes := (bessel_Icc (-R) hg_int hg2_int Bad).trans hg2_bound
  have hcard_mul : (Bad.card : ℝ) * ((c_maj / 2) * (Y : ℝ)) ^ 2 ≤
      4000 * (Y : ℝ) ^ (3 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 6 := by
    calc
      (Bad.card : ℝ) * ((c_maj / 2) * (Y : ℝ)) ^ 2
          = ∑ _n ∈ Bad, ((c_maj / 2) * (Y : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Bad, ‖∫ α in Fund, g α * wave (-(n : ℝ) * α)‖ ^ 2 := Finset.sum_le_sum hBad_err
      _ ≤ _ := hbes
  have hden_pos : 0 < ((c_maj / 2) * (Y : ℝ)) ^ 2 := by positivity
  have hY_div : (Y : ℝ) ^ (3 - η) / (Y : ℝ) ^ 2 = (Y : ℝ) ^ (1 - η) := by
    rw [show (Y : ℝ) ^ 2 = (Y : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hY0]; congr 1; ring
  have hY_comb : (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (1 - η) = (Y : ℝ) ^ (1 - η / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  calc
    (Bad.card : ℝ) ≤ (4000 * (Y : ℝ) ^ (3 - η) * (1 + Real.log (2 * (Y : ℝ))) ^ 6) / ((c_maj / 2) * (Y : ℝ)) ^ 2 :=
      (le_div_iff₀ hden_pos).mpr hcard_mul
    _ = ((16000 / c_maj ^ 2) * (1 + Real.log (2 * (Y : ℝ))) ^ 6) * ((Y : ℝ) ^ (3 - η) / (Y : ℝ) ^ 2) := by
          field_simp [hc_maj.ne', hY0.ne']; ring
    _ ≤ (Y : ℝ) ^ (η / 2) * (Y : ℝ) ^ (1 - η) := by
          rw [hY_div]; exact mul_le_mul_of_nonneg_right hlog_kill (by positivity)
    _ = (Y : ℝ) ^ (1 - η / 2) := hY_comb

end MinorArcs

/-! ### Section 8: Semiprime Predicates, Dyadic Shell Union, and Main Theorem -/

section MainAssembly

open Goldbach GoldbachSmoothWindow

private theorem prime_mul_minFac {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hlt : p₁ ≤ p₂) :
    (p₁ * p₂).minFac = p₁ := by
  have hmul_ne1 : p₁ * p₂ ≠ 1 := by
    have := hp₁.two_le; have := hp₂.two_le; nlinarith
  have hm_prime : Nat.Prime (p₁ * p₂).minFac := Nat.minFac_prime hmul_ne1
  have hm_dvd : (p₁ * p₂).minFac ∣ p₁ * p₂ := Nat.minFac_dvd _
  have hm_le : (p₁ * p₂).minFac ≤ p₁ := Nat.minFac_le_of_dvd hp₁.two_le ⟨p₂, rfl⟩
  rcases hm_prime.dvd_mul.mp hm_dvd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hm_prime hp₁).mp h
  · have h2 := (Nat.prime_dvd_prime_iff_eq hm_prime hp₂).mp h
    omega

private theorem prime_mul_primeFactorsList_length {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) :
    (p₁ * p₂).primeFactorsList.length = 2 := by
  have hperm := Nat.perm_primeFactorsList_mul hp₁.ne_zero hp₂.ne_zero
  rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp₁, Nat.primeFactorsList_prime hp₂]
  rfl

private theorem prod_four_primes_minFac_ge {p₁ p₂ q₁ q₂ z : ℕ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂)
    (h1 : z < p₁) (h2 : z < p₂) (h3 : z < q₁) (h4 : z < q₂) :
    z < (p₁ * p₂ * (q₁ * q₂)).minFac := by
  have hne1 : p₁ * p₂ * (q₁ * q₂) ≠ 1 := by
    have h12 : 4 ≤ p₁ * p₂ := by nlinarith only [hp₁.two_le, hp₂.two_le]
    have h34 : 4 ≤ q₁ * q₂ := by nlinarith only [hq₁.two_le, hq₂.two_le]
    nlinarith only [h12, h34]
  have hm_pr := Nat.minFac_prime hne1
  have hm_dvd := Nat.minFac_dvd (p₁ * p₂ * (q₁ * q₂))
  rcases hm_pr.dvd_mul.mp hm_dvd with hL | hR
  · rcases hm_pr.dvd_mul.mp hL with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hm_pr hp₁).mp h]; exact h1
    · rw [(Nat.prime_dvd_prime_iff_eq hm_pr hp₂).mp h]; exact h2
  · rcases hm_pr.dvd_mul.mp hR with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hm_pr hq₁).mp h]; exact h3
    · rw [(Nat.prime_dvd_prime_iff_eq hm_pr hq₂).mp h]; exact h4

/-- Count of primes greater than B dividing n is at most 2 whenever n < B^3. -/
private theorem card_large_prime_divisors_le_two {n B : ℕ} (hn : 0 < n) (hB : 1 ≤ B)
    (hcube : n < B ^ 3) :
    ((Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ B < p ∧ p ∣ n)).card ≤ 2 := by
  let S := (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ B < p ∧ p ∣ n)
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ S.card := hgt
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht_card
  have ha := (Finset.mem_filter.mp (ht_sub (show a ∈ ({a, b, c} : Finset ℕ) by simp))).2
  have hb := (Finset.mem_filter.mp (ht_sub (show b ∈ ({a, b, c} : Finset ℕ) by simp))).2
  have hc := (Finset.mem_filter.mp (ht_sub (show c ∈ ({a, b, c} : Finset ℕ) by simp))).2
  have hcop_ab : a.Coprime b := (Nat.coprime_primes ha.1 hb.1).mpr hab
  have hcop_ac : a.Coprime c := (Nat.coprime_primes ha.1 hc.1).mpr hac
  have hcop_bc : b.Coprime c := (Nat.coprime_primes hb.1 hc.1).mpr hbc
  have hab_dvd : a * b ∣ n := hcop_ab.mul_dvd_of_dvd_of_dvd ha.2.2 hb.2.2
  have habc_dvd : a * b * c ∣ n := (hcop_ac.mul_left hcop_bc).mul_dvd_of_dvd_of_dvd hab_dvd hc.2.2
  have habc_le : a * b * c ≤ n := Nat.le_of_dvd hn habc_dvd
  have hB2 : B * B ≤ a * b := Nat.mul_le_mul ha.2.1.le hb.2.1.le
  have hB3 : B ^ 3 ≤ a * b * c := by
    rw [show B ^ 3 = B * B * B by ring]
    exact Nat.mul_le_mul hB2 hc.2.1.le
  omega

/-- Upper bound on the non-coprime portion of shellWeightedCount P M n. -/
private theorem noncoprime_shell_weight_le {Y P n : ℕ}
    (hY : 100000 ≤ Y) (hPlo : (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ)) (hPhi : (P : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ))
    (hnlo : Y ≤ n) (hnhi : n ≤ 2 * Y)
    (h2PM : 2 * P < Y / (3 * P)) :
    let M := Y / (3 * P)
    (∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
      if p₁ * p₂ + q₁ * q₂ = n ∧ ¬ (p₁ * p₂).Coprime n then
        (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
          (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))
      else 0) ≤
    4 * (Y : ℝ) ^ (5 / 8 : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 := by
  dsimp only
  let M : ℕ := Y / (3 * P)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hP_pos : 1 ≤ P := by
    have : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    exact_mod_cast this.trans hPlo
  have hM_le_58 : (M : ℝ) ≤ (Y : ℝ) ^ (5 / 8 : ℝ) := by
    have hnat : 3 * P * M ≤ Y := by dsimp only [M]; simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hPM : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by
      have h3PM : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
      have hnn : 0 ≤ (P : ℝ) * (M : ℝ) := by positivity
      linarith only [h3PM, hnn]
    have h1 : (Y : ℝ) ^ (3 / 8 : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by
      exact (mul_le_mul_of_nonneg_right hPlo (Nat.cast_nonneg M)).trans hPM
    calc
      (M : ℝ) ≤ (Y : ℝ) / (Y : ℝ) ^ (3 / 8 : ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith only [h1])
      _ = (Y : ℝ) ^ (5 / 8 : ℝ) := by nth_rewrite 1 [← Real.rpow_one (Y : ℝ)]; rw [← Real.rpow_sub hY0]; norm_num
  have hP_le_58 : (P : ℝ) ≤ (Y : ℝ) ^ (5 / 8 : ℝ) :=
    hPhi.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hcube : n < P ^ 3 := by
    have h1 : (n : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hnhi
    have h2 : 2 * (Y : ℝ) < (Y : ℝ) ^ (9 / 8 : ℝ) := by
      have hY18 : (2 : ℝ) < (Y : ℝ) ^ (1 / 8 : ℝ) := by
        have h100 : (2 : ℝ) ^ 8 < (Y : ℝ) := by
          have : (100000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
          linarith
        have hp := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ (2 : ℝ) ^ 8) h100 (by norm_num : (0 : ℝ) < 1 / 8)
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at hp
        norm_num at hp
        exact hp
      calc
        2 * (Y : ℝ) < (Y : ℝ) ^ (1 / 8 : ℝ) * (Y : ℝ) := mul_lt_mul_of_pos_right hY18 hY0
        _ = (Y : ℝ) ^ (9 / 8 : ℝ) := by nth_rewrite 2 [← Real.rpow_one (Y : ℝ)]; rw [← Real.rpow_add hY0]; norm_num
    have h3 : (Y : ℝ) ^ (9 / 8 : ℝ) ≤ (P : ℝ) ^ 3 := by
      calc
        (Y : ℝ) ^ (9 / 8 : ℝ) = ((Y : ℝ) ^ (3 / 8 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hY0.le]; norm_num
        _ ≤ (P : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hPlo 3
    have : (n : ℝ) < ((P ^ 3 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hcubeM : n < M ^ 3 := hcube.trans (Nat.pow_lt_pow_left (by omega) (by decide))
  have hL0 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  -- Each weight is at most (log (2Y))^4, and for fixed (p₁, p₂) at most ONE (q₁, q₂) satisfies p₁*p₂ + q₁*q₂ = n
  have hinner_le (p₁ : ℕ) (hp₁ : p₁ ∈ P1Band P) (p₂ : ℕ) (hp₂ : p₂ ∈ P2Band M) :
      (∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
        if p₁ * p₂ + q₁ * q₂ = n ∧ ¬ (p₁ * p₂).Coprime n then
          (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
            (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))
        else 0) ≤
      if ¬ (p₁ * p₂).Coprime n then (Real.log (2 * (Y : ℝ))) ^ 4 else 0 := by
    by_cases hcop : (p₁ * p₂).Coprime n
    · simp [hcop]
    · rw [ite_eq_left hcop]
      let Pairs := (P1Band P) ×ˢ (P2Band M)
      let GoodQ := Pairs.filter (fun q => p₁ * p₂ + q.1 * q.2 = n)
      have hcard_le1 : GoodQ.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro q₁ hq₁ q₂ hq₂
        have h1 := Finset.mem_filter.mp hq₁
        have h2 := Finset.mem_filter.mp hq₂
        have heq : q₁.1 * q₁.2 = q₂.1 * q₂.2 := by omega
        exact semiprime_pair_inj h2PM h1.1 h2.1 heq
      have hterm_le (q₁ : ℕ) (hq₁ : q₁ ∈ P1Band P) (q₂ : ℕ) (hq₂ : q₂ ∈ P2Band M) :
          (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
            (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ)) ≤
          (Real.log (2 * (Y : ℝ))) ^ 4 := by
        have hlog_le (p : ℕ) (hp_pr : Nat.Prime p) (hp_le : p ≤ 2 * Y) : Real.log (p : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (by exact_mod_cast hp_le)
        have hP_leY : P ≤ Y := by
          have : (P : ℝ) ≤ (Y : ℝ) := hPhi.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (7 / 16 : ℝ) ≤ 1))
          exact_mod_cast this
        have hM_leY : M ≤ Y := Nat.div_le_self Y (3 * P)
        have hp1_pr := (Finset.mem_filter.mp hp₁).2
        have hp2_pr := (Finset.mem_filter.mp hp₂).2
        have hq1_pr := (Finset.mem_filter.mp hq₁).2
        have hq2_pr := (Finset.mem_filter.mp hq₂).2
        have hl1 : Real.log (p₁ : ℝ) ≤ Real.log (2 * (Y : ℝ)) := hlog_le p₁ hp1_pr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).2; omega)
        have hl2 : Real.log (p₂ : ℝ) ≤ Real.log (2 * (Y : ℝ)) := hlog_le p₂ hp2_pr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).2; omega)
        have hl3 : Real.log (q₁ : ℝ) ≤ Real.log (2 * (Y : ℝ)) := hlog_le q₁ hq1_pr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2; omega)
        have hl4 : Real.log (q₂ : ℝ) ≤ Real.log (2 * (Y : ℝ)) := hlog_le q₂ hq2_pr (by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).2; omega)
        have h1nn : 0 ≤ Real.log (p₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hp1_pr.one_le)
        have h2nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hp2_pr.one_le)
        have h3nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hq1_pr.one_le)
        have h4nn : 0 ≤ Real.log (q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast hq2_pr.one_le)
        unfold scaledWeight
        have ha : weight ((p₂ : ℝ) / (M : ℝ)) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) ≤ (Real.log (2 * (Y : ℝ))) ^ 2 := by
          rw [mul_assoc, sq]
          exact (mul_le_of_le_one_left (mul_nonneg h1nn h2nn) (weight_range _).2).trans
            (mul_le_mul hl1 hl2 h2nn hL0)
        have hb : weight ((q₂ : ℝ) / (M : ℝ)) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) ≤ (Real.log (2 * (Y : ℝ))) ^ 2 := by
          rw [mul_assoc, sq]
          exact (mul_le_of_le_one_left (mul_nonneg h3nn h4nn) (weight_range _).2).trans
            (mul_le_mul hl3 hl4 h4nn hL0)
        have hann : 0 ≤ weight ((p₂ : ℝ) / (M : ℝ)) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) :=
          mul_nonneg (mul_nonneg (weight_range _).1 h1nn) h2nn
        have hbnn : 0 ≤ weight ((q₂ : ℝ) / (M : ℝ)) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ) :=
          mul_nonneg (mul_nonneg (weight_range _).1 h3nn) h4nn
        calc
          _ ≤ (Real.log (2 * (Y : ℝ))) ^ 2 * (Real.log (2 * (Y : ℝ))) ^ 2 := mul_le_mul ha hb hbnn (sq_nonneg _)
          _ = (Real.log (2 * (Y : ℝ))) ^ 4 := by ring
      calc
        (∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
            if p₁ * p₂ + q₁ * q₂ = n ∧ ¬ (p₁ * p₂).Coprime n then
              (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
                (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))
            else 0)
            = ∑ q ∈ GoodQ,
                (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
                  (scaledWeight (M : ℝ) (q.2 : ℝ) * Real.log (q.1 : ℝ) * Real.log (q.2 : ℝ)) := by
              dsimp only [GoodQ, Pairs]
              rw [Finset.sum_filter, Finset.sum_product]
              apply Finset.sum_congr rfl; intro q₁ _
              apply Finset.sum_congr rfl; intro q₂ _
              simp [hcop]
        _ ≤ ∑ _q ∈ GoodQ, (Real.log (2 * (Y : ℝ))) ^ 4 :=
              Finset.sum_le_sum (fun q hq => by
                have hm := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
                exact hterm_le q.1 hm.1 q.2 hm.2)
        _ = (GoodQ.card : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (Real.log (2 * (Y : ℝ))) ^ 4 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le1) (by positivity)
        _ = (Real.log (2 * (Y : ℝ))) ^ 4 := one_mul _
  -- Count non-coprime pairs (p₁, p₂) in P1Band P × P2Band M: <= 2 * M + 2 * P
  let BadP1 := (P1Band P).filter (fun p₁ => p₁ ∣ n)
  let BadP2 := (P2Band M).filter (fun p₂ => p₂ ∣ n)
  have hBadP1_card : BadP1.card ≤ 2 := by
    have hsub : BadP1 ⊆ (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ P < p ∧ p ∣ n) := by
      intro p hp
      obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_of_dvd (by omega) hdvd⟩,
        hpr, (Finset.mem_Ioc.mp hIoc).1, hdvd⟩
    exact (Finset.card_le_card hsub).trans (card_large_prime_divisors_le_two (by omega) hP_pos hcube)
  have hBadP2_card : BadP2.card ≤ 2 := by
    have hsub : BadP2 ⊆ (Finset.Icc 1 n).filter (fun p => Nat.Prime p ∧ M < p ∧ p ∣ n) := by
      intro p hp
      obtain ⟨h1, hdvd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, Nat.le_of_dvd (by omega) hdvd⟩,
        hpr, (Finset.mem_Ioc.mp hIoc).1, hdvd⟩
    exact (Finset.card_le_card hsub).trans (card_large_prime_divisors_le_two (by omega) (by omega) hcubeM)
  have hP1_card : (P1Band P).card ≤ P := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Nat.card_Ioc]; omega
  have hP2_card : (P2Band M).card ≤ M := by
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
    rw [Nat.card_Ioc]; omega
  have hcount_noncop :
      (((P1Band P) ×ˢ (P2Band M)).filter (fun p => ¬ (p.1 * p.2).Coprime n)).card ≤ 2 * M + 2 * P := by
    have hsub : ((P1Band P) ×ˢ (P2Band M)).filter (fun p => ¬ (p.1 * p.2).Coprime n) ⊆
        (BadP1 ×ˢ P2Band M) ∪ (P1Band P ×ˢ BadP2) := by
      intro p hp
      obtain ⟨hmem, hnc⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
      have hpr1 := (Finset.mem_filter.mp hp1).2
      have hpr2 := (Finset.mem_filter.mp hp2).2
      by_cases hd1 : p.1 ∣ n
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1, hd1⟩, hp2⟩)
      · have hc1 : p.1.Coprime n := hpr1.coprime_iff_not_dvd.mpr hd1
        have hnc2 : ¬ p.2.Coprime n := fun hc2 => hnc (hc1.mul_left hc2)
        have hd2 : p.2 ∣ n := by
          by_contra hnd2
          exact hnc2 (hpr2.coprime_iff_not_dvd.mpr hnd2)
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, hd2⟩⟩)
    calc
      _ ≤ ((BadP1 ×ˢ P2Band M) ∪ (P1Band P ×ˢ BadP2)).card := Finset.card_le_card hsub
      _ ≤ (BadP1 ×ˢ P2Band M).card + (P1Band P ×ˢ BadP2).card := Finset.card_union_le _ _
      _ = BadP1.card * (P2Band M).card + (P1Band P).card * BadP2.card := by
            rw [Finset.card_product, Finset.card_product]
      _ ≤ 2 * M + P * 2 := add_le_add (Nat.mul_le_mul hBadP1_card hP2_card) (Nat.mul_le_mul hP1_card hBadP2_card)
      _ = 2 * M + 2 * P := by ring
  calc
    _ ≤ ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, if ¬ (p₁ * p₂).Coprime n then (Real.log (2 * (Y : ℝ))) ^ 4 else 0 :=
          Finset.sum_le_sum (fun p₁ hp₁ => Finset.sum_le_sum (fun p₂ hp₂ => hinner_le p₁ hp₁ p₂ hp₂))
    _ = ((((P1Band P) ×ˢ (P2Band M)).filter (fun p => ¬ (p.1 * p.2).Coprime n)).card : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * M + 2 * P : ℕ) : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_noncop) (by positivity)
    _ ≤ (4 * (Y : ℝ) ^ (5 / 8 : ℝ)) * (Real.log (2 * (Y : ℝ))) ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          push_cast; linarith

set_option maxHeartbeats 600000 in
/-- From shellWeightedCount >= (c_maj / 2) * Y to a lower bound on the number of
good semiprimes u in I(n) with least prime factor in (P, 2*P]. -/
private theorem good_count_in_shell_lower {c_maj : ℝ} (hc_maj : 0 < c_maj) :
    ∃ Y₃ : ℕ, ∀ Y : ℕ, Y₃ ≤ Y → ∀ P : ℕ,
      (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (P : ℝ) → (P : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) →
      let M := Y / (3 * P)
      ∀ n : ℕ, Y ≤ n → (n : ℝ) ≤ 101 / 100 * (Y : ℝ) →
        (c_maj / 2) * (Y : ℝ) ≤ shellWeightedCount P M n →
        let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
        let Z₁ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
        let good := fun u : ℕ => u.Coprime n ∧ Z₁ < (u * (n - u)).minFac ∧
          u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
          u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac
        (c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4 ≤
          ((I.filter (fun u => good u ∧ P < u.minFac ∧ u.minFac ≤ 2 * P)).card : ℝ) := by
  have hY_ev : ∀ᶠ Y : ℕ in atTop,
      100000 ≤ Y ∧
      3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ∧
      2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1 < (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ∧
      (2 * (Y : ℝ)) ^ (1 / 3 : ℝ) < (Y : ℝ) ^ (3 / 8 : ℝ) ∧
      4 * (Y : ℝ) ^ (5 / 8 : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 ≤ (c_maj / 4) * (Y : ℝ) := by
    have h1 : ∀ᶠ Y : ℕ in atTop, 100000 ≤ Y := eventually_ge_atTop _
    have h2 : ∀ᶠ Y : ℕ in atTop, 3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 16)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 3000, eventually_ge_atTop (1 : ℕ)] with Y hY3 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      calc
        3000 * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) ^ (9 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hY3 (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
    have h3 : ∀ᶠ Y : ℕ in atTop, 2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1 < (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 9, eventually_ge_atTop (1 : ℕ)] with Y hY9 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have h1le : (1 : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) := Real.one_le_rpow (by exact_mod_cast hY1) (by norm_num)
      rw [lt_div_iff₀ (by positivity)]
      calc
        (2 * (Y : ℝ) ^ (7 / 16 : ℝ) + 1) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ))
            ≤ (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) * (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) := by nlinarith
        _ = 9 * ((Y : ℝ) ^ (7 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) := by ring
        _ < (Y : ℝ) ^ (1 / 8 : ℝ) * ((Y : ℝ) ^ (7 / 16 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) :=
              mul_lt_mul_of_pos_right hY9 (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]; norm_num
    have h4 : ∀ᶠ Y : ℕ in atTop, (2 * (Y : ℝ)) ^ (1 / 3 : ℝ) < (Y : ℝ) ^ (3 / 8 : ℝ) := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).comp
        tendsto_natCast_atTop_atTop).eventually_gt_atTop 2, eventually_ge_atTop (1 : ℕ)] with Y hY2 hY1
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have h2r : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      rw [Real.mul_rpow (by norm_num) hY0.le]
      calc
        (2 : ℝ) ^ (1 / 3 : ℝ) * (Y : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (Y : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h2r (by positivity)
        _ < (Y : ℝ) ^ (1 / 24 : ℝ) * (Y : ℝ) ^ (1 / 3 : ℝ) :=
          mul_lt_mul_of_pos_right hY2 (Real.rpow_pos_of_pos hY0 _)
        _ = (Y : ℝ) ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hY0]; norm_num
    have h5 : ∀ᶠ Y : ℕ in atTop, 4 * (Y : ℝ) ^ (5 / 8 : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 ≤ (c_maj / 4) * (Y : ℝ) := by
      obtain ⟨Cl, hCl, hCl_le⟩ := GoldbachSpectralGeometry.log_power_le_small_power 4 (by norm_num : (0 : ℝ) < 1 / 8)
      have hlim : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually_ge_atTop ((32 / c_maj) * Cl), eventually_ge_atTop (2 : ℕ)] with Y hYCl hY2
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hlg0 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * Y by omega))
      have h2r : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        calc
          (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hlg4 : (Real.log (2 * (Y : ℝ))) ^ 4 ≤ Cl * (2 * (Y : ℝ)) ^ (1 / 8 : ℝ) := by
        refine (pow_le_pow_left₀ hlg0 (by linarith : Real.log (2 * (Y : ℝ)) ≤ 1 + Real.log (2 * (Y : ℝ))) 4).trans ?_
        exact hCl_le (2 * (Y : ℝ)) (by exact_mod_cast (show 1 ≤ 2 * Y by omega))
      calc
        4 * (Y : ℝ) ^ (5 / 8 : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4
            ≤ 4 * (Y : ℝ) ^ (5 / 8 : ℝ) * (Cl * (2 * (Y : ℝ)) ^ (1 / 8 : ℝ)) := by gcongr
        _ = 4 * Cl * (2 : ℝ) ^ (1 / 8 : ℝ) * ((Y : ℝ) ^ (5 / 8 : ℝ) * (Y : ℝ) ^ (1 / 8 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) hY0.le]; ring
        _ ≤ 8 * Cl * (Y : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_add hY0, show (5 / 8 : ℝ) + 1 / 8 = 3 / 4 by norm_num]
              have : 4 * Cl * (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 8 * Cl := by nlinarith
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ ((c_maj / 4) * (Y : ℝ) ^ (1 / 4 : ℝ)) * (Y : ℝ) ^ (3 / 4 : ℝ) := by
              have : 8 * Cl ≤ (c_maj / 4) * (Y : ℝ) ^ (1 / 4 : ℝ) := by
                have hmul := mul_le_mul_of_nonneg_left hYCl (show (0 : ℝ) ≤ c_maj / 4 by positivity)
                have hsimp : c_maj / 4 * ((32 / c_maj) * Cl) = 8 * Cl := by field_simp [hc_maj.ne']; ring
                linarith
              exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = (c_maj / 4) * (Y : ℝ) := by
              rw [mul_assoc, ← Real.rpow_add hY0, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    filter_upwards [h1, h2, h3, h4, h5] with Y a1 a2 a3 a4 a5
    exact ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨Y₃, hY₃⟩ := eventually_atTop.mp hY_ev
  refine ⟨Y₃, ?_⟩
  intro Y hY P hPlo hPhi
  dsimp only
  intro n hnlo hnhi hwt
  obtain ⟨hY100, h3000, hPM_aux, hcube_r, hnc_small⟩ := hY₃ Y hY
  let M : ℕ := Y / (3 * P)
  have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    exact_mod_cast this.trans hPlo
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP1
  have h3000P : 3000 * P ≤ Y := by
    have h1 : 3000 * (P : ℝ) ≤ (Y : ℝ) := (mul_le_mul_of_nonneg_left hPhi (by norm_num)).trans h3000
    exact_mod_cast h1
  have h2PM : 2 * P < M := by
    have hdiv : (Y : ℝ) / (3 * (Y : ℝ) ^ (7 / 16 : ℝ)) ≤ (Y : ℝ) / (3 * (P : ℝ)) :=
      div_le_div_of_nonneg_left hY0.le (by positivity) (by nlinarith)
    have hfl : (Y : ℝ) / (3 * (P : ℝ)) - 1 < (M : ℝ) := by
      have hnat : Y < 3 * P * (M + 1) := by
        dsimp only [M]; have := Nat.lt_div_mul_add (a := Y) (b := 3 * P) (by omega); linarith
      have hR : (Y : ℝ) < 3 * (P : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hnat
      have hlt : (Y : ℝ) / (3 * (P : ℝ)) < (M : ℝ) + 1 :=
        (div_lt_iff₀ (by positivity : 0 < 3 * (P : ℝ))).mpr (by linarith)
      linarith
    exact_mod_cast (show 2 * (P : ℝ) < (M : ℝ) by linarith)
  have hM1 : 1 ≤ M := by omega
  have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hPM_hi : (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) / 3 := by
    have hnat : 3 * P * M ≤ Y := by dsimp only [M]; simpa only [mul_comm (3 * P)] using Nat.div_mul_le_self Y (3 * P)
    have hR : 3 * (P : ℝ) * (M : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
    linarith
  have hPM_lo : (333 / 1000 : ℝ) * (Y : ℝ) ≤ (P : ℝ) * (M : ℝ) := by
    have hnat : Y < 3 * P * (M + 1) := by
      dsimp only [M]; have := Nat.lt_div_mul_add (a := Y) (b := 3 * P) (by omega); linarith
    have hR : (Y : ℝ) < 3 * (P : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hnat
    have h3000R : 3000 * (P : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h3000P
    linarith
  have hn_le_2Y : n ≤ 2 * Y := by
    have : (n : ℝ) ≤ 2 * (Y : ℝ) := by linarith
    exact_mod_cast this
  -- Split shellWeightedCount into coprime and non-coprime parts
  let w4 (p₁ p₂ q₁ q₂ : ℕ) : ℝ :=
    (scaledWeight (M : ℝ) (p₂ : ℝ) * Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ)) *
      (scaledWeight (M : ℝ) (q₂ : ℝ) * Real.log (q₁ : ℝ) * Real.log (q₂ : ℝ))
  have hsplit : shellWeightedCount P M n =
      (∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
        if p₁ * p₂ + q₁ * q₂ = n ∧ (p₁ * p₂).Coprime n then w4 p₁ p₂ q₁ q₂ else 0) +
      (∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
        if p₁ * p₂ + q₁ * q₂ = n ∧ ¬ (p₁ * p₂).Coprime n then w4 p₁ p₂ q₁ q₂ else 0) := by
    unfold shellWeightedCount
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro p₁ _
    apply Finset.sum_congr rfl; intro p₂ _
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro q₂ _
    by_cases h1 : p₁ * p₂ + q₁ * q₂ = n <;> by_cases h2 : (p₁ * p₂).Coprime n <;> simp [h1, h2, w4]
  have hnc_le := (noncoprime_shell_weight_le hY100 hPlo hPhi hnlo hn_le_2Y h2PM).trans hnc_small
  have hcop_ge : (c_maj / 4) * (Y : ℝ) ≤
      ∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
        if p₁ * p₂ + q₁ * q₂ = n ∧ (p₁ * p₂).Coprime n then w4 p₁ p₂ q₁ q₂ else 0 := by
    linarith
  -- Collect all coprime quadruples with nonzero weight into a Finset Qset and map (p₁,p₂,q₁,q₂) ↦ p₁*p₂
  let Pairs := (P1Band P) ×ˢ (P2Band M)
  let Qset := (Pairs ×ˢ Pairs).filter
    (fun xy => xy.1.1 * xy.1.2 + xy.2.1 * xy.2.2 = n ∧ (xy.1.1 * xy.1.2).Coprime n ∧
      scaledWeight (M : ℝ) (xy.1.2 : ℝ) ≠ 0 ∧ scaledWeight (M : ℝ) (xy.2.2 : ℝ) ≠ 0)
  have hcop_eq_Qset :
      (∑ p₁ ∈ P1Band P, ∑ p₂ ∈ P2Band M, ∑ q₁ ∈ P1Band P, ∑ q₂ ∈ P2Band M,
        if p₁ * p₂ + q₁ * q₂ = n ∧ (p₁ * p₂).Coprime n then w4 p₁ p₂ q₁ q₂ else 0) =
      ∑ xy ∈ Qset, w4 xy.1.1 xy.1.2 xy.2.1 xy.2.2 := by
    dsimp only [Qset, Pairs]
    rw [Finset.sum_filter, Finset.sum_product]
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro p₁ _
    apply Finset.sum_congr rfl; intro p₂ _
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro q₂ _
    by_cases h1 : p₁ * p₂ + q₁ * q₂ = n ∧ (p₁ * p₂).Coprime n
    · by_cases hw1 : scaledWeight (M : ℝ) (p₂ : ℝ) = 0
      · simp [h1, hw1, w4]
      · by_cases hw2 : scaledWeight (M : ℝ) (q₂ : ℝ) = 0
        · simp [h1, hw1, hw2, w4]
        · simp [h1, hw1, hw2]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)]
  have hL0 : 0 < Real.log (2 * (Y : ℝ)) := Real.log_pos (by linarith)
  have hQset_le : (∑ xy ∈ Qset, w4 xy.1.1 xy.1.2 xy.2.1 xy.2.2) ≤ (Qset.card : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 := by
    calc
      _ ≤ ∑ _xy ∈ Qset, (Real.log (2 * (Y : ℝ))) ^ 4 := by
            apply Finset.sum_le_sum
            intro xy hxy
            have hmem := (Finset.mem_filter.mp hxy).1
            have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
            have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
            have hq1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
            have hq2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
            have hP_leY : P ≤ Y := by omega
            have hM_leY : M ≤ Y := Nat.div_le_self Y (3 * P)
            have hlog_le (p : ℕ) (hp_pr : Nat.Prime p) (hp_le : p ≤ 2 * Y) :
                Real.log (p : ℝ) ≤ Real.log (2 * (Y : ℝ)) :=
              Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (by exact_mod_cast hp_le)
            have hl1 := hlog_le xy.1.1 hp1.2 (by have := (Finset.mem_Ioc.mp hp1.1).2; omega)
            have hl2 := hlog_le xy.1.2 hp2.2 (by have := (Finset.mem_Ioc.mp hp2.1).2; omega)
            have hl3 := hlog_le xy.2.1 hq1.2 (by have := (Finset.mem_Ioc.mp hq1.1).2; omega)
            have hl4 := hlog_le xy.2.2 hq2.2 (by have := (Finset.mem_Ioc.mp hq2.1).2; omega)
            have h1nn : 0 ≤ Real.log (xy.1.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hp1.2.one_le)
            have h2nn : 0 ≤ Real.log (xy.1.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hp2.2.one_le)
            have h3nn : 0 ≤ Real.log (xy.2.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hq1.2.one_le)
            have h4nn : 0 ≤ Real.log (xy.2.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hq2.2.one_le)
            dsimp only [w4]; unfold scaledWeight
            have ha : weight ((xy.1.2 : ℝ) / (M : ℝ)) * Real.log (xy.1.1 : ℝ) * Real.log (xy.1.2 : ℝ) ≤
                (Real.log (2 * (Y : ℝ))) ^ 2 := by
              rw [mul_assoc, sq]
              exact (mul_le_of_le_one_left (mul_nonneg h1nn h2nn) (weight_range _).2).trans
                (mul_le_mul hl1 hl2 h2nn hL0.le)
            have hb : weight ((xy.2.2 : ℝ) / (M : ℝ)) * Real.log (xy.2.1 : ℝ) * Real.log (xy.2.2 : ℝ) ≤
                (Real.log (2 * (Y : ℝ))) ^ 2 := by
              rw [mul_assoc, sq]
              exact (mul_le_of_le_one_left (mul_nonneg h3nn h4nn) (weight_range _).2).trans
                (mul_le_mul hl3 hl4 h4nn hL0.le)
            have hbnn : 0 ≤ weight ((xy.2.2 : ℝ) / (M : ℝ)) * Real.log (xy.2.1 : ℝ) * Real.log (xy.2.2 : ℝ) :=
              mul_nonneg (mul_nonneg (weight_range _).1 h3nn) h4nn
            calc
              _ ≤ (Real.log (2 * (Y : ℝ))) ^ 2 * (Real.log (2 * (Y : ℝ))) ^ 2 := mul_le_mul ha hb hbnn (sq_nonneg _)
              _ = (Real.log (2 * (Y : ℝ))) ^ 4 := by ring
      _ = (Qset.card : ℝ) * (Real.log (2 * (Y : ℝ))) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Map xy ∈ Qset injectively into (I.filter (good ∧ P < minFac ≤ 2*P)) via xy ↦ xy.1.1 * xy.1.2
  let I := Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let Z₁ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let good := fun u : ℕ => u.Coprime n ∧ Z₁ < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
    u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac
  have hmap_inj : Set.InjOn (fun xy : (ℕ × ℕ) × (ℕ × ℕ) => xy.1.1 * xy.1.2) (Qset : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro a ha b hb heq
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    dsimp only at heq
    have h1eq : a.1 = b.1 := semiprime_pair_inj h2PM (Finset.mem_product.mp ha'.1).1 (Finset.mem_product.mp hb'.1).1 heq
    have h2prod : a.2.1 * a.2.2 = b.2.1 * b.2.2 := by have := ha'.2.1; have := hb'.2.1; omega
    have h2eq : a.2 = b.2 := semiprime_pair_inj h2PM (Finset.mem_product.mp ha'.1).2 (Finset.mem_product.mp hb'.1).2 h2prod
    exact Prod.ext h1eq h2eq
  have hmap_sub : Qset.image (fun xy => xy.1.1 * xy.1.2) ⊆
      I.filter (fun u => good u ∧ P < u.minFac ∧ u.minFac ≤ 2 * P) := by
    intro u hu
    obtain ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, hxy, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hmem, hsum_n, hcop, hw1, hw2⟩ := Finset.mem_filter.mp hxy
    dsimp only at hsum_n hcop hw1 hw2
    have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).1
    have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
    have hq1 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
    have hq2 := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    have hp1_lo : P < p₁ := (Finset.mem_Ioc.mp hp1.1).1
    have hp1_hi : p₁ ≤ 102 * P / 100 := (Finset.mem_Ioc.mp hp1.1).2
    have hq1_lo : P < q₁ := (Finset.mem_Ioc.mp hq1.1).1
    have hq1_hi : q₁ ≤ 102 * P / 100 := (Finset.mem_Ioc.mp hq1.1).2
    have hp2_lo : M < p₂ := (Finset.mem_Ioc.mp hp2.1).1
    have hq2_lo : M < q₂ := (Finset.mem_Ioc.mp hq2.1).1
    have hsub_n : n - p₁ * p₂ = q₁ * q₂ := by omega
    -- Support of weight: 17/16 < p₂/M < 31/16
    have hp2_supp : (17 / 16 : ℝ) * (M : ℝ) < (p₂ : ℝ) ∧ (p₂ : ℝ) < (31 / 16 : ℝ) * (M : ℝ) := by
      have hne : weight ((p₂ : ℝ) / (M : ℝ)) ≠ 0 := hw1
      have h1 : ¬ ((p₂ : ℝ) / (M : ℝ) ≤ 17 / 16 ∨ 31 / 16 ≤ (p₂ : ℝ) / (M : ℝ)) :=
        fun h => hne (weight_zero h)
      have ⟨hgt, hlt⟩ := not_or.mp h1
      exact ⟨(lt_div_iff₀ hM0).mp (lt_of_not_ge hgt), (div_lt_iff₀ hM0).mp (lt_of_not_ge hlt)⟩
    have hu_in_I : p₁ * p₂ ∈ I := by
      have hp1R_lo : (P : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_lo.le
      have hp1R_hi : (p₁ : ℝ) ≤ (102 / 100 : ℝ) * (P : ℝ) := by
        have hnat : 100 * p₁ ≤ 102 * P := by omega
        have hR : 100 * (p₁ : ℝ) ≤ 102 * (P : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hloR : ((n : ℝ) + 2) / 3 ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
        have h1 : (17 / 16 : ℝ) * ((P : ℝ) * (M : ℝ)) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
          have := mul_le_mul hp1R_lo hp2_supp.1.le (by positivity) (by positivity)
          linarith only [this]
        have hY100R : (100000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
        linarith only [h1, hPM_lo, hnhi, hY100R]
      have hhiR : (p₁ : ℝ) * (p₂ : ℝ) ≤ 2 * (n : ℝ) / 3 - 1 := by
        have h1 : (p₁ : ℝ) * (p₂ : ℝ) ≤ (102 / 100 : ℝ) * (31 / 16 : ℝ) * ((P : ℝ) * (M : ℝ)) := by
          have := mul_le_mul hp1R_hi hp2_supp.2.le (Nat.cast_nonneg p₂) (by positivity)
          linarith only [this]
        have hY100R : (100000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY100
        have hnR : (Y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnlo
        linarith only [h1, hPM_hi, hY100R, hnR]
      have hloN : (n + 2) / 3 ≤ p₁ * p₂ := by
        have h1 : (n : ℝ) + 2 ≤ 3 * ((p₁ * p₂ : ℕ) : ℝ) := by push_cast; linarith only [hloR]
        have h2 : n + 2 ≤ 3 * (p₁ * p₂) := by exact_mod_cast h1
        omega
      have hhiN : p₁ * p₂ ≤ 2 * n / 3 := by
        have h1 : 3 * ((p₁ * p₂ : ℕ) : ℝ) + 3 ≤ 2 * (n : ℝ) := by push_cast; linarith only [hhiR]
        have h2 : 3 * (p₁ * p₂) + 3 ≤ 2 * n := by exact_mod_cast h1
        omega
      exact Finset.mem_Icc.mpr ⟨hloN, hhiN⟩
    have hZ1_lt_P : Z₁ < P := by
      have h1 : (Z₁ : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      have h2 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ (2 * (Y : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn_le_2Y) (by norm_num)
      have h3 : (Z₁ : ℝ) < (P : ℝ) := h1.trans_lt (h2.trans_lt (hcube_r.trans_le hPlo))
      exact_mod_cast h3
    have hPM_lt : P < M := by dsimp only [M] at h2PM ⊢; omega
    have hmin_u : (p₁ * p₂).minFac = p₁ := prime_mul_minFac hp1.2 hp2.2 (by omega)
    have hmin_v : (q₁ * q₂).minFac = q₁ := prime_mul_minFac hq1.2 hq2.2 (by omega)
    refine Finset.mem_filter.mpr ⟨hu_in_I, ⟨hcop, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [hsub_n]
      exact prod_four_primes_minFac_ge hp1.2 hp2.2 hq1.2 hq2.2
        (hZ1_lt_P.trans hp1_lo) (hZ1_lt_P.trans (hPM_lt.trans hp2_lo))
        (hZ1_lt_P.trans hq1_lo) (hZ1_lt_P.trans (hPM_lt.trans hq2_lo))
    · exact prime_mul_primeFactorsList_length hp1.2 hp2.2
    · rw [hsub_n]; exact prime_mul_primeFactorsList_length hq1.2 hq2.2
    · rw [hsub_n, hmin_u, hmin_v]; omega
    · rw [hsub_n, hmin_u, hmin_v]; omega
    · rw [hmin_u]; exact hp1_lo
    · rw [hmin_u]; omega
  have hcard_le : Qset.card ≤ (I.filter (fun u => good u ∧ P < u.minFac ∧ u.minFac ≤ 2 * P)).card := by
    rw [← Finset.card_image_of_injOn hmap_inj]
    exact Finset.card_le_card hmap_sub
  have hQ_lower : (c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4 ≤ (Qset.card : ℝ) := by
    rw [div_le_iff₀ (pow_pos hL0 4)]
    rw [hcop_eq_Qset] at hcop_ge
    exact hcop_ge.trans hQset_le
  exact hQ_lower.trans (by exact_mod_cast hcard_le)

private theorem log_power_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ 1 ≤ C * x ^ ε :=
  GoldbachSpectralGeometry.log_power_le_small_power 1 hε

end MainAssembly

end FareyMatchedProof

set_option maxHeartbeats 1200000 in
/-- Power-saving exceptional set for reflected cube-root-rough semiprimes
with matched least prime factors (L-goldbach-farey-matched-semiprime-cofactors). -/
theorem Conjectures.Goldbach.FareyMatchedSemiprimeCofactors :
by
  classical
  exact let I := fun n : ℕ => Finset.Icc ((n+2)/3) ((2*n)/3); let P := fun z : ℕ => (Finset.Icc 2 z).filter Nat.Prime; let V := fun n z : ℕ => ((I n).card:ℝ)*(n.totient:ℝ)/n * ∏ p ∈ (P z).filter (fun p => ¬ p ∣ n), (1-2/(p:ℝ)); let S := fun n z : ℕ => ((I n).filter (fun u => u.Coprime n ∧ z < (u*(n-u)).minFac)).card; let Z₁ := fun n : ℕ => ⌊(n:ℝ)^(1/3:ℝ)⌋₊; let B := fun X : ℕ => (Finset.Icc X (2*X)).filter Even; let good := fun n u : ℕ => u.Coprime n ∧ (Z₁ n) < (u*(n-u)).minFac ∧ u.primeFactorsList.length=2 ∧ (n-u).primeFactorsList.length=2 ∧ u.minFac ≤ 2*(n-u).minFac ∧ (n-u).minFac ≤ 2*u.minFac; ∃ κ δ : ℝ, 0 < κ ∧ 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X ≥ T, (((B X).filter (fun n => (((I n).filter (good n)).card:ℝ) < κ*(n:ℝ)/(Real.log (n:ℝ))^3)).card:ℝ) ≤ (X:ℝ)^(1-δ) := by
  classical
  dsimp only
  obtain ⟨η, c_maj, hη, hη_sm, hc_maj, Y₂, hExc⟩ := FareyMatchedProof.shell_exceptional_count
  obtain ⟨Y₃, hGood⟩ := FareyMatchedProof.good_count_in_shell_lower hc_maj
  let κ : ℝ := c_maj / 40960
  let δ : ℝ := η / 4
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith
  -- Choose eventual threshold T on X
  have hX_ev : ∀ᶠ X : ℕ in Filter.atTop,
      max (max Y₂ Y₃) 100000 ≤ X ∧
      100 ≤ Real.log (X : ℝ) ∧
      (1 / 16 : ℝ) * Real.log (X : ℝ) - Real.log 16 ≥ (1 / 20 : ℝ) * Real.log (3 * (X : ℝ)) ∧
      102 * (2 * Real.log (3 * (X : ℝ)) + 2) * (3 : ℝ) ^ (1 - η / 2) ≤ (X : ℝ) ^ (η / 4) := by
    have h1 : ∀ᶠ X : ℕ in Filter.atTop, max (max Y₂ Y₃) 100000 ≤ X := Filter.eventually_ge_atTop _
    have h2 : ∀ᶠ X : ℕ in Filter.atTop, (100 : ℝ) ≤ Real.log (X : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
    have h3 : ∀ᶠ X : ℕ in Filter.atTop,
        (1 / 20 : ℝ) * Real.log (3 * (X : ℝ)) ≤ (1 / 16 : ℝ) * Real.log (X : ℝ) - Real.log 16 := by
      filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1000 : ℝ),
        Filter.eventually_ge_atTop (1 : ℕ)] with X hlog hX1
      dsimp only [Function.comp_apply] at hlog
      have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      rw [Real.log_mul (by norm_num) hX0.ne']
      have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h3e
      have hlog16 : Real.log (16 : ℝ) ≤ 4 := by
        have h16e : (16 : ℝ) ≤ Real.exp 4 := by
          have h1 := Real.exp_one_gt_d9
          have h2 : (4 : ℝ) ≤ Real.exp 2 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
          rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h16e
      linarith only [hlog, hlog3, hlog16]
    have h4 : ∀ᶠ X : ℕ in Filter.atTop,
        102 * (2 * Real.log (3 * (X : ℝ)) + 2) * (3 : ℝ) ^ (1 - η / 2) ≤ (X : ℝ) ^ (η / 4) := by
      obtain ⟨Cl, hCl, hCl_le⟩ := FareyMatchedProof.log_power_one_le (show 0 < η / 8 by positivity)
      have hlim : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (η / 8)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by positivity : 0 < η / 8)).comp tendsto_natCast_atTop_atTop
      filter_upwards [hlim.eventually_ge_atTop (102 * 2 * (3 : ℝ) * (3 : ℝ) * Cl), Filter.eventually_ge_atTop (2 : ℕ)] with X hXCl hX2
      have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have h3r1 : (3 : ℝ) ^ (1 - η / 2) ≤ 3 := by
        calc
          (3 : ℝ) ^ (1 - η / 2) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3
      have h3r2 : (3 : ℝ) ^ (η / 8) ≤ 3 := by
        calc
          (3 : ℝ) ^ (η / 8) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 3 := Real.rpow_one 3
      have hlg : 2 * Real.log (3 * (X : ℝ)) + 2 ≤ 2 * (Cl * (3 * (X : ℝ)) ^ (η / 8)) := by
        have hX2R : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2
        have h1 := hCl_le (3 * (X : ℝ)) (by linarith only [hX2R])
        rw [pow_one] at h1
        linarith only [h1]
      calc
        102 * (2 * Real.log (3 * (X : ℝ)) + 2) * (3 : ℝ) ^ (1 - η / 2)
            ≤ 102 * (2 * (Cl * (3 * (X : ℝ)) ^ (η / 8))) * 3 := by gcongr
        _ = (102 * 2 * 3 * (3 : ℝ) ^ (η / 8) * Cl) * (X : ℝ) ^ (η / 8) := by
              rw [Real.mul_rpow (by norm_num) hX0.le]; ring
        _ ≤ (102 * 2 * 3 * 3 * Cl) * (X : ℝ) ^ (η / 8) := by gcongr
        _ ≤ (X : ℝ) ^ (η / 8) * (X : ℝ) ^ (η / 8) := mul_le_mul_of_nonneg_right hXCl (by positivity)
        _ = (X : ℝ) ^ (η / 4) := by rw [← Real.rpow_add hX0]; congr 1; ring
    filter_upwards [h1, h2, h3, h4] with X a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hX_ev
  refine ⟨κ, δ, hκ, hδ, hδ1, T, ?_⟩
  intro X hX
  obtain ⟨hXmin, hlogX100, hshell_cnt_ineq, hunion_small⟩ := hT X hX
  have hX100 : 100000 ≤ X := (le_max_right _ _).trans hXmin
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  let I := fun n : ℕ => Finset.Icc ((n + 2) / 3) ((2 * n) / 3)
  let Z₁ := fun n : ℕ => ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let B := (Finset.Icc X (2 * X)).filter Even
  let good := fun n u : ℕ => u.Coprime n ∧ Z₁ n < (u * (n - u)).minFac ∧
    u.primeFactorsList.length = 2 ∧ (n - u).primeFactorsList.length = 2 ∧
    u.minFac ≤ 2 * (n - u).minFac ∧ (n - u).minFac ≤ 2 * u.minFac
  let Exc := B.filter (fun n => (((I n).filter (good n)).card : ℝ) < κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 3)
  -- Cover [X, 2*X] by 102 linear sub-intervals Y_j = X + j * (X / 100)
  let Ysub (j : ℕ) : ℕ := X + j * (X / 100)
  let klo (Y : ℕ) : ℕ := Nat.log 2 ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ + 1
  let khi (Y : ℕ) : ℕ := Nat.log 2 ⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊
  let BadShell (Y k : ℕ) : Finset ℕ :=
    ((Finset.Icc Y ⌊(101 / 100 : ℝ) * (Y : ℝ)⌋₊).filter Even).filter
      (fun n => FareyMatchedProof.shellWeightedCount (2 ^ k) (Y / (3 * 2 ^ k)) n < (c_maj / 2) * (Y : ℝ))
  let AllBad : Finset ℕ :=
    (Finset.range 102).biUnion (fun j => (Finset.Icc (klo (Ysub j)) (khi (Ysub j))).biUnion (fun k => BadShell (Ysub j) k))
  have hYsub_bounds (j : ℕ) (hj : j ∈ Finset.range 102) : X ≤ Ysub j ∧ Ysub j ≤ 3 * X := by
    have hjlt : j < 102 := Finset.mem_range.mp hj
    dsimp only [Ysub]
    constructor
    · omega
    · have hdiv : X / 100 ≤ X / 100 := le_rfl
      have hmul : j * (X / 100) ≤ 102 * (X / 100) := Nat.mul_le_mul_right _ hjlt.le
      omega
  have hPk_bounds (Y k : ℕ) (hYX : X ≤ Y) (hk : k ∈ Finset.Icc (klo Y) (khi Y)) :
      (Y : ℝ) ^ (3 / 8 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ∧ ((2 ^ k : ℕ) : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) := by
    have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    constructor
    · have hceil : (Y : ℝ) ^ (3 / 8 : ℝ) ≤ (⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hpow : ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ < 2 ^ (klo Y) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hmono : 2 ^ (klo Y) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
      have hR : (⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (hpow.le.trans hmono)
      exact hceil.trans hR
    · have hfloor_pos : 0 < ⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ := by
        have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
        exact Nat.le_floor h1
      have hpow : 2 ^ k ≤ 2 ^ (khi Y) := Nat.pow_le_pow_right (by decide) hk2
      have hlog : 2 ^ (khi Y) ≤ ⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ := Nat.pow_log_le_self 2 hfloor_pos.ne'
      have hR : ((2 ^ k : ℕ) : ℝ) ≤ (⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ : ℝ) := by exact_mod_cast (hpow.trans hlog)
      exact hR.trans (Nat.floor_le (by positivity))
  -- Step 1: Show Exc ⊆ AllBad
  have hExc_sub : Exc ⊆ AllBad := by
    intro n hn
    obtain ⟨hnB, hn_small⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnIcc, heven⟩ := Finset.mem_filter.mp hnB
    have hn_lo : X ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hn_hi : n ≤ 2 * X := (Finset.mem_Icc.mp hnIcc).2
    have hstep_pos : 0 < X / 100 := by omega
    let j : ℕ := (n - X) / (X / 100)
    have hj_mem : j ∈ Finset.range 102 := by
      refine Finset.mem_range.mpr ?_
      dsimp only [j]
      rw [Nat.div_lt_iff_lt_mul hstep_pos]
      omega
    let Y := Ysub j
    have hY_lo_X : X ≤ Y := (hYsub_bounds j hj_mem).1
    have hY_hi_3X : Y ≤ 3 * X := (hYsub_bounds j hj_mem).2
    have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hY_n_lo : Y ≤ n := by
      dsimp only [Y, Ysub, j]
      have := Nat.div_mul_le_self (n - X) (X / 100)
      omega
    have hY_n_hi : (n : ℝ) ≤ 101 / 100 * (Y : ℝ) := by
      have hnat : n < Y + X / 100 := by
        dsimp only [Y, Ysub, j]
        have hlt_div := Nat.lt_div_mul_add (a := n - X) (b := X / 100) hstep_pos
        omega
      have h1 : 100 * n ≤ 101 * Y := by omega
      have hR : 100 * (n : ℝ) ≤ 101 * (Y : ℝ) := by exact_mod_cast h1
      linarith only [hR]
    -- If n were not in AllBad, then n avoids BadShell Y k for every k ∈ Icc (klo Y) (khi Y)
    by_contra hnot
    have hgood_all : ∀ k ∈ Finset.Icc (klo Y) (khi Y),
        (c_maj / 2) * (Y : ℝ) ≤ FareyMatchedProof.shellWeightedCount (2 ^ k) (Y / (3 * 2 ^ k)) n := by
      intro k hk
      by_contra hlt
      push Not at hlt
      apply hnot
      refine Finset.mem_biUnion.mpr ⟨j, hj_mem, Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hY_n_lo, ?_⟩, heven⟩, hlt⟩
      exact Nat.le_floor hY_n_hi
    -- Sum lower bounds over pairwise disjoint dyadic shells k ∈ Icc (klo Y) (khi Y)
    let ShellGood (k : ℕ) : Finset ℕ :=
      (I n).filter (fun u => good n u ∧ 2 ^ k < u.minFac ∧ u.minFac ≤ 2 * 2 ^ k)
    have hdisj_shells : (Finset.Icc (klo Y) (khi Y) : Set ℕ).PairwiseDisjoint ShellGood := by
      intro k₁ _ k₂ _ hne
      change Disjoint (ShellGood k₁) (ShellGood k₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      have h1 := (Finset.mem_filter.mp hu₁).2.2
      have h2 := (Finset.mem_filter.mp hu₂).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpow : 2 * 2 ^ k₁ ≤ 2 ^ k₂ := by
          rw [show 2 * 2 ^ k₁ = 2 ^ (k₁ + 1) by ring]
          exact Nat.pow_le_pow_right (by decide) hlt
        omega
      · have hpow : 2 * 2 ^ k₂ ≤ 2 ^ k₁ := by
          rw [show 2 * 2 ^ k₂ = 2 ^ (k₂ + 1) by ring]
          exact Nat.pow_le_pow_right (by decide) hgt
        omega
    have hunion_sub : (Finset.Icc (klo Y) (khi Y)).biUnion ShellGood ⊆ (I n).filter (good n) := by
      intro u hu
      obtain ⟨k, _, huk⟩ := Finset.mem_biUnion.mp hu
      have hm := Finset.mem_filter.mp huk
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    have hcard_sum : (∑ k ∈ Finset.Icc (klo Y) (khi Y), ((ShellGood k).card : ℝ)) ≤
        (((I n).filter (good n)).card : ℝ) := by
      have hnat : (∑ k ∈ Finset.Icc (klo Y) (khi Y), (ShellGood k).card) ≤ ((I n).filter (good n)).card := by
        rw [← Finset.card_biUnion hdisj_shells]
        exact Finset.card_le_card hunion_sub
      exact_mod_cast hnat
    -- Lower bound the number of dyadic shells: card (Icc (klo Y) (khi Y)) >= (1/20) * log Y
    have hshell_card_ge : (1 / 20 : ℝ) * Real.log (Y : ℝ) ≤ ((Finset.Icc (klo Y) (khi Y)).card : ℝ) := by
      have hY_38 : (1 : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
      have hY_716 : (4 : ℝ) ≤ (Y : ℝ) ^ (7 / 16 : ℝ) := by
        have hY100 : (100000 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 100000 ≤ Y by omega)
        have h4 : (4 : ℝ) ^ 16 ≤ (Y : ℝ) ^ 7 :=
          (by norm_num : (4 : ℝ) ^ 16 ≤ (100000 : ℝ) ^ 7).trans (pow_le_pow_left₀ (by norm_num) hY100 7)
        have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (4 : ℝ) ^ 16) h4 (by norm_num : (0 : ℝ) ≤ 1 / 16)
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4), ← Real.rpow_natCast_mul hY0.le] at hp
        norm_num at hp
        exact hp
      have h2lo : ((2 ^ (klo Y) : ℕ) : ℝ) ≤ 4 * (Y : ℝ) ^ (3 / 8 : ℝ) := by
        have h1 : 2 ^ (klo Y) = 2 * 2 ^ (Nat.log 2 ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊) := by
          dsimp only [klo]; rw [pow_succ']
        have hceil_pos : 0 < ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have h2 : 2 ^ (Nat.log 2 ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊) ≤ ⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ :=
          Nat.pow_log_le_self 2 hceil_pos.ne'
        have h3 : (⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ : ℝ) ≤ (Y : ℝ) ^ (3 / 8 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h4 : ((2 ^ (klo Y) : ℕ) : ℝ) ≤ 2 * (⌈(Y : ℝ) ^ (3 / 8 : ℝ)⌉₊ : ℝ) := by
          rw [h1]; push_cast; exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by norm_num)
        linarith only [hY_38, h3, h4]
      have h2hi : (1 / 4 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ) ≤ ((2 ^ (khi Y) : ℕ) : ℝ) := by
        have h1 : ⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ < 2 ^ (khi Y + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
        have h2 : (Y : ℝ) ^ (7 / 16 : ℝ) - 1 < (⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        have h3 : (⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ : ℝ) ≤ 2 * ((2 ^ (khi Y) : ℕ) : ℝ) := by
          have : ⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ ≤ 2 * 2 ^ (khi Y) := by
            have := h1.le; rw [pow_succ'] at this; exact this
          exact_mod_cast this
        linarith only [hY_716, h2, h3]
      have hratio : (1 / 16 : ℝ) * (Y : ℝ) ^ (1 / 16 : ℝ) ≤ ((2 ^ (khi Y) : ℕ) : ℝ) / ((2 ^ (klo Y) : ℕ) : ℝ) := by
        have h1 : (Y : ℝ) ^ (7 / 16 : ℝ) / (Y : ℝ) ^ (3 / 8 : ℝ) = (Y : ℝ) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_sub hY0]; norm_num
        rw [← h1]
        calc
          (1 / 16 : ℝ) * ((Y : ℝ) ^ (7 / 16 : ℝ) / (Y : ℝ) ^ (3 / 8 : ℝ))
              = ((1 / 4 : ℝ) * (Y : ℝ) ^ (7 / 16 : ℝ)) / (4 * (Y : ℝ) ^ (3 / 8 : ℝ)) := by ring
          _ ≤ ((2 ^ (khi Y) : ℕ) : ℝ) / ((2 ^ (klo Y) : ℕ) : ℝ) :=
                div_le_div₀ (by positivity) h2hi (by positivity) h2lo
      have hlog_ratio : (1 / 16 : ℝ) * Real.log (Y : ℝ) - Real.log 16 ≤
          (((khi Y : ℝ) - (klo Y : ℝ)) * Real.log 2) := by
        have hlg := Real.log_le_log (by positivity) hratio
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by norm_num) (by norm_num),
          Real.log_div (by positivity) (by positivity), Real.log_one, Real.log_rpow hY0,
          Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hlg
        linarith only [hlg]
      have hlogX_le_Y : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hX0 (by exact_mod_cast hY_lo_X)
      have hlogY_le_3X : Real.log (Y : ℝ) ≤ Real.log (3 * (X : ℝ)) := Real.log_le_log hY0 (by exact_mod_cast hY_hi_3X)
      have hle_kl : klo Y ≤ khi Y := by
        have hpos_diff : 0 < ((khi Y : ℝ) - (klo Y : ℝ)) * Real.log 2 := by
          have hlog3X : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith only [hX1])
          linarith only [hlog_ratio, hshell_cnt_ineq, hlogX_le_Y, hlog3X]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hdiff_pos : 0 < (khi Y : ℝ) - (klo Y : ℝ) := by nlinarith only [hpos_diff, hlog2_pos]
        have hklo_le : (klo Y : ℝ) ≤ (khi Y : ℝ) := sub_nonneg.mp hdiff_pos.le
        exact_mod_cast hklo_le
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
      have hcard_eq : ((Finset.Icc (klo Y) (khi Y)).card : ℝ) = (khi Y : ℝ) - (klo Y : ℝ) + 1 := by
        rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
      have hdiff_nn : 0 ≤ (khi Y : ℝ) - (klo Y : ℝ) := by
        have : (klo Y : ℝ) ≤ (khi Y : ℝ) := by exact_mod_cast hle_kl
        linarith only [this]
      nlinarith only [hlog_ratio, hshell_cnt_ineq, hlogX_le_Y, hlogY_le_3X, hlog2_le1, hdiff_nn, hcard_eq]
    have hY_ge_Y3 : Y₃ ≤ Y := ((le_max_right Y₂ Y₃).trans ((le_max_left _ _).trans hXmin)).trans hY_lo_X
    have hsum_lower :
        ((Finset.Icc (klo Y) (khi Y)).card : ℝ) * ((c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4) ≤
          (((I n).filter (good n)).card : ℝ) := by
      calc
        _ = ∑ _k ∈ Finset.Icc (klo Y) (khi Y), ((c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Icc (klo Y) (khi Y), ((ShellGood k).card : ℝ) := by
              apply Finset.sum_le_sum
              intro k hk
              obtain ⟨hlo, hhi⟩ := hPk_bounds Y k hY_lo_X hk
              exact hGood Y hY_ge_Y3 (2 ^ k) hlo hhi n hY_n_lo hY_n_hi (hgood_all k hk)
        _ ≤ (((I n).filter (good n)).card : ℝ) := hcard_sum
    -- Compare to κ * n / (log n)^3
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by
      have h1 : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hX0 (by exact_mod_cast hY_lo_X)
      linarith only [hlogX100, h1]
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have h1 : Real.log (Y : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hY0 (by exact_mod_cast hY_n_lo)
      linarith only [hlogY_pos, h1]
    have hlog2Y_le : Real.log (2 * (Y : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      have h1 : Real.log (2 * (Y : ℝ)) = Real.log 2 + Real.log (Y : ℝ) := Real.log_mul (by norm_num) hY0.ne'
      have h2 : Real.log (Y : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hY0 (by exact_mod_cast hY_n_lo)
      have h3 : Real.log 2 ≤ Real.log (n : ℝ) := by
        have h21 : Real.log (2 : ℝ) ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        have hX_le_Y : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hX0 (by exact_mod_cast hY_lo_X)
        linarith only [h21, hlogX100, hX_le_Y, h2]
      linarith only [h1, h2, h3]
    have hlogn_le_2Y : Real.log (n : ℝ) ≤ 2 * Real.log (Y : ℝ) := by
      have h1 : (n : ℝ) ≤ 2 * (Y : ℝ) := by linarith only [hY_n_hi, hY0]
      have h2 : Real.log (n : ℝ) ≤ Real.log (2 * (Y : ℝ)) := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) h1
      rw [Real.log_mul (by norm_num) hY0.ne'] at h2
      have h3 : Real.log (2 : ℝ) ≤ Real.log (Y : ℝ) := by
        have h21 : Real.log (2 : ℝ) ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact (Real.log_le_iff_le_exp (by norm_num)).mpr this
        have hX_le_Y : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := Real.log_le_log hX0 (by exact_mod_cast hY_lo_X)
        linarith only [h21, hlogX100, hX_le_Y]
      linarith only [h2, h3]
    have hn_le_2Y_R : (n : ℝ) ≤ 2 * (Y : ℝ) := by linarith only [hY_n_hi, hY0]
    have hfinal_ge : κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 ≤ (((I n).filter (good n)).card : ℝ) := by
      have hlog2Y_pos : 0 < Real.log (2 * (Y : ℝ)) := by
        have hle := Real.log_le_log hY0 (by linarith only [hY0] : (Y : ℝ) ≤ 2 * (Y : ℝ))
        linarith only [hlogY_pos, hle]
      calc
        κ * (n : ℝ) / (Real.log (n : ℝ)) ^ 3
            = (c_maj / 40960) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := rfl
        _ ≤ (1 / 20 : ℝ) * (Real.log (n : ℝ) / 2) * ((c_maj / 4) * ((n : ℝ) / 2) / (2 * Real.log (n : ℝ)) ^ 4) := by
              have heq : (1 / 20 : ℝ) * (Real.log (n : ℝ) / 2) * ((c_maj / 4) * ((n : ℝ) / 2) / (2 * Real.log (n : ℝ)) ^ 4) =
                  (c_maj / 5120) * (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
                field_simp [hlogn_pos.ne']; ring
              rw [heq]
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
              nlinarith only [hc_maj, hn0]
        _ ≤ (1 / 20 : ℝ) * Real.log (Y : ℝ) * ((c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4) := by
              have h1 : Real.log (n : ℝ) / 2 ≤ Real.log (Y : ℝ) := by linarith only [hlogn_le_2Y]
              have h2 : (n : ℝ) / 2 ≤ (Y : ℝ) := by linarith only [hn_le_2Y_R]
              have h3 : (Real.log (2 * (Y : ℝ))) ^ 4 ≤ (2 * Real.log (n : ℝ)) ^ 4 :=
                pow_le_pow_left₀ hlog2Y_pos.le hlog2Y_le 4
              have h4 : (c_maj / 4) * ((n : ℝ) / 2) / (2 * Real.log (n : ℝ)) ^ 4 ≤
                  (c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4 :=
                div_le_div₀ (by positivity) (by gcongr) (pow_pos hlog2Y_pos 4) h3
              exact mul_le_mul (by gcongr) h4 (by positivity) (by positivity)
        _ ≤ ((Finset.Icc (klo Y) (khi Y)).card : ℝ) * ((c_maj / 4) * (Y : ℝ) / (Real.log (2 * (Y : ℝ))) ^ 4) :=
              mul_le_mul_of_nonneg_right hshell_card_ge (by positivity)
        _ ≤ (((I n).filter (good n)).card : ℝ) := hsum_lower
    linarith only [hn_small, hfinal_ge]
  -- Step 2: Bound AllBad.card <= X^(1 - δ)
  have hBad_card : (AllBad.card : ℝ) ≤ (X : ℝ) ^ (1 - δ) := by
    have hY_card (j : ℕ) (hj : j ∈ Finset.range 102) :
        (((Finset.Icc (klo (Ysub j)) (khi (Ysub j))).biUnion (fun k => BadShell (Ysub j) k)).card : ℝ) ≤
          (2 * Real.log (3 * (X : ℝ)) + 2) * (3 * (X : ℝ)) ^ (1 - η / 2) := by
      let Y := Ysub j
      have hY_lo : X ≤ Y := (hYsub_bounds j hj).1
      have hY_hi : Y ≤ 3 * X := (hYsub_bounds j hj).2
      have hY_ge_Y2 : Y₂ ≤ Y := ((le_max_left Y₂ Y₃).trans ((le_max_left _ _).trans hXmin)).trans hY_lo
      have hY0 : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
      have hcard_shells : ((Finset.Icc (klo Y) (khi Y)).card : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) + 2 := by
        have hle1 : (Finset.Icc (klo Y) (khi Y)).card ≤ khi Y + 1 := by rw [Nat.card_Icc]; omega
        have hkhi_le : khi Y ≤ Nat.log 2 (3 * X) := by
          apply Nat.log_mono_right
          have h1 : (⌊(Y : ℝ) ^ (7 / 16 : ℝ)⌋₊ : ℝ) ≤ (3 * (X : ℝ)) := by
            have h2 : (Y : ℝ) ^ (7 / 16 : ℝ) ≤ (Y : ℝ) := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num : (7 / 16 : ℝ) ≤ 1)
            have h3 : (Y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hY_hi
            exact (Nat.floor_le (by positivity)).trans (h2.trans h3)
          exact_mod_cast h1
        have hlog2 : (Nat.log 2 (3 * X) : ℝ) ≤ Real.log (3 * (X : ℝ)) / Real.log 2 := by
          rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
          have hpow : (2 : ℝ) ^ (Nat.log 2 (3 * X)) ≤ 3 * (X : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : 3 * X ≠ 0)
          have hlg := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at hlg
        have h2inv : 1 / Real.log 2 ≤ 2 := by
          rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
          linarith [Real.log_two_gt_d9]
        have hlog3X_nn : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg (by linarith only [hX1])
        have hnat : (Nat.log 2 (3 * X) : ℝ) ≤ 2 * Real.log (3 * (X : ℝ)) := by
          calc
            (Nat.log 2 (3 * X) : ℝ) ≤ Real.log (3 * (X : ℝ)) / Real.log 2 := hlog2
            _ = Real.log (3 * (X : ℝ)) * (1 / Real.log 2) := by ring
            _ ≤ Real.log (3 * (X : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2inv hlog3X_nn
            _ = 2 * Real.log (3 * (X : ℝ)) := by ring
        calc
          ((Finset.Icc (klo Y) (khi Y)).card : ℝ) ≤ (khi Y : ℝ) + 1 := by exact_mod_cast hle1
          _ ≤ (Nat.log 2 (3 * X) : ℝ) + 1 := by gcongr
          _ ≤ 2 * Real.log (3 * (X : ℝ)) + 2 := by linarith only [hnat]
      have hbi : (((Finset.Icc (klo Y) (khi Y)).biUnion (fun k => BadShell Y k)).card : ℝ) ≤
          ∑ k ∈ Finset.Icc (klo Y) (khi Y), ((BadShell Y k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc
        _ ≤ ∑ k ∈ Finset.Icc (klo Y) (khi Y), ((BadShell Y k).card : ℝ) := hbi
        _ ≤ ∑ _k ∈ Finset.Icc (klo Y) (khi Y), (3 * (X : ℝ)) ^ (1 - η / 2) := by
              apply Finset.sum_le_sum
              intro k hk
              obtain ⟨hlo, hhi⟩ := hPk_bounds Y k hY_lo hk
              have hb := hExc Y hY_ge_Y2 (2 ^ k) hlo hhi
              refine hb.trans (Real.rpow_le_rpow hY0.le (by exact_mod_cast hY_hi) (by linarith only [hη, hη_sm]))
        _ = ((Finset.Icc (klo Y) (khi Y)).card : ℝ) * (3 * (X : ℝ)) ^ (1 - η / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * Real.log (3 * (X : ℝ)) + 2) * (3 * (X : ℝ)) ^ (1 - η / 2) :=
              mul_le_mul_of_nonneg_right hcard_shells (by positivity)
    have hbi_all : (AllBad.card : ℝ) ≤
        ∑ j ∈ Finset.range 102,
          (((Finset.Icc (klo (Ysub j)) (khi (Ysub j))).biUnion (fun k => BadShell (Ysub j) k)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      (AllBad.card : ℝ)
          ≤ ∑ _j ∈ Finset.range 102, ((2 * Real.log (3 * (X : ℝ)) + 2) * (3 * (X : ℝ)) ^ (1 - η / 2)) :=
            hbi_all.trans (Finset.sum_le_sum hY_card)
      _ = 102 * ((2 * Real.log (3 * (X : ℝ)) + 2) * ((3 : ℝ) ^ (1 - η / 2) * (X : ℝ) ^ (1 - η / 2))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.mul_rpow (by norm_num) hX0.le, Nat.cast_ofNat]
      _ = (102 * (2 * Real.log (3 * (X : ℝ)) + 2) * (3 : ℝ) ^ (1 - η / 2)) * (X : ℝ) ^ (1 - η / 2) := by ring
      _ ≤ (X : ℝ) ^ (η / 4) * (X : ℝ) ^ (1 - η / 2) :=
            mul_le_mul_of_nonneg_right hunion_small (by positivity)
      _ = (X : ℝ) ^ (1 - δ) := by
            rw [← Real.rpow_add hX0]; dsimp only [δ]; congr 1; ring
  have hExc_le_Bad : (Exc.card : ℝ) ≤ (AllBad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hExc_sub
  exact hExc_le_Bad.trans hBad_card
