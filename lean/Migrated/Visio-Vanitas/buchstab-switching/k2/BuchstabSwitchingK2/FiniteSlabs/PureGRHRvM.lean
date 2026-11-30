import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RightHalfPlaneLandau
import BuchstabSwitchingK2.External.SmoothExplicitFormula.RectangleResidueMultiplicity
import BuchstabSwitchingK2.FiniteSlabs.PureGRHHadamard
import BuchstabSwitchingK2.FiniteSlabs.PureGRHZetaConvexity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Explicit One-Sided Riemann–von Mangoldt Upper Bound (`PureGRHRvM`)

Proves the explicit one-sided upper bound on critical-line zeta zeros directly from
`CitedPremises.RiemannZetaZerosOnLine`, without external axioms, Jensen's formula, or
Phragmén–Lindelöf imports:

1. **Gauss Digamma & Vertical `Γ_ℝ` Edge (`Re(s) = 5 / 2`)**:
   - Proves Gauss's series for `Complex.digamma` on `0 < Re(z)`, deducing `0 < (Complex.digamma z).im`
     in the first quadrant and `(Complex.digamma (5 / 4 + v * I)).re ≤ (1 / 2) * Real.log (25 / 16 + v ^ 2)`
     via second-order Euler–Maclaurin trapezoid error with negative boundary compensation.
   - Integrates `Re(Γ_ℝ' / Γ_ℝ)` on `Re(s) = 5 / 2` from `0` to `T'`:
     `(1 / π) * ∫_0^{T'} Re(Γ_ℝ'/Γ_ℝ(5/2 + i y)) ≤ (T' / (2π)) log(T' / (2πe)) + 66 / 100`.
2. **Vertical `ζ'/ζ` (`Re(s) = 5 / 2`) and Rational Pole Edges (`1/s + 1/(s-1)`)**:
   - Uses `θ(y) = arctan(Im ζ / Re ζ)` (valid since `Re ζ(5/2 + iy) ≥ 629/1000 > 0`) to get
     `(1 / π) * ∫_0^{T'} Re(ζ'/ζ(5/2 + iy)) ≤ 20 / 100`.
   - Exact arctan + trivial horizontal estimates give `≤ 108 / 100` for `1/s + 1/(s - 1)`.
3. **Backlund Sign-Change & Blaschke–Chebyshev `AbsMax` Zero Bound**:
   - Proves `-(1 / π) * ∫_{1/2}^{5/2} Im(ζ'/ζ(x + i T')) ≤ m + 1` where `m` is the number of zeros
     of `x ↦ Re(ζ(x + i T'))` in `(1/2, 5/2)`.
   - Applies `RightHalfPlaneLandau.zeroFactorization_on_ball` + Blaschke norm identity +
     `Complex.norm_le_of_forall_mem_frontier_norm_le` with degree-4/degree-3 Chebyshev majorant
     polynomials on `closedBall (5/2) (5/2)` (`r₁ = 2`) to obtain `m ≤ 0.740 * log T' + 5.83`.
4. **Rectangle Argument Principle (`[-3/2, 5/2] × [-T', T']`)**:
   - Exports `riemannVonMangoldt_upper`: for `17 ≤ T`,
     `∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ (T / (2π)) * log (T / (2πe)) + (745/1000) * log T + 89/10`.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## Section 1: Gauss Digamma Series & Vertical `Γ_ℝ` Bound at `Re(s) = 5 / 2` -/

private def gaussTermRvm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹

private def gaussDigammaRvm (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gaussTermRvm k z

private lemma gaussTermRvm_eq_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    gaussTermRvm k z = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
  unfold gaussTermRvm
  have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hzk : z + (k : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  field_simp [hk1, hzk]
  push_cast; ring

private lemma norm_gaussTermRvm_le {z : ℂ} (hz : 0 < z.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖gaussTermRvm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := by
  rw [gaussTermRvm_eq_div hz, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ≤ z.re + (k : ℝ) := by linarith
      _ = (z + (k : ℂ)).re := by simp
      _ ≤ ‖z + (k : ℂ)‖ := Complex.re_le_norm _
  have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    calc (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) := sq _
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := mul_le_mul h1 h2 hk_pos.le (by positivity)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hk_pos 2) hprod

private lemma summable_gaussTermRvm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => gaussTermRvm k z) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹)
    ((Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  simpa [div_eq_mul_inv] using norm_gaussTermRvm_le hz hk

private lemma differentiableOn_gaussDigammaRvm :
    DifferentiableOn ℂ gaussDigammaRvm {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum_unif : SummableLocallyUniformlyOn gaussTermRvm {z : ℂ | 0 < z.re} := by
    refine SummableLocallyUniformlyOn.of_locally_bounded_eventually hopen fun K hK hKc => ?_
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := |R| + 1
    refine ⟨fun k : ℕ => C * ((k : ℝ) ^ 2)⁻¹,
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C, ?_⟩
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk z hzK
    have hz_re : 0 < z.re := hK hzK
    have hz_norm : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hzK
    have hz1 : ‖z - 1‖ ≤ C := by
      have htri := norm_sub_le z (1 : ℂ)
      rw [norm_one] at htri
      dsimp [C]
      linarith [le_abs_self R]
    calc ‖gaussTermRvm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := norm_gaussTermRvm_le hz_re hk
      _ ≤ C / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hz1 (sq_nonneg _)
      _ = C * ((k : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hd_tsum : DifferentiableOn ℂ (fun z => ∑' k : ℕ, gaussTermRvm k z) {z : ℂ | 0 < z.re} := by
    refine hsum_unif.differentiableOn hopen fun k z hz => ?_
    have hz' : 0 < z.re := hz
    have hzk : z + (k : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
    unfold gaussTermRvm
    exact (differentiableAt_const _).sub ((differentiableAt_id.add_const _).inv hzk)
  exact (differentiableOn_const _).add hd_tsum

private lemma not_neg_nat_rvm {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableOn_digamma_rightHalf_rvm :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (Complex.differentiableAt_Gamma z (not_neg_nat_rvm hz)).differentiableWithinAt
  have hanG : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hdG.analyticOnNhd hopen
  intro z hz
  rw [Complex.digamma_def]
  have ha := hanG z hz
  have hd : DifferentiableAt ℂ (fun w => deriv Complex.Gamma w / Complex.Gamma w) z :=
    ha.deriv.differentiableAt.fun_div ha.differentiableAt
      (Complex.Gamma_ne_zero (not_neg_nat_rvm hz))
  exact hd.differentiableWithinAt

private lemma digamma_ofReal_eq_deriv_log_Gamma_rvm {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((deriv (Real.log ∘ Real.Gamma) t : ℝ) : ℂ) := by
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  have hdC : DifferentiableAt ℂ Complex.Gamma (t : ℂ) :=
    Complex.differentiableAt_Gamma (t : ℂ) (not_neg_nat_rvm ht_re)
  have hdR : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcompC : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (t : ℂ)) t :=
    hdC.hasDerivAt.comp_ofReal
  have hcompR : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma t : ℝ) : ℂ) t :=
    hdR.hasDerivAt.ofReal_comp
  have hfun : (fun x : ℝ => Complex.Gamma (x : ℂ)) = fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  have hder_eq : deriv Complex.Gamma (t : ℂ) = ((deriv Real.Gamma t : ℝ) : ℂ) :=
    hcompC.unique (hfun ▸ hcompR)
  have hlog_der : deriv (Real.log ∘ Real.Gamma) t = deriv Real.Gamma t / Real.Gamma t := by
    rw [Function.comp_def, deriv.log hdR (Real.Gamma_pos_of_pos ht).ne']
  rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hlog_der,
    Complex.ofReal_div]

private lemma digamma_eq_gaussDigammaRvm_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    Complex.digamma (x : ℂ) = gaussDigammaRvm (x : ℂ) := by
  rcases hx with ⟨hx1, hx2⟩
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec : ∀ t : ℝ, 0 < t → f (t + 1) = f t + Real.log t := fun t ht => by
    simp only [f, Function.comp_apply, Real.Gamma_add_one ht.ne',
      Real.log_mul ht.ne' (Real.Gamma_pos_of_pos ht).ne', add_comm]
  have hder : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t := fun t ht =>
    (Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])).log
      (Real.Gamma_pos_of_pos ht).ne'
  have hder_rec : ∀ t : ℝ, 0 < t → deriv f (t + 1) = deriv f t + 1 / t := fun t ht => by
    rw [← deriv_comp_add_const, one_div, ← Real.deriv_log,
      ← deriv_add (hder t ht) (Real.differentiableAt_log ht.ne')]
    apply EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds ht] with u hu using h_rec u hu
  have hmono : ∀ a b : ℝ, 0 < a → a < b → deriv f a ≤ deriv f b := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    exact (hc.deriv_le_slope ha hb hab (hder a ha)).trans
      (hc.slope_le_deriv ha hb hab (hder b hb))
  have hpartial : ∀ n : ℕ,
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTermRvm k (x : ℂ)) -
          Complex.digamma (x : ℂ) =
        ((deriv f ((n : ℝ) + 1) - deriv f (x + (n : ℝ)) : ℝ) : ℂ) := by
    intro n
    have h1 := Complex.digamma_apply_add_nat (not_neg_nat_rvm hx_re) n
    have h2 := Complex.digamma_nat_add_one n
    have hharm : ((harmonic n : ℚ) : ℂ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
      unfold harmonic; push_cast; rfl
    rw [hharm] at h2
    have hsum_split : ∑ k ∈ Finset.range n, gaussTermRvm k (x : ℂ) =
        (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) -
          (∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹) := by
      unfold gaussTermRvm
      rw [Finset.sum_sub_distrib]
    have hn1_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hxn_eq : ((x : ℂ) + (n : ℂ)) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    have hd_n1 := digamma_ofReal_eq_deriv_log_Gamma_rvm (show 0 < (n : ℝ) + 1 by positivity)
    have hd_xn := digamma_ofReal_eq_deriv_log_Gamma_rvm (show 0 < x + (n : ℝ) by positivity)
    rw [← hn1_eq] at hd_n1
    rw [← hxn_eq] at hd_xn
    rw [hsum_split, Complex.ofReal_sub, ← hd_n1, ← hd_xn]
    linear_combination h1 - h2
  have htend_diff : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTermRvm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [hpartial n, Complex.norm_real, Real.norm_eq_abs]
    have hlo : deriv f ((n : ℝ) + 1) ≤ deriv f (x + (n : ℝ)) :=
      hmono ((n : ℝ) + 1) (x + (n : ℝ)) (by positivity) (by linarith)
    have hhi : deriv f (x + (n : ℝ)) ≤ deriv f (((n : ℝ) + 1) + 1) :=
      hmono (x + (n : ℝ)) (((n : ℝ) + 1) + 1) (by positivity) (by linarith)
    rw [hder_rec ((n : ℝ) + 1) (by positivity)] at hhi
    rw [abs_le]; constructor <;> linarith
  have htend_lhs : Tendsto (fun n : ℕ =>
      (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, gaussTermRvm k (x : ℂ)) -
        Complex.digamma (x : ℂ)) atTop (𝓝 (gaussDigammaRvm (x : ℂ) - Complex.digamma (x : ℂ))) :=
    ((tendsto_const_nhds.add (summable_gaussTermRvm hx_re).hasSum.tendsto_sum_nat).sub
      tendsto_const_nhds)
  have hsub0 := tendsto_nhds_unique htend_lhs htend_diff
  exact (sub_eq_zero.mp hsub0).symm

theorem digamma_eq_gauss_series {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z =
      -(Real.eulerMascheroniConstant : ℂ) +
        ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹) := by
  change Complex.digamma z = gaussDigammaRvm z
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han1 : AnalyticOnNhd ℂ Complex.digamma U :=
    differentiableOn_digamma_rightHalf_rvm.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ gaussDigammaRvm U :=
    differentiableOn_gaussDigammaRvm.analyticOnNhd hopen
  have hz0 : (3 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (3 / 2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (3 / 2 : ℂ), Complex.digamma w = gaussDigammaRvm w := by
    let seq : ℕ → ℂ := fun m => ((3 / 2 + 1 / ((m + 3 : ℕ) : ℝ) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (3 / 2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have hr : Tendsto (fun m : ℕ => (3 / 2 : ℝ) + 1 / ((m + 3 : ℕ) : ℝ)) atTop (𝓝 (3 / 2 : ℝ)) := by
          have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
          simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_ofNat] using
            tendsto_const_nhds.add hinv
        have hc : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
        simpa [seq, Function.comp_def, hc] using (Complex.continuous_ofReal.tendsto (3 / 2 : ℝ)).comp hr
      · intro heq
        have h := congrArg Complex.re heq
        dsimp only [seq] at h
        rw [Complex.ofReal_re] at h
        have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
        rw [h32] at h
        have hpos : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
        linarith
    intro hnot
    obtain ⟨m, hm⟩ := (hseq_tend.eventually hnot).exists
    apply hm
    refine digamma_eq_gaussDigammaRvm_of_mem_Ioo ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by lia : 3 ≤ m + 3))
      linarith
  exact han1.eqOn_of_preconnected_of_frequently_eq han2
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hfreq hz

/-- In the open first quadrant (`Re(z) > 0, Im(z) > 0`), `Im(Complex.digamma z) > 0`. -/
lemma im_digamma_pos_of_pos {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < (Complex.digamma z).im := by
  have hser := digamma_eq_gauss_series hre
  have hsum : Summable (fun k : ℕ => gaussTermRvm k z) := summable_gaussTermRvm hre
  have hsum_im : Summable (fun k : ℕ => (gaussTermRvm k z).im) :=
    Complex.imCLM.summable hsum
  have him_eq : (Complex.digamma z).im = ∑' k : ℕ, (gaussTermRvm k z).im := by
    rw [hser, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add]
    exact Complex.imCLM.map_tsum hsum
  rw [him_eq]
  have hterm : ∀ k : ℕ, (gaussTermRvm k z).im = z.im / Complex.normSq (z + (k : ℂ)) := by
    intro k
    unfold gaussTermRvm
    rw [Complex.sub_im]
    have h1 : (((k + 1 : ℕ) : ℂ)⁻¹).im = 0 := by
      have : (((k + 1 : ℕ) : ℂ)⁻¹) = ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [h1, zero_sub, Complex.inv_im, Complex.add_im, Complex.natCast_im, add_zero, neg_div, neg_neg]
  have hpos_all : ∀ k : ℕ, 0 < (gaussTermRvm k z).im := by
    intro k
    rw [hterm k]
    have hns : 0 < Complex.normSq (z + (k : ℂ)) := by
      rw [Complex.normSq_pos]
      intro h0
      have hr := congrArg Complex.re h0; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_pos him hns
  exact hsum_im.tsum_pos (fun k => (hpos_all k).le) 0 (hpos_all 0)

/-- Sharp real-part bound on `Re(ψ(5 / 4 + i * v))`:
`(Complex.digamma (5 / 4 + v * I)).re ≤ (1 / 2) * Real.log (25 / 16 + v ^ 2)` for all `v : ℝ`. -/
lemma re_digamma_five_fourths_le (v : ℝ) :
    (Complex.digamma ((5 / 4 : ℂ) + (v : ℂ) * I)).re ≤ (1 / 2 : ℝ) * Real.log (25 / 16 + v ^ 2) := by
  set z : ℂ := (5 / 4 : ℂ) + (v : ℂ) * I
  have hz_re : 0 < z.re := by simp [z]
  have hsum : Summable (fun k : ℕ => gaussTermRvm k z) := summable_gaussTermRvm hz_re
  have hre_eq : (Complex.digamma z).re =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (gaussTermRvm k z).re := by
    rw [digamma_eq_gauss_series hz_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum hsum
  let g : ℝ → ℝ := fun t => (t + 5 / 4) / ((t + 5 / 4) ^ 2 + v ^ 2)
  let G : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log ((t + 5 / 4) ^ 2 + v ^ 2)
  let g' : ℝ → ℝ := fun t => (v ^ 2 - (t + 5 / 4) ^ 2) / ((t + 5 / 4) ^ 2 + v ^ 2) ^ 2
  let g'' : ℝ → ℝ := fun t =>
    2 * (t + 5 / 4) * ((t + 5 / 4) ^ 2 - 3 * v ^ 2) / ((t + 5 / 4) ^ 2 + v ^ 2) ^ 3
  have hDpos : ∀ t : ℝ, 0 ≤ t → 0 < (t + 5 / 4) ^ 2 + v ^ 2 := fun t ht => by positivity
  have hterm_re : ∀ k : ℕ, (gaussTermRvm k z).re = 1 / ((k + 1 : ℕ) : ℝ) - g (k : ℝ) := by
    intro k
    unfold gaussTermRvm
    rw [Complex.sub_re]
    have h1 : (((k + 1 : ℕ) : ℂ)⁻¹).re = 1 / ((k + 1 : ℕ) : ℝ) := by
      have : (((k + 1 : ℕ) : ℂ)⁻¹) = ((((k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re, one_div]
    have h2 : ((z + (k : ℂ))⁻¹).re = g (k : ℝ) := by
      rw [Complex.inv_re, Complex.normSq_apply]
      have hre_zk : (z + (k : ℂ)).re = (k : ℝ) + 5 / 4 := by dsimp [z]; simp; ring
      have him_zk : (z + (k : ℂ)).im = v := by dsimp [z]; simp
      rw [hre_zk, him_zk]; dsimp [g]; ring
    rw [h1, h2]
  have hdG : ∀ t : ℝ, 0 ≤ t → HasDerivAt G (g t) t := by
    intro t ht
    have hD := hDpos t ht
    have h1 : HasDerivAt (fun x : ℝ => (x + 5 / 4) ^ 2 + v ^ 2) (2 * (t + 5 / 4)) t := by
      have hu : HasDerivAt (fun x : ℝ => x + 5 / 4) 1 t := (hasDerivAt_id t).add_const (5 / 4 : ℝ)
      simpa using (hu.pow 2).add_const (v ^ 2)
    have h2 := (h1.log hD.ne').const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    dsimp [g]; field_simp [hD.ne']
  have hdg : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t := by
    intro t ht
    have hD := hDpos t ht
    have hu : HasDerivAt (fun x : ℝ => x + 5 / 4) 1 t := (hasDerivAt_id t).add_const (5 / 4 : ℝ)
    have hden : HasDerivAt (fun x : ℝ => (x + 5 / 4) ^ 2 + v ^ 2) (2 * (t + 5 / 4)) t := by
      simpa using (hu.pow 2).add_const (v ^ 2)
    refine (hu.div hden hD.ne').congr_deriv ?_
    dsimp [g']; field_simp [hD.ne']; ring
  have hdg' : ∀ t : ℝ, 0 ≤ t → HasDerivAt g' (g'' t) t := by
    intro t ht
    have hD := hDpos t ht
    have hu : HasDerivAt (fun x : ℝ => x + 5 / 4) 1 t := (hasDerivAt_id t).add_const (5 / 4 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ => (x + 5 / 4) ^ 2) (2 * (t + 5 / 4)) t := by
      simpa using hu.fun_pow 2
    have hnum : HasDerivAt (fun x : ℝ => v ^ 2 - (x + 5 / 4) ^ 2) (-(2 * (t + 5 / 4))) t := by
      simpa using (hasDerivAt_const t (v ^ 2)).fun_sub hsq
    have hden1 : HasDerivAt (fun x : ℝ => (x + 5 / 4) ^ 2 + v ^ 2) (2 * (t + 5 / 4)) t := by
      simpa using hsq.add_const (v ^ 2)
    have hden2 : HasDerivAt (fun x : ℝ => ((x + 5 / 4) ^ 2 + v ^ 2) ^ 2)
        (2 * ((t + 5 / 4) ^ 2 + v ^ 2) * (2 * (t + 5 / 4))) t := by
      simpa [mul_assoc] using hden1.fun_pow 2
    refine (hnum.div hden2 (pow_ne_zero 2 hD.ne')).congr_deriv ?_
    dsimp [g'']; field_simp [hD.ne']; ring
  -- Pointwise bound `|g'' t| ≤ 2 * ((t + 5/4)^2 + v^2)^(-(3/2))`
  have hg''_bound : ∀ t : ℝ, 0 ≤ t →
      |g'' t| ≤ 2 * ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    set u : ℝ := t + 5 / 4
    set D : ℝ := u ^ 2 + v ^ 2
    have hD : 0 < D := hDpos t ht
    have hsq_le : (u * (u ^ 2 - 3 * v ^ 2)) ^ 2 ≤ D ^ 3 := by
      have hid : D ^ 3 - (u * (u ^ 2 - 3 * v ^ 2)) ^ 2 = v ^ 2 * (3 * u ^ 2 - v ^ 2) ^ 2 := by
        dsimp [D]; ring
      nlinarith [sq_nonneg v, sq_nonneg (3 * u ^ 2 - v ^ 2)]
    have habs_num : |u * (u ^ 2 - 3 * v ^ 2)| ≤ D ^ (3 / 2 : ℝ) := by
      have hpow : (D ^ (3 / 2 : ℝ)) ^ 2 = D ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
      have h1 : |u * (u ^ 2 - 3 * v ^ 2)| ^ 2 ≤ (D ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [sq_abs, hpow]; exact hsq_le
      nlinarith [abs_nonneg (u * (u ^ 2 - 3 * v ^ 2)), Real.rpow_nonneg hD.le (3 / 2 : ℝ)]
    have hD3 : D ^ (3 / 2 : ℝ) / D ^ 3 = D ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast D 3, ← Real.rpow_sub hD]; norm_num
    dsimp only [g'']
    change |2 * u * (u ^ 2 - 3 * v ^ 2) / D ^ 3| ≤ 2 * D ^ (-(3 / 2 : ℝ))
    rw [abs_div, abs_of_pos (pow_pos hD 3), show 2 * u * (u ^ 2 - 3 * v ^ 2) =
      2 * (u * (u ^ 2 - 3 * v ^ 2)) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |u * (u ^ 2 - 3 * v ^ 2)| / D ^ 3
        ≤ 2 * D ^ (3 / 2 : ℝ) / D ^ 3 := by
          gcongr
      _ = 2 * (D ^ (3 / 2 : ℝ) / D ^ 3) := by ring
      _ = 2 * D ^ (-(3 / 2 : ℝ)) := by rw [hD3]
  -- Integral of `((t + 5/4)^2 + v^2)^(-(3/2))` from `0` to `N` is `≤ 1 / (25/16 + v^2)`
  have hint_maj : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..(N : ℝ), ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) ≤
        1 / (25 / 16 + v ^ 2) := by
    intro N
    have hcont : ContinuousOn (fun t : ℝ => ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)))
        (Set.uIcc (0 : ℝ) (N : ℝ)) := by
      refine ContinuousOn.rpow_const
        (((continuousOn_id.add continuousOn_const).pow 2).add continuousOn_const) fun t ht => Or.inl ?_
      rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at ht
      exact (hDpos t ht.1).ne'
    by_cases hv : v = 0
    · subst hv
      have heq : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ),
          ((t + 5 / 4) ^ 2 + (0 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) = (t + 5 / 4) ^ (-3 : ℝ) := by
        intro t ht
        rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at ht
        have hu : 0 < t + 5 / 4 := by linarith [ht.1]
        rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast (t + 5 / 4) 2,
          ← Real.rpow_mul hu.le]; norm_num
      have hdA : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ),
          HasDerivAt (fun x : ℝ => -(1 / 2 : ℝ) * (x + 5 / 4) ^ (-2 : ℝ))
            ((t + 5 / 4) ^ (-3 : ℝ)) t := by
        intro t ht
        rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at ht
        have hu : t + 5 / 4 ≠ 0 := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => x + 5 / 4) 1 t := (hasDerivAt_id t).add_const _
        have h2 := (h1.rpow_const (p := (-2 : ℝ)) (Or.inl hu)).const_mul (-(1 / 2 : ℝ))
        refine h2.congr_deriv ?_
        have h3 : (-2 : ℝ) - 1 = (-3 : ℝ) := by norm_num
        rw [h3]; ring
      rw [intervalIntegral.integral_congr heq,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hdA
          (hcont.congr fun t ht => (heq t ht).symm).intervalIntegrable]
      have hnn : 0 ≤ (1 / 2 : ℝ) * ((N : ℝ) + 5 / 4) ^ (-2 : ℝ) := by positivity
      have h0 : (0 + 5 / 4 : ℝ) ^ (-2 : ℝ) = 16 / 25 := by
        rw [zero_add, show (-2 : ℝ) = (-2 : ℤ) by norm_num, Real.rpow_intCast]; norm_num
      rw [h0]
      have hconst : (1 / 2 : ℝ) * (16 / 25) ≤ 1 / (25 / 16 + (0 : ℝ) ^ 2) := by norm_num
      linarith
    · let A : ℝ → ℝ := fun t => (t + 5 / 4) / (v ^ 2 * Real.sqrt ((t + 5 / 4) ^ 2 + v ^ 2))
      have hdA : ∀ t ∈ Set.uIcc (0 : ℝ) (N : ℝ),
          HasDerivAt A (((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ))) t := by
        intro t ht
        rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at ht
        set u : ℝ := t + 5 / 4
        set D : ℝ := u ^ 2 + v ^ 2
        have hD : 0 < D := hDpos t ht.1
        have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
        have hsqD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
        have hu : HasDerivAt (fun x : ℝ => x + 5 / 4) 1 t := (hasDerivAt_id t).add_const _
        have hD' : HasDerivAt (fun x : ℝ => (x + 5 / 4) ^ 2 + v ^ 2) (2 * u) t := by
          simpa [u] using (hu.pow 2).add_const (v ^ 2)
        have hsq' : HasDerivAt (fun x : ℝ => Real.sqrt ((x + 5 / 4) ^ 2 + v ^ 2))
            (2 * u / (2 * Real.sqrt D)) t := by
          simpa [D] using hD'.sqrt hD.ne'
        have hden' := hsq'.const_mul (v ^ 2)
        refine (hu.div hden' (mul_ne_zero hv2 hsqD)).congr_deriv ?_
        have hrpow : D ^ (-(3 / 2 : ℝ)) = 1 / (D * Real.sqrt D) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hD.le (by norm_num),
            show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.rpow_neg hD.le, one_div]
        change (1 * (v ^ 2 * Real.sqrt D) - u * (v ^ 2 * (2 * u / (2 * Real.sqrt D)))) /
          (v ^ 2 * Real.sqrt D) ^ 2 = D ^ (-(3 / 2 : ℝ))
        rw [hrpow]
        have hsq_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hD.le
        have hsub : D - u ^ 2 = v ^ 2 := by dsimp [D]; ring
        field_simp [hv2, hsqD, hD.ne']
        nlinarith [hsq_sq, hsub]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdA hcont.intervalIntegrable]
      dsimp only [A]
      have hAN : ((N : ℝ) + 5 / 4) / (v ^ 2 * Real.sqrt (((N : ℝ) + 5 / 4) ^ 2 + v ^ 2)) ≤ 1 / v ^ 2 := by
        have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
        have hle_sq : (N : ℝ) + 5 / 4 ≤ Real.sqrt (((N : ℝ) + 5 / 4) ^ 2 + v ^ 2) := by
          calc (N : ℝ) + 5 / 4 = Real.sqrt (((N : ℝ) + 5 / 4) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt (((N : ℝ) + 5 / 4) ^ 2 + v ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rw [div_le_div_iff₀ (mul_pos hv2_pos (Real.sqrt_pos.mpr (by positivity))) hv2_pos]
        nlinarith
      have hS0_pos : 0 < Real.sqrt ((0 + 5 / 4 : ℝ) ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hD0_eq : (0 + 5 / 4 : ℝ) ^ 2 + v ^ 2 = 25 / 16 + v ^ 2 := by ring
      have hS0_sq : Real.sqrt (25 / 16 + v ^ 2) ^ 2 = 25 / 16 + v ^ 2 := Real.sq_sqrt (by positivity)
      have hdiff_le : 1 / v ^ 2 - (0 + 5 / 4) / (v ^ 2 * Real.sqrt ((0 + 5 / 4) ^ 2 + v ^ 2)) ≤
          1 / (25 / 16 + v ^ 2) := by
        rw [hD0_eq, zero_add]
        set S : ℝ := Real.sqrt (25 / 16 + v ^ 2)
        have hS : 0 < S := Real.sqrt_pos.mpr (by positivity)
        have hv2_pos : 0 < v ^ 2 := sq_pos_of_ne_zero hv
        have hD0_pos : 0 < 25 / 16 + v ^ 2 := by positivity
        have hstep : 1 / v ^ 2 - (5 / 4) / (v ^ 2 * S) = (S - 5 / 4) / (v ^ 2 * S) := by
          field_simp [hv2_pos.ne', hS.ne']
        rw [hstep, div_le_div_iff₀ (mul_pos hv2_pos hS) hD0_pos]
        -- Goal: `(S - 5/4) * (25/16 + v^2) ≤ v^2 * S`
        -- Since `25/16 + v^2 = S^2`, LHS = `(S - 5/4) * S^2 = S * (S^2 - (5/4)*S)`
        -- Wait: `(S - 5/4) * (S + 5/4) = v^2`, so `(S - 5/4) * S^2 ≤ v^2 * S ↔ (S - 5/4) * S ≤ v^2 = (S - 5/4)*(S + 5/4)`!
        have hS_ge : 5 / 4 ≤ S := by
          rw [show (5 / 4 : ℝ) = Real.sqrt (25 / 16) by norm_num]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
        nlinarith [hS0_sq]
      linarith
  -- Step-by-step trapezoid bound on each `[k, k+1]`
  have htrap : ∀ k : ℕ,
      (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) - (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 ≤
        (1 / 4 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by
    intro k
    let H : ℝ → ℝ := fun t =>
      G t - (t - (k : ℝ) - 1 / 2) * g t - (1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t) * g' t
    let H' : ℝ → ℝ := fun t =>
      -(1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t) * g'' t
    have hdH : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt H (H' t) t := by
      intro t ht
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      rw [Set.uIcc_of_le hk1] at ht
      have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
      have h1 : HasDerivAt (fun x : ℝ => x - (k : ℝ) - 1 / 2) 1 t := by
        simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - (k : ℝ)) * ((k : ℝ) + 1 - x))
          ((1 / 2 : ℝ) * ((k : ℝ) + 1 - t) - (1 / 2 : ℝ) * (t - (k : ℝ))) t := by
        have ha : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (x - (k : ℝ))) (1 / 2) t := by
          simpa using ((hasDerivAt_id t).sub_const (k : ℝ)).const_mul (1 / 2 : ℝ)
        have hb : HasDerivAt (fun x : ℝ => (k : ℝ) + 1 - x) (-1) t := by
          simpa using (hasDerivAt_const t ((k : ℝ) + 1)).fun_sub (hasDerivAt_id t)
        refine (ha.mul hb).congr_deriv ?_; ring
      have htot := ((hdG t ht0).sub (h1.mul (hdg t ht0))).sub (h2.mul (hdg' t ht0))
      refine htot.congr_deriv ?_
      dsimp [H']; ring
    have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hcontH' : ContinuousOn H' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hk1]
      have hcont_g'' : ContinuousOn g'' (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
        refine ContinuousOn.div
          (((continuousOn_const.mul (continuousOn_id.add continuousOn_const)).mul
            (((continuousOn_id.add continuousOn_const).pow 2).sub continuousOn_const)))
          ((((continuousOn_id.add continuousOn_const).pow 2).add continuousOn_const).pow 3)
          fun t ht => pow_ne_zero 3 (hDpos t (le_trans (Nat.cast_nonneg k) ht.1)).ne'
      exact (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul
        (continuousOn_const.sub continuousOn_id)).mul hcont_g'')
    have hcontM : ContinuousOn (fun t : ℝ => (1 / 4 : ℝ) * ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)))
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [Set.uIcc_of_le hk1]
      exact continuousOn_const.mul (ContinuousOn.rpow_const
        (((continuousOn_id.add continuousOn_const).pow 2).add continuousOn_const)
        fun t ht => Or.inl (hDpos t (le_trans (Nat.cast_nonneg k) ht.1)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH hcontH'.intervalIntegrable
    have hdiff_H : H ((k + 1 : ℕ) : ℝ) - H (k : ℝ) =
        (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) - (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 := by
      dsimp [H]; push_cast; ring
    rw [← hdiff_H, ← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hk1 hcontH'.intervalIntegrable hcontM.intervalIntegrable ?_
    intro t ht
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg k) ht.1
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t) := by
      have h1 : 0 ≤ t - (k : ℝ) := by linarith [ht.1]
      have h2 : 0 ≤ (k : ℝ) + 1 - t := by push_cast at ht; linarith [ht.2]
      positivity
    have hquad_le : (1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t) ≤ 1 / 8 := by
      nlinarith [sq_nonneg (t - (k : ℝ) - 1 / 2)]
    calc H' t ≤ |H' t| := le_abs_self _
      _ = ((1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t)) * |g'' t| := by
          dsimp [H']
          rw [show -(1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t) * g'' t =
            -(((1 / 2 : ℝ) * (t - (k : ℝ)) * ((k : ℝ) + 1 - t)) * g'' t) by ring,
            abs_neg, abs_mul, abs_of_nonneg hquad_nn]
      _ ≤ (1 / 8 : ℝ) * (2 * ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul hquad_le (hg''_bound t ht0) (abs_nonneg _) (by norm_num)
      _ = (1 / 4 : ℝ) * ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by ring
  -- Partial sum bound for every `N ≥ 1`
  have hpartial_le : ∀ N : ℕ, 1 ≤ N →
      -Real.eulerMascheroniConstant + ∑ k ∈ Finset.range N, (gaussTermRvm k z).re ≤
        G 0 + ((harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant) +
          (Real.log N - G N) + (1 / 2 : ℝ) * g N := by
    intro N hN
    have hsum_trap : (G N - G 0) - (∑ k ∈ Finset.range N, g k) + (g 0 - g N) / 2 ≤
        (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..(N : ℝ), ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by
      have htel_G : ∑ k ∈ Finset.range N, (G ((k + 1 : ℕ) : ℝ) - G (k : ℝ)) = G N - G 0 := by
        simpa using Finset.sum_range_sub (fun k : ℕ => G (k : ℝ)) N
      have htel_g : ∑ k ∈ Finset.range N, (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 =
          (∑ k ∈ Finset.range N, g (k : ℝ)) + (g N - g 0) / 2 := by
        have hs : ∑ k ∈ Finset.range N, (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ)) = g N - g 0 := by
          simpa using Finset.sum_range_sub (fun k : ℕ => g (k : ℝ)) N
        have hrew : ∑ k ∈ Finset.range N, (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) / 2 =
            (∑ k ∈ Finset.range N, g (k : ℝ)) +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hrew, hs]; ring
      have htel_int : ∑ k ∈ Finset.range N,
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) =
          ∫ t in (0 : ℝ)..(N : ℝ), ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) := by
        have hintk : ∀ k < N,
            IntervalIntegrable (fun t : ℝ => ((t + 5 / 4) ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)))
              volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          intro k _
          refine (ContinuousOn.rpow_const
            (((continuousOn_id.add continuousOn_const).pow 2).add continuousOn_const)
            fun t ht => Or.inl ?_).intervalIntegrable
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)] at ht
          exact (hDpos t (le_trans (Nat.cast_nonneg k) ht.1)).ne'
        have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hintk
        simpa using this
      have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => htrap k
      rw [Finset.sum_sub_distrib, htel_G, htel_g, ← Finset.mul_sum, htel_int] at hle
      linarith
    have hcomp : -(g 0 / 2) + (1 / 4 : ℝ) * (1 / (25 / 16 + v ^ 2)) ≤ 0 := by
      have hD0 : 0 < 25 / 16 + v ^ 2 := by positivity
      have hg0 : g 0 = (5 / 4 : ℝ) / (25 / 16 + v ^ 2) := by dsimp [g]; ring
      rw [hg0]
      have : -((5 / 4 : ℝ) / (25 / 16 + v ^ 2) / 2) + (1 / 4 : ℝ) * (1 / (25 / 16 + v ^ 2)) =
          -(3 / 8 : ℝ) / (25 / 16 + v ^ 2) := by ring
      rw [this]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hD0.le
    have hcomb : (G N - G 0) - ∑ k ∈ Finset.range N, g k ≤ g N / 2 := by
      have h1 := hint_maj N
      linarith
    have hharm : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold harmonic; push_cast; simp [one_div]
    have hsum_eq : ∑ k ∈ Finset.range N, (gaussTermRvm k z).re =
        (harmonic N : ℝ) - ∑ k ∈ Finset.range N, g k := by
      rw [hharm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => hterm_re k
    rw [hsum_eq]; linarith
  -- Take `N → ∞`
  have htend_lhs : Tendsto (fun N : ℕ =>
      -Real.eulerMascheroniConstant + ∑ k ∈ Finset.range N, (gaussTermRvm k z).re)
      atTop (𝓝 ((Complex.digamma z).re)) := by
    rw [hre_eq]
    exact tendsto_const_nhds.add (Complex.reCLM.summable hsum).hasSum.tendsto_sum_nat
  have htend_harm : Tendsto (fun N : ℕ =>
      ((harmonic N : ℚ) : ℝ) - Real.log N - Real.eulerMascheroniConstant) atTop (𝓝 0) := by
    simpa [sub_self] using Real.tendsto_harmonic_sub_log.sub_const Real.eulerMascheroniConstant
  have htend_log : Tendsto (fun N : ℕ => Real.log N - G N) atTop (𝓝 0) := by
    have hinner : Tendsto (fun N : ℕ => (1 + (5 / 4 : ℝ) / (N : ℝ)) ^ 2 + (v / (N : ℝ)) ^ 2)
        atTop (𝓝 ((1 + 0) ^ 2 + 0 ^ 2)) := by
      refine ((tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow 2).add
        ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).pow 2)
    have hlog_inner : Tendsto (fun N : ℕ =>
        -(1 / 2 : ℝ) * Real.log ((1 + (5 / 4 : ℝ) / (N : ℝ)) ^ 2 + (v / (N : ℝ)) ^ 2))
        atTop (𝓝 0) := by
      have h1 : ((1 + 0 : ℝ) ^ 2 + 0 ^ 2) = 1 := by norm_num
      rw [h1] at hinner
      have := ((Real.continuousAt_log one_ne_zero).tendsto.comp hinner).const_mul (-(1 / 2 : ℝ))
      simpa [Real.log_one] using this
    refine hlog_inner.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by lia)
    have hfac : ((N : ℝ) + 5 / 4) ^ 2 + v ^ 2 =
        (N : ℝ) ^ 2 * ((1 + (5 / 4 : ℝ) / (N : ℝ)) ^ 2 + (v / (N : ℝ)) ^ 2) := by
      field_simp [hNpos.ne']
    have hpos2 : 0 < (1 + (5 / 4 : ℝ) / (N : ℝ)) ^ 2 + (v / (N : ℝ)) ^ 2 := by positivity
    dsimp only [G]
    rw [hfac, Real.log_mul (pow_ne_zero 2 hNpos.ne') hpos2.ne', Real.log_pow]
    push_cast; ring
  have htend_gN : Tendsto (fun N : ℕ => (1 / 2 : ℝ) * g N) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun N : ℕ => (1 / 2 : ℝ) / ((N : ℝ) + 5 / 4))
      (fun N => by dsimp [g]; positivity) (fun N => ?_)
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (5 / 4 : ℝ)))))
    dsimp [g]
    have hu : 0 < (N : ℝ) + 5 / 4 := by positivity
    have hle : ((N : ℝ) + 5 / 4) / (((N : ℝ) + 5 / 4) ^ 2 + v ^ 2) ≤ 1 / ((N : ℝ) + 5 / 4) := by
      rw [div_le_div_iff₀ (by positivity) hu]
      nlinarith [sq_nonneg v]
    have : (1 / 2 : ℝ) * (1 / ((N : ℝ) + 5 / 4)) = (1 / 2 : ℝ) / ((N : ℝ) + 5 / 4) := by ring
    linarith
  have htend_rhs : Tendsto (fun N : ℕ =>
      G 0 + (((harmonic N : ℚ) : ℝ) - Real.log N - Real.eulerMascheroniConstant) +
        (Real.log N - G N) + (1 / 2 : ℝ) * g N) atTop (𝓝 (G 0)) := by
    simpa using (((tendsto_const_nhds (x := G 0)).add htend_harm).add htend_log).add htend_gN
  have hfinal := le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.eventually_ge_atTop (1 : ℕ) |>.mono fun N hN => hpartial_le N hN)
  have hG0 : G 0 = (1 / 2 : ℝ) * Real.log (25 / 16 + v ^ 2) := by dsimp [G]; ring
  rwa [hG0] at hfinal

/-- Vertical `Γ_ℝ'/Γ_ℝ` integral on `Re(s) = 5 / 2` from `y = 0` to `T'` (`17 ≤ T'`). -/
lemma integral_re_logDeriv_Gammaℝ_five_halves_le {T' : ℝ} (hT : 17 ≤ T') :
    (1 / Real.pi) *
        ∫ y in (0 : ℝ)..T', (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
          Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re ≤
      (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) + 66 / 100 := by
  have hT_pos : 0 < T' := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  -- Pointwise upper bound: `Re(Γ_ℝ'/Γ_ℝ (5/2 + y*I)) ≤ (1/4) * log(y^2 + 25/4) - (1/2) * log(2π)`
  let maj : ℝ → ℝ := fun y => (1 / 4 : ℝ) * Real.log (y ^ 2 + 25 / 4) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)
  have hpt : ∀ y : ℝ,
      (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re ≤ maj y := by
    intro y
    set s : ℂ := (5 / 2 : ℂ) + (y : ℂ) * I
    have hs_re : -2 < s.re := by simp [s]; norm_num
    have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos (by simp [s])
    rw [logDeriv_Gammaℝ_of_re_gt_neg_two hs_re hs0]
    have hs2 : s / 2 = (5 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [s]; norm_num
      · simp [s]
    rw [hs2, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.ofReal_re,
      show ((1 / 2 : ℂ) * Complex.digamma ((5 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I)).re =
        (1 / 2 : ℝ) * (Complex.digamma ((5 / 4 : ℂ) + ((y / 2 : ℝ) : ℂ) * I)).re by simp]
    have hdig := re_digamma_five_fourths_le (y / 2)
    have hlog_eq : Real.log (25 / 16 + (y / 2) ^ 2) = Real.log (y ^ 2 + 25 / 4) - 2 * Real.log 2 := by
      have h1 : 25 / 16 + (y / 2) ^ 2 = (y ^ 2 + 25 / 4) / (2 : ℝ) ^ 2 := by ring
      rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2pi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
      Real.log_mul (by norm_num) hpi_pos.ne'
    dsimp [maj]
    linarith
  -- Continuity of the integrand on `[0, T']`
  have hcont_lhs : ContinuousOn (fun y : ℝ =>
      (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re)
      (Set.uIcc 0 T') := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff_dig := differentiableOn_digamma_rightHalf_rvm.continuousOn
    have hcongr : ∀ y : ℝ,
        (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
        -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
          (Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)).re := by
      intro y
      rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; norm_num) (Complex.ne_zero_of_re_pos (by simp))]
      simp
    refine Continuous.continuousOn ?_
    have hfun : (fun y : ℝ => (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
        Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) = fun y : ℝ =>
        -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
          (Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)).re := funext hcongr
    rw [hfun]
    have hcd : Continuous (fun y : ℝ => Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)) :=
      hdiff_dig.comp_continuous
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div_const 2)
        fun y => by change 0 < (((5 / 2 : ℂ) + (y : ℂ) * I) / 2).re; simp
    exact continuous_const.add (continuous_const.mul (Complex.continuous_re.comp hcd))
  have hcont_maj : ContinuousOn maj (Set.uIcc 0 T') :=
    ((continuous_const.mul (Continuous.log ((continuous_pow 2).add continuous_const)
      fun y => (show (0 : ℝ) < y ^ 2 + 25 / 4 by positivity).ne')).sub continuous_const).continuousOn
  -- Exact antiderivative of `maj`
  let F : ℝ → ℝ := fun y =>
    (1 / 4 : ℝ) * (y * Real.log (y ^ 2 + 25 / 4) - 2 * y + 5 * Real.arctan (2 * y / 5)) -
      (y / 2) * Real.log (2 * Real.pi)
  have hdF : ∀ y ∈ Set.uIcc (0 : ℝ) T', HasDerivAt F (maj y) y := by
    intro y _
    have hD : 0 < y ^ 2 + 25 / 4 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 25 / 4) (2 * y) y := by
      simpa using ((hasDerivAt_id y).fun_pow 2).add_const (25 / 4 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + 25 / 4)) (2 * y / (y ^ 2 + 25 / 4)) y :=
      h1.log hD.ne'
    have hmul : HasDerivAt (fun t : ℝ => t * Real.log (t ^ 2 + 25 / 4))
        (1 * Real.log (y ^ 2 + 25 / 4) + y * (2 * y / (y ^ 2 + 25 / 4))) y :=
      (hasDerivAt_id y).fun_mul hlog
    have h2y : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    have hat : HasDerivAt (fun t : ℝ => 5 * Real.arctan (2 * t / 5))
        (5 * (1 / (1 + (2 * y / 5) ^ 2) * (2 / 5))) y := by
      have h0 : HasDerivAt (fun t : ℝ => Real.arctan (2 * t / 5))
          (1 / (1 + (2 * y / 5) ^ 2) * (2 / 5)) y :=
        (Real.hasDerivAt_arctan _).comp y (by simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).div_const (5 : ℝ))
      exact h0.const_mul 5
    have hlin : HasDerivAt (fun t : ℝ => (t / 2) * Real.log (2 * Real.pi))
        ((1 / 2) * Real.log (2 * Real.pi)) y := by
      simpa using ((hasDerivAt_id y).div_const (2 : ℝ)).mul_const (Real.log (2 * Real.pi))
    have htot := (((hmul.fun_sub h2y).fun_add hat).const_mul (1 / 4 : ℝ)).fun_sub hlin
    refine htot.congr_deriv ?_
    dsimp [maj]
    have hden2 : 1 + (2 * y / 5) ^ 2 ≠ 0 := by positivity
    field_simp [hD.ne', hden2]; ring
  have hint_le : ∫ y in (0 : ℝ)..T',
      (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re ≤ F T' := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hT_pos.le
      (hcont_lhs.intervalIntegrable (μ := volume)) (hcont_maj.intervalIntegrable (μ := volume))
      fun y _ => hpt y
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF (hcont_maj.intervalIntegrable (μ := volume))
    have hF0 : F 0 = 0 := by dsimp [F]; simp
    linarith
  have hlog_split : Real.log (T' ^ 2 + 25 / 4) ≤ 2 * Real.log T' + 25 / (4 * T' ^ 2) := by
    have hfac : T' ^ 2 + 25 / 4 = T' ^ 2 * (1 + 25 / (4 * T' ^ 2)) := by
      field_simp [hT_pos.ne']
    rw [hfac, Real.log_mul (pow_ne_zero 2 hT_pos.ne') (by positivity), Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 25 / (4 * T' ^ 2) by positivity)
    push_cast; linarith
  have hat_le : Real.arctan (2 * T' / 5) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hlog_main : Real.log (T' / (2 * Real.pi * Real.exp 1)) =
      Real.log T' - Real.log (2 * Real.pi) - 1 := by
    rw [Real.log_div hT_pos.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hFT : F T' ≤ (T' / 2) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
      25 / (16 * T') + (5 / 8) * Real.pi := by
    dsimp [F]
    rw [hlog_main]
    have h1 : T' * Real.log (T' ^ 2 + 25 / 4) ≤ 2 * (T' * Real.log T') + 25 / (4 * T') := by
      have hm := mul_le_mul_of_nonneg_left hlog_split hT_pos.le
      have h2 : T' * (2 * Real.log T' + 25 / (4 * T' ^ 2)) =
          2 * (T' * Real.log T') + 25 / (4 * T') := by field_simp [hT_pos.ne']
      linarith
    have h3 : (1 / 4 : ℝ) * (2 * (T' * Real.log T') + 25 / (4 * T') - 2 * T' + 5 * (Real.pi / 2)) -
        (T' / 2) * Real.log (2 * Real.pi) =
        (T' / 2) * (Real.log T' - Real.log (2 * Real.pi) - 1) + 25 / (16 * T') + (5 / 8) * Real.pi := by
      ring
    linarith
  have hpi_ge : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have hrem : (25 / (16 * T') + (5 / 8) * Real.pi) / Real.pi ≤ 66 / 100 := by
    rw [add_div, mul_div_cancel_right₀ _ hpi_pos.ne']
    have h1 : 25 / (16 * T') / Real.pi ≤ 25 / (16 * 17 * (314 / 100)) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    norm_num at h1 ⊢
    linarith
  have hdiv := div_le_div_of_nonneg_right (hint_le.trans hFT) hpi_pos.le
  calc (1 / Real.pi) * ∫ y in (0 : ℝ)..T',
        (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re
      = (∫ y in (0 : ℝ)..T',
          (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) / Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) /
        Real.pi := by ring
    _ ≤ ((T' / 2) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
          (25 / (16 * T') + (5 / 8) * Real.pi)) / Real.pi := by
        simpa [add_assoc] using hdiv
    _ = (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
          (25 / (16 * T') + (5 / 8) * Real.pi) / Real.pi := by ring
    _ ≤ (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) + 66 / 100 := by
        linarith

/-! ## Section 2: Vertical `ζ'/ζ` (`Re(s) = 5 / 2`) & Rational Pole Edges (`1/s + 1/(s-1)`) -/

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t :=
    fun t _ => Real.hasDerivAt_arctan t
  have hcont : ContinuousOn (fun t : ℝ => 1 / (1 + t ^ 2)) (Set.uIcc 0 x) :=
    (continuous_const.div (continuous_const.add (continuous_pow 2))
      fun t => (show (0 : ℝ) < 1 + t ^ 2 by positivity).ne').continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [Real.arctan_zero, sub_zero] at hftc
  have hle := intervalIntegral.integral_mono_on hx hcont.intervalIntegrable
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
    fun t _ => div_le_one_of_le₀ (by nlinarith [sq_nonneg t]) (by positivity)
  rw [hftc, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hle
  exact hle

/-- Vertical `ζ'/ζ` integral on `Re(s) = 5 / 2` from `0` to `T'` (`0 ≤ T'`). -/
lemma integral_re_logDeriv_zeta_five_halves_le {T' : ℝ} (_hT : 0 ≤ T') :
    (1 / Real.pi) *
        ∫ y in (0 : ℝ)..T', (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re ≤ 20 / 100 := by
  let F : ℝ → ℂ := fun y => riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)
  let θ : ℝ → ℝ := fun y => Real.arctan ((F y).im / (F y).re)
  have hre_ge : ∀ y : ℝ, (629 / 1000 : ℝ) ≤ (F y).re := fun y =>
    re_riemannZeta_of_re_ge_five_halves (by simp)
  have hre_pos : ∀ y : ℝ, 0 < (F y).re := fun y => lt_of_lt_of_le (by norm_num) (hre_ge y)
  have hne1 : ∀ y : ℝ, ((5 / 2 : ℂ) + (y : ℂ) * I) ≠ 1 := fun y h => by
    have := congrArg Complex.re h; simp at this; norm_num at this
  have hF_ne0 : ∀ y : ℝ, F y ≠ 0 := fun y h => by
    have := congrArg Complex.re h; simp at this; linarith [hre_pos y]
  have hdF : ∀ y : ℝ, HasDerivAt F (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) * I) y := by
    intro y
    have hdz : HasDerivAt riemannZeta (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I))
        ((5 / 2 : ℂ) + (y : ℂ) * I) :=
      (differentiableAt_riemannZeta (hne1 y)).hasDerivAt
    have hline : HasDerivAt (fun t : ℂ => (5 / 2 : ℂ) + t * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (5 / 2 : ℂ)
    exact (hdz.comp (y : ℂ) hline).comp_ofReal
  have hdθ : ∀ y ∈ Set.uIcc (0 : ℝ) T',
      HasDerivAt θ ((deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) / F y).re) y := by
    intro y _
    set z : ℂ := F y
    set d : ℂ := deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)
    have hdu : HasDerivAt (fun t : ℝ => (F t).re) (-d.im) y := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdF y)
      exact h1.congr_deriv (by simp [d])
    have hdv : HasDerivAt (fun t : ℝ => (F t).im) d.re y := by
      have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hdF y)
      exact h1.congr_deriv (by simp [d])
    have hq := hdv.fun_div hdu (hre_pos y).ne'
    have hat := (Real.hasDerivAt_arctan (z.im / z.re)).comp y hq
    refine hat.congr_deriv ?_
    have hzns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
    have hzns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr (hF_ne0 y)
    have hdiv_re : (d / z).re = (d.re * z.re + d.im * z.im) / (z.re ^ 2 + z.im ^ 2) := by
      rw [Complex.div_re, hzns]; ring
    change 1 / (1 + (z.im / z.re) ^ 2) * ((d.re * z.re - z.im * -d.im) / z.re ^ 2) = (d / z).re
    rw [hdiv_re]
    have hden : 1 + (z.im / z.re) ^ 2 ≠ 0 := by positivity
    have hre_ne : z.re ≠ 0 := (hre_pos y).ne'
    field_simp [hre_ne, hden, (show z.re ^ 2 + z.im ^ 2 ≠ 0 by linarith [hzns, hzns_pos])]; ring
  have hcont : ContinuousOn (fun y : ℝ => (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) / F y).re)
      (Set.uIcc 0 T') := by
    have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
    have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
    have hcont_d : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
      fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
    have hcont_z : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} :=
      fun s hs => (han s hs).continuousAt.continuousWithinAt
    have hline : Continuous (fun y : ℝ => (5 / 2 : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (Complex.continuous_re.comp_continuousOn
      ((hcont_d.comp_continuous hline hne1).div (hcont_z.comp_continuous hline hne1)
        hF_ne0).continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdθ hcont.intervalIntegrable
  -- Evaluate `θ 0 = 0`
  have hθ0 : θ 0 = 0 := by
    have hconj := riemannZeta_conj (hne1 0)
    have hreal : starRingEnd ℂ ((5 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I) = (5 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I := by
      simp [map_div₀, map_ofNat]
    rw [hreal] at hconj
    have him0 : (F 0).im = 0 := by
      have := congrArg Complex.im hconj
      simp only [conj_im] at this
      change (F 0).im = -(F 0).im at this
      linarith
    dsimp [θ]; rw [him0, zero_div, Real.arctan_zero]
  rw [hftc, hθ0, sub_zero]
  -- Bound `θ T' ≤ 6 / 10`
  have him_le : (F T').im ≤ 371 / 1000 := by
    have hsub := norm_riemannZeta_sub_one_of_re_ge_five_halves (s := (5 / 2 : ℂ) + (T' : ℂ) * I)
      (by simp)
    have h1 : (F T').im = (F T' - 1).im := by simp
    rw [h1]
    exact (Complex.im_le_norm _).trans hsub
  have hθ_le : θ T' ≤ 6 / 10 := by
    dsimp [θ]
    by_cases hneg : (F T').im / (F T').re ≤ 0
    · exact (Real.arctan_le_zero.mpr hneg).trans (by norm_num)
    · push Not at hneg
      calc Real.arctan ((F T').im / (F T').re)
          ≤ (F T').im / (F T').re := arctan_le_self_of_nonneg hneg.le
        _ ≤ (371 / 1000 : ℝ) / (629 / 1000) := by
            rw [div_le_div_iff₀ (hre_pos T') (by norm_num)]
            have := hre_ge T'; nlinarith
        _ ≤ 6 / 10 := by norm_num
  have hpi_ge : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  rw [one_div, inv_mul_eq_div, div_le_iff₀ Real.pi_pos]
  linarith

/-- Combined vertical + horizontal edge contribution of `1 / s + 1 / (s - 1)` (`17 ≤ T'`). -/
lemma integral_rat_edges_five_halves_le {T' : ℝ} (hT : 17 ≤ T') :
    (1 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
            1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
            1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im)) ≤ 108 / 100 := by
  have hT_pos : 0 < T' := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  -- Vertical integral `= arctan(2 T'/5) + arctan(2 T'/3) ≤ π`
  have hver_eq : ∀ y : ℝ,
      ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) + 1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re =
        (5 / 2) / ((5 / 2) ^ 2 + y ^ 2) + (3 / 2) / ((3 / 2) ^ 2 + y ^ 2) := by
    intro y
    rw [Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
      Complex.normSq_apply, Complex.normSq_apply]
    have r1 : ((5 / 2 : ℂ) + (y : ℂ) * I).re = 5 / 2 := by simp
    have i1 : ((5 / 2 : ℂ) + (y : ℂ) * I).im = y := by simp
    have r2 : ((5 / 2 : ℂ) + (y : ℂ) * I - 1).re = 3 / 2 := by simp; norm_num
    have i2 : ((5 / 2 : ℂ) + (y : ℂ) * I - 1).im = y := by simp
    rw [r1, i1, r2, i2]; ring
  have hdV : ∀ y ∈ Set.uIcc (0 : ℝ) T',
      HasDerivAt (fun t : ℝ => Real.arctan (2 * t / 5) + Real.arctan (2 * t / 3))
        ((5 / 2) / ((5 / 2) ^ 2 + y ^ 2) + (3 / 2) / ((3 / 2) ^ 2 + y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan (2 * t / 5))
        (1 / (1 + (2 * y / 5) ^ 2) * (2 / 5)) y :=
      (Real.hasDerivAt_arctan _).comp y (by simpa using ((hasDerivAt_id y).const_mul 2).div_const 5)
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (2 * t / 3))
        (1 / (1 + (2 * y / 3) ^ 2) * (2 / 3)) y :=
      (Real.hasDerivAt_arctan _).comp y (by simpa using ((hasDerivAt_id y).const_mul 2).div_const 3)
    refine (h1.fun_add h2).congr_deriv ?_
    have d1 : (1 + (2 * y / 5) ^ 2) ≠ 0 := by positivity
    have d2 : (1 + (2 * y / 3) ^ 2) ≠ 0 := by positivity
    have d3 : ((5 / 2 : ℝ) ^ 2 + y ^ 2) ≠ 0 := by positivity
    have d4 : ((3 / 2 : ℝ) ^ 2 + y ^ 2) ≠ 0 := by positivity
    field_simp [d1, d2, d3, d4]
  have hcontV : ContinuousOn (fun y : ℝ =>
      (5 / 2) / ((5 / 2) ^ 2 + y ^ 2) + (3 / 2) / ((3 / 2) ^ 2 + y ^ 2)) (Set.uIcc 0 T') :=
    ((continuous_const.div (continuous_const.add (continuous_pow 2))
        fun y => (show (0 : ℝ) < (5 / 2) ^ 2 + y ^ 2 by positivity).ne').add
      (continuous_const.div (continuous_const.add (continuous_pow 2))
        fun y => (show (0 : ℝ) < (3 / 2) ^ 2 + y ^ 2 by positivity).ne')).continuousOn
  have hver_le : ∫ y in (0 : ℝ)..T', ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
      1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re ≤ Real.pi := by
    rw [intervalIntegral.integral_congr fun y _ => hver_eq y,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hdV hcontV.intervalIntegrable]
    simp only [mul_zero, zero_div, Real.arctan_zero, add_zero, sub_zero]
    linarith [Real.arctan_lt_pi_div_two (2 * T' / 5), Real.arctan_lt_pi_div_two (2 * T' / 3)]
  -- Horizontal integral: `-Im(1/(x+iT') + 1/(x-1+iT')) = T'/(x^2+T'^2) + T'/((x-1)^2+T'^2) ≤ 2 / T'`
  have hhor_eq : ∀ x : ℝ,
      -((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) + 1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im =
        T' / (x ^ 2 + T' ^ 2) + T' / ((x - 1) ^ 2 + T' ^ 2) := by
    intro x
    rw [Complex.add_im, one_div, one_div, Complex.inv_im, Complex.inv_im,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, one_re, one_im, mul_zero, mul_one, sub_self, add_zero, zero_add, sub_zero]
    ring
  have hcontH : ContinuousOn (fun x : ℝ =>
      T' / (x ^ 2 + T' ^ 2) + T' / ((x - 1) ^ 2 + T' ^ 2)) (Set.uIcc (1 / 2) (5 / 2)) :=
    ((continuous_const.div ((continuous_pow 2).add continuous_const)
        fun x => (show (0 : ℝ) < x ^ 2 + T' ^ 2 by positivity).ne').add
      (continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun x => (show (0 : ℝ) < (x - 1) ^ 2 + T' ^ 2 by positivity).ne')).continuousOn
  have hhor_le : -(∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) + 1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im) ≤ 4 / T' := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr fun x _ => hhor_eq x]
    have hle := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)
      hcontH.intervalIntegrable (intervalIntegrable_const (μ := volume) (c := (2 / T' : ℝ))) fun x _ => by
        have h1 : T' / (x ^ 2 + T' ^ 2) ≤ 1 / T' := by
          rw [div_le_div_iff₀ (by positivity) hT_pos]; nlinarith [sq_nonneg x]
        have h2 : T' / ((x - 1) ^ 2 + T' ^ 2) ≤ 1 / T' := by
          rw [div_le_div_iff₀ (by positivity) hT_pos]; nlinarith [sq_nonneg (x - 1)]
        have hadd : (1 : ℝ) / T' + 1 / T' = 2 / T' := by ring
        linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have h4eq : ((5 / 2 : ℝ) - 1 / 2) * (2 / T') = 4 / T' := by ring
    linarith
  have hpi_ge : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have h4T : 4 / T' ≤ (8 / 100 : ℝ) * Real.pi := by
    have h1 : 4 / T' ≤ 4 / 17 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    linarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hpi_pos]
  linarith

/-! ## Section 3: Backlund Sign-Change & Blaschke–Chebyshev `AbsMax` Zero Bound -/

/-- On a closed interval `[a, b]` where `F ≠ 0` everywhere and `Re(F) ≠ 0` on `(a, b)`,
`-(∫ x in a..b, (F' x / F x).im) ≤ π`. -/
private lemma backlund_interval_bound {F F' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ContinuousOn F' (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b, F x ≠ 0)
    (hre : ∀ x ∈ Set.Ioo a b, (F x).re ≠ 0) :
    -(∫ x in a..b, (F' x / F x).im) ≤ Real.pi := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [Real.pi_pos.le]
  let g : ℝ → ℝ := fun x => (F' x / F x).im
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    Complex.continuous_im.comp_continuousOn (hF'.div hF_cont hne)
  have hg_int : ∀ c d : ℝ, c ∈ Set.Icc a b → d ∈ Set.Icc a b → IntervalIntegrable g volume c d :=
    fun c d hc hd => (hg_cont.mono (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
  -- For `n` large enough, `[a + 1/(n+1), b - 1/(n+1)] ⊂ (a, b)`
  let an : ℕ → ℝ := fun n => a + 1 / ((n : ℝ) + 1)
  let bn : ℕ → ℝ := fun n => b - 1 / ((n : ℝ) + 1)
  have hbound_n : ∀ᶠ n : ℕ in atTop, -(∫ x in an n..bn n, g x) ≤ Real.pi := by
    have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < (b - a) / 2 := by
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact ht.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hsmall] with n hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have habn : an n ≤ bn n := by dsimp [an, bn]; linarith
    have hsub_oo : Set.uIcc (an n) (bn n) ⊆ Set.Ioo a b := by
      rw [Set.uIcc_of_le habn]
      intro x hx; dsimp [an, bn] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdθ : ∀ x ∈ Set.uIcc (an n) (bn n),
        HasDerivAt (fun t : ℝ => Real.arctan ((F t).im / (F t).re)) (g x) x := by
      intro x hx
      have hxoo := hsub_oo hx
      have hxcc : x ∈ Set.Icc a b := ⟨hxoo.1.le, hxoo.2.le⟩
      have hre_x : (F x).re ≠ 0 := hre x hxoo
      have hdu : HasDerivAt (fun t : ℝ => (F t).re) (F' x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hF x hxcc)
      have hdv : HasDerivAt (fun t : ℝ => (F t).im) (F' x).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hF x hxcc)
      have hat := (Real.hasDerivAt_arctan ((F x).im / (F x).re)).comp x (hdv.fun_div hdu hre_x)
      refine hat.congr_deriv ?_
      have hns : Complex.normSq (F x) = (F x).re ^ 2 + (F x).im ^ 2 := by
        rw [Complex.normSq_apply]; ring
      have hns_pos : 0 < Complex.normSq (F x) := Complex.normSq_pos.mpr (hne x hxcc)
      have hdiv_im : (F' x / F x).im = ((F' x).im * (F x).re - (F' x).re * (F x).im) /
          ((F x).re ^ 2 + (F x).im ^ 2) := by
        rw [Complex.div_im, hns]; ring
      dsimp [g]; rw [hdiv_im]
      have hden : 1 + ((F x).im / (F x).re) ^ 2 ≠ 0 := by positivity
      field_simp [hre_x, hden, (show (F x).re ^ 2 + (F x).im ^ 2 ≠ 0 by linarith [hns, hns_pos])]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdθ
      (hg_int (an n) (bn n) ⟨(hsub_oo (Set.left_mem_uIcc)).1.le, (hsub_oo (Set.left_mem_uIcc)).2.le⟩
        ⟨(hsub_oo (Set.right_mem_uIcc)).1.le, (hsub_oo (Set.right_mem_uIcc)).2.le⟩)
    rw [hftc]
    linarith [Real.neg_pi_div_two_lt_arctan ((F (bn n)).im / (F (bn n)).re),
      Real.arctan_lt_pi_div_two ((F (an n)).im / (F (an n)).re)]
  -- Pass to the limit `n → ∞` using continuity of `u ↦ ∫ x in a..u, g x` on `[a, b]`
  have hprim : ContinuousOn (fun u : ℝ => ∫ x in a..u, g x) (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hg_int a b ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩)
      (Set.left_mem_uIcc)
    rwa [Set.uIcc_of_le hab] at h1
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < (b - a) / 2 := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ht.eventually (gt_mem_nhds (by linarith))
  have han_tend : Tendsto an atTop (𝓝[Set.Icc a b] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [an, add_zero] using (tendsto_const_nhds (x := a)).add h0
    · filter_upwards [hsmall] with n hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [an]; linarith, by dsimp [an]; linarith⟩
  have hbn_tend : Tendsto bn atTop (𝓝[Set.Icc a b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [bn, sub_zero] using (tendsto_const_nhds (x := b)).sub h0
    · filter_upwards [hsmall] with n hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨by dsimp [bn]; linarith, by dsimp [bn]; linarith⟩
  have htend_int : Tendsto (fun n : ℕ => -(∫ x in an n..bn n, g x)) atTop
      (𝓝 (-(∫ x in a..b, g x))) := by
    have hsub_tend : Tendsto (fun n : ℕ =>
        -((∫ x in a..bn n, g x) - (∫ x in a..an n, g x))) atTop
        (𝓝 (-((∫ x in a..b, g x) - (∫ x in a..a, g x)))) :=
      (((hprim b ⟨hab, le_rfl⟩).tendsto.comp hbn_tend).sub
        ((hprim a ⟨le_rfl, hab⟩).tendsto.comp han_tend)).neg
    rw [intervalIntegral.integral_same, sub_zero] at hsub_tend
    refine hsub_tend.congr' ?_
    filter_upwards [hsmall] with n hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have han_cc : an n ∈ Set.Icc a b := ⟨by dsimp [an]; linarith, by dsimp [an]; linarith⟩
    have hbn_cc : bn n ∈ Set.Icc a b := ⟨by dsimp [bn]; linarith, by dsimp [bn]; linarith⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hg_int a (an n) ⟨le_rfl, hab⟩ han_cc) (hg_int (an n) (bn n) han_cc hbn_cc)
    linarith
  exact le_of_tendsto htend_int hbound_n

/-- **Backlund Horizontal Argument Principle**: if `F` is differentiable and nonvanishing on `[a, b]`,
and all zeros of `Re(F)` in `(a, b)` lie in a finite set `Z`, then
`-(1 / π) * ∫ x in a..b, (F' x / F x).im ≤ Z.card + 1`. -/
lemma backlund_horizontal_arg_le {F F' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hF' : ContinuousOn F' (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b, F x ≠ 0)
    (Z : Finset ℝ) (hZ : ∀ x ∈ Set.Ioo a b, (F x).re = 0 → x ∈ Z) :
    -(1 / Real.pi) * (∫ x in a..b, (F' x / F x).im) ≤ (Z.card : ℝ) + 1 := by
  classical
  have hmain : ∀ n : ℕ, ∀ a' b' : ℝ, a ≤ a' → a' ≤ b' → b' ≤ b →
      (Z.filter (fun x => a' < x ∧ x < b')).card ≤ n →
      -(∫ x in a'..b', (F' x / F x).im) ≤ ((n : ℝ) + 1) * Real.pi := by
    intro n
    induction n with
    | zero =>
      intro a' b' ha' hab' hb' hcard
      have hemp : Z.filter (fun x => a' < x ∧ x < b') = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hre : ∀ x ∈ Set.Ioo a' b', (F x).re ≠ 0 := by
        intro x hx h0
        have hxZ : x ∈ Z := hZ x ⟨lt_of_le_of_lt ha' hx.1, lt_of_lt_of_le hx.2 hb'⟩ h0
        have hmem : x ∈ Z.filter (fun t => a' < t ∧ t < b') :=
          Finset.mem_filter.mpr ⟨hxZ, hx.1, hx.2⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hsub : Set.Icc a' b' ⊆ Set.Icc a b := Set.Icc_subset_Icc ha' hb'
      simpa using backlund_interval_bound hab'
        (fun x hx => hF x (hsub hx)) (hF'.mono hsub) (fun x hx => hne x (hsub hx)) hre
    | succ n ih =>
      intro a' b' ha' hab' hb' hcard
      set W := Z.filter (fun x => a' < x ∧ x < b')
      by_cases hW : W.Nonempty
      · set r : ℝ := W.min' hW
        have hrW : r ∈ W := Finset.min'_mem W hW
        have hr_oo : a' < r ∧ r < b' := (Finset.mem_filter.mp hrW).2
        have hre_left : ∀ x ∈ Set.Ioo a' r, (F x).re ≠ 0 := by
          intro x hx h0
          have hxW : x ∈ W := Finset.mem_filter.mpr
            ⟨hZ x ⟨lt_of_le_of_lt ha' hx.1, lt_trans hx.2 (lt_of_lt_of_le hr_oo.2 hb')⟩ h0,
              hx.1, lt_trans hx.2 hr_oo.2⟩
          have := Finset.min'_le W x hxW
          linarith [hx.2]
        have hsubL : Set.Icc a' r ⊆ Set.Icc a b := Set.Icc_subset_Icc ha' (hr_oo.2.le.trans hb')
        have hleft := backlund_interval_bound hr_oo.1.le
          (fun x hx => hF x (hsubL hx)) (hF'.mono hsubL) (fun x hx => hne x (hsubL hx)) hre_left
        have hsubW : Z.filter (fun x => r < x ∧ x < b') ⊆ W.erase r := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxZ, hxr, hxb⟩
          exact Finset.mem_erase.mpr ⟨ne_of_gt hxr, Finset.mem_filter.mpr ⟨hxZ, lt_trans hr_oo.1 hxr, hxb⟩⟩
        have hcardR : (Z.filter (fun x => r < x ∧ x < b')).card ≤ n := by
          have h1 := Finset.card_le_card hsubW
          rw [Finset.card_erase_of_mem hrW] at h1
          lia
        have hright := ih r b' (ha'.trans hr_oo.1.le) hr_oo.2.le hb' hcardR
        have hF_cont : ContinuousOn F (Set.Icc a b) :=
          fun x hx => (hF x hx).continuousAt.continuousWithinAt
        have hg_cont : ContinuousOn (fun x => (F' x / F x).im) (Set.Icc a b) :=
          Complex.continuous_im.comp_continuousOn (hF'.div hF_cont hne)
        have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hg_cont.mono (Set.uIcc_subset_Icc ⟨ha', hab'.trans hb'⟩
            ⟨ha'.trans hr_oo.1.le, hr_oo.2.le.trans hb'⟩)).intervalIntegrable)
          ((hg_cont.mono (Set.uIcc_subset_Icc ⟨ha'.trans hr_oo.1.le, hr_oo.2.le.trans hb'⟩
            ⟨ha'.trans hab', hb'⟩)).intervalIntegrable)
        push_cast; linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hW
        have h0 : (Z.filter (fun x => a' < x ∧ x < b')).card ≤ n := by
          change W.card ≤ n; rw [hW]; exact Nat.zero_le n
        have hle := ih a' b' ha' hab' hb' h0
        push_cast; nlinarith [Real.pi_pos]
  have h1 := hmain Z.card a b le_rfl hab le_rfl (Finset.card_le_card (Finset.filter_subset _ _))
  rw [show -(1 / Real.pi) * ∫ x in a..b, (F' x / F x).im =
    (-(∫ x in a..b, (F' x / F x).im)) / Real.pi by ring, div_le_iff₀ Real.pi_pos]
  exact h1

/-- Elementary Blaschke norm identity on the boundary sphere `‖z - c‖ = R`. -/
private lemma blaschke_norm_eq_on_sphere {c ρ z : ℂ} {R : ℝ} (hR : 0 < R) (hz : ‖z - c‖ = R) :
    ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ = R * ‖z - ρ‖ := by
  have hsq : ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)‖ ^ 2 = (R * ‖z - ρ‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    have hz_sq : Complex.normSq (z - c) = R ^ 2 := by rw [← Complex.sq_norm, hz]
    simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, sq,
      ofReal_re, ofReal_im, mul_zero, sub_zero, zero_mul, add_zero] at hz_sq ⊢
    set a := z.re - c.re
    set b := z.im - c.im
    set u := ρ.re - c.re
    set v := ρ.im - c.im
    have hzr : z.re - ρ.re = a - u := by dsimp [a, u]; ring
    have hzi : z.im - ρ.im = b - v := by dsimp [b, v]; ring
    rw [hzr, hzi]
    have hid :
        (R * R - (u * a - -v * b)) * (R * R - (u * a - -v * b)) +
          (0 - (u * b + -v * a)) * (0 - (u * b + -v * a)) -
          R * R * ((a - u) * (a - u) + (b - v) * (b - v)) =
        (R * R - (a * a + b * b)) * (R * R - (u * u + v * v)) := by ring
    rw [hz_sq, sub_self, zero_mul] at hid
    linarith
  nlinarith [norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)),
    mul_nonneg hR.le (norm_nonneg (z - ρ))]

/-- **Blaschke–`AbsMax` Zero-Count Bound**: for `g` holomorphic on `closedBall c R` (`0 < r₁ < R`)
with `g c ≠ 0`, and any holomorphic `P` on `closedBall c R` satisfying
`‖g z‖ ≤ Real.exp (P z).re` on `‖z - c‖ = R`, the zeros `Z` of `g` in `closedBall c r₁` satisfy
`(∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) * Real.log (R / r₁) ≤ (P c).re - Real.log ‖g c‖`. -/
lemma blaschke_fourier_zero_count_le
    (g P : ℂ → ℂ) (c : ℂ) (R r₁ : ℝ) (hr₁ : 0 < r₁) (hr₁R : r₁ < R)
    (hg : DifferentiableOn ℂ g (closedBall c R)) (hgc : g c ≠ 0)
    (hP : DifferentiableOn ℂ P (closedBall c R))
    (hbd : ∀ z : ℂ, ‖z - c‖ = R → ‖g z‖ ≤ Real.exp (P z).re) :
    ∃ Z : Finset ℂ,
      (∀ ρ : ℂ, ρ ∈ Z ↔ (ρ ∈ closedBall c r₁ ∧ g ρ = 0)) ∧
      (∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt g ρ) ∧
      (∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) * Real.log (R / r₁) ≤
        (P c).re - Real.log ‖g c‖ := by
  have hR : 0 < R := lt_trans hr₁ hr₁R
  obtain ⟨Z, h, hZ_iff, hZ_ord, hh_diff, _, hfac⟩ :=
    SmoothExplicitFormula.zeroFactorization_on_ball g c R r₁ hr₁ hr₁R hg hgc
  refine ⟨Z, hZ_iff, hZ_ord, ?_⟩
  let Q : ℂ → ℂ := fun z =>
    (∏ ρ ∈ Z, ((((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) / (R : ℂ)) ^
      analyticOrderNatAt g ρ)) * h z
  let Φ : ℂ → ℂ := fun z => Q z * Complex.exp (-P z)
  have hQ_diff : DifferentiableOn ℂ Q (closedBall c R) := by
    have hprod_diff : ∀ S : Finset ℂ, DifferentiableOn ℂ
        (fun z => ∏ ρ ∈ S, ((((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) / (R : ℂ)) ^
          analyticOrderNatAt g ρ)) (closedBall c R) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [differentiableOn_const]
      | @insert ρ S hρ ih =>
        have hfac1 : DifferentiableOn ℂ (fun z : ℂ =>
            ((((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (z - c)) / (R : ℂ)) ^
              analyticOrderNatAt g ρ)) (closedBall c R) :=
          (((differentiableOn_const _).sub
            ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _)))).div_const
            (R : ℂ)).pow _
        have hmul := hfac1.fun_mul ih
        simpa [Finset.prod_insert hρ] using hmul
    exact (hprod_diff Z).mul hh_diff
  have hΦ_diff : DifferentiableOn ℂ Φ (closedBall c R) :=
    hQ_diff.mul (Complex.differentiable_exp.comp_differentiableOn hP.neg)
  have hΦ_dc : DiffContOnCl ℂ Φ (ball c R) :=
    ⟨hΦ_diff.mono ball_subset_closedBall, hΦ_diff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hfront : ∀ z ∈ frontier (ball c R), ‖Φ z‖ ≤ 1 := by
    intro z hz
    have hzc : ‖z - c‖ = R := by
      have hs := frontier_ball_subset_sphere hz
      simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hz_cl : z ∈ closedBall c R := by simp [mem_closedBall, dist_eq_norm, hzc]
    have hQz : ‖Q z‖ = ‖g z‖ := by
      rw [hfac z hz_cl]
      dsimp only [Q]
      rw [norm_mul, norm_mul, norm_prod, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [norm_pow, norm_pow, norm_div, blaschke_norm_eq_on_sphere hR hzc,
        Complex.norm_real, Real.norm_of_nonneg hR.le, mul_div_cancel_left₀ _ hR.ne']
    dsimp only [Φ]
    rw [norm_mul, hQz, Complex.norm_exp, Complex.neg_re]
    calc ‖g z‖ * Real.exp (-(P z).re)
        ≤ Real.exp (P z).re * Real.exp (-(P z).re) :=
          mul_le_mul_of_nonneg_right (hbd z hzc) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΦc : ‖Φ c‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hΦ_dc hfront
      (subset_closure (mem_ball_self hR))
  -- Lower bound `‖Q c‖` in terms of `‖g c‖` and `(R / r₁) ^ (∑ m_ρ)`
  have hQc : ‖Q c‖ = (∏ ρ ∈ Z, R ^ analyticOrderNatAt g ρ) * ‖h c‖ := by
    dsimp only [Q]
    rw [norm_mul, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun ρ _ => ?_
    have hsimp : ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - c) * (c - c)) / (R : ℂ) = (R : ℂ) := by
      rw [sub_self, mul_zero, sub_zero, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    rw [hsimp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hgc_le : ‖g c‖ ≤ (∏ ρ ∈ Z, r₁ ^ analyticOrderNatAt g ρ) * ‖h c‖ := by
    rw [hfac c (mem_closedBall_self hR.le), norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hple : ∀ S : Finset ℂ, (∀ ρ ∈ S, ‖c - ρ‖ ≤ r₁) →
        ∏ ρ ∈ S, ‖(c - ρ) ^ analyticOrderNatAt g ρ‖ ≤ ∏ ρ ∈ S, r₁ ^ analyticOrderNatAt g ρ := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert ρ S hρ ih =>
        rw [Finset.prod_insert hρ, Finset.prod_insert hρ]
        refine mul_le_mul ?_ (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hr₁.le _)
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS ρ (Finset.mem_insert_self _ _)) _
    refine hple Z fun ρ hρ => ?_
    rw [norm_sub_rev]
    simpa [mem_closedBall, dist_eq_norm] using ((hZ_iff ρ).mp hρ).1
  set M : ℕ := ∑ ρ ∈ Z, analyticOrderNatAt g ρ
  have hprod_R : ∏ ρ ∈ Z, R ^ analyticOrderNatAt g ρ = R ^ M := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hprod_r₁ : ∏ ρ ∈ Z, r₁ ^ analyticOrderNatAt g ρ = r₁ ^ M := by
    rw [Finset.prod_pow_eq_pow_sum]
  have hratio : (R / r₁) ^ M * ‖g c‖ ≤ ‖Q c‖ := by
    rw [hQc, hprod_R]
    rw [hprod_r₁] at hgc_le
    calc (R / r₁) ^ M * ‖g c‖
        ≤ (R / r₁) ^ M * (r₁ ^ M * ‖h c‖) :=
          mul_le_mul_of_nonneg_left hgc_le (by positivity)
      _ = R ^ M * ‖h c‖ := by
          rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero M hr₁.ne')]
  have hkey : (R / r₁) ^ M * ‖g c‖ * Real.exp (-(P c).re) ≤ 1 := by
    have hΦc' : ‖Q c‖ * Real.exp (-(P c).re) ≤ 1 := by
      simpa [Φ, norm_mul, Complex.norm_exp, Complex.neg_re] using hΦc
    calc (R / r₁) ^ M * ‖g c‖ * Real.exp (-(P c).re)
        ≤ ‖Q c‖ * Real.exp (-(P c).re) :=
          mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le
      _ ≤ 1 := hΦc'
  have hpos_lhs : 0 < (R / r₁) ^ M * ‖g c‖ * Real.exp (-(P c).re) :=
    mul_pos (mul_pos (pow_pos (div_pos hR hr₁) M) (norm_pos_iff.mpr hgc)) (Real.exp_pos _)
  have hlog := Real.log_le_log hpos_lhs hkey
  rw [Real.log_one, Real.log_mul (mul_pos (pow_pos (div_pos hR hr₁) M) (norm_pos_iff.mpr hgc)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (pow_pos (div_pos hR hr₁) M).ne' (norm_pos_iff.mpr hgc).ne',
    Real.log_pow, Real.log_exp] at hlog
  have hM_cast : (M : ℝ) = ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := by
    dsimp [M]; push_cast; rfl
  rw [hM_cast] at hlog
  linarith

/-! ### Rational Log & Chebyshev Majorant Certificates for `closedBall (5/2) (5/2)` -/

private lemma log_five_fourths_ge : (2231 / 10000 : ℝ) ≤ Real.log (5 / 4) := by
  have hx0 : (0 : ℝ) ≤ 2231 / 10000 := by norm_num
  have hx1 : |(2231 / 10000 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx1 (show 0 < 5 by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, (2231 / 10000 : ℝ) ^ m / (m.factorial : ℝ) ≤ 1249945 / 1000000 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have herr : |(2231 / 10000 : ℝ)| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ) : ℝ)) ≤
      6 / 1000000 := by
    norm_num [Nat.factorial]
  have hexp : Real.exp (2231 / 10000 : ℝ) ≤ 5 / 4 := by
    have h1 := (abs_sub_le_iff.mp hb).1
    linarith
  calc (2231 / 10000 : ℝ) = Real.log (Real.exp (2231 / 10000)) := (Real.log_exp _).symm
    _ ≤ Real.log (5 / 4) := Real.log_le_log (Real.exp_pos _) hexp

private lemma log_le_of_exp_lower {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (h : y ≤ ∑ m ∈ Finset.range 6, a ^ m / (m.factorial : ℝ)) : Real.log y ≤ a := by
  have hexp : y ≤ Real.exp a := h.trans (Real.sum_le_exp_of_nonneg ha 6)
  calc Real.log y ≤ Real.log (Real.exp a) := Real.log_le_log hy hexp
    _ = a := Real.log_exp a

private lemma log_1000_div_629_le : Real.log (1000 / 629 : ℝ) ≤ 464 / 1000 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_45_div_34_le : Real.log (45 / 34 : ℝ) ≤ 281 / 1000 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_16_div_5_le : Real.log (16 / 5 : ℝ) ≤ 117 / 100 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_273_div_100_le : Real.log (273 / 100 : ℝ) ≤ 101 / 100 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_2_le_70_100 : Real.log (2 : ℝ) ≤ 70 / 100 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_1371_div_1000_le : Real.log (1371 / 1000 : ℝ) ≤ 32 / 100 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private lemma log_5_div_4_le : Real.log (5 / 4 : ℝ) ≤ 23 / 100 :=
  log_le_of_exp_lower (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])

private def P_exp_poly (w : ℂ) : ℂ :=
  (330013 / 2000000 : ℂ) - (17037 / 62500 : ℂ) * w + (75089 / 500000 : ℂ) * w ^ 2 -
    (631 / 12500 : ℂ) * w ^ 3 + (631 / 80000 : ℂ) * w ^ 4

private def P_const_poly (w : ℂ) : ℂ :=
  (79 / 100 : ℂ) - (23 / 40 : ℂ) * w - (1 / 20 : ℂ) * w ^ 2 + (1 / 8 : ℂ) * w ^ 3

private lemma re_P_exp_poly_on_unit {w : ℂ} (hw : ‖w‖ = 1) :
    (P_exp_poly w).re = (631 / 10000 : ℝ) * (w.re - 3 / 5) ^ 2 * (w.re - 1) ^ 2 := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hy2 : w.im ^ 2 = 1 - w.re ^ 2 := by linarith
  have hw2_re : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]; linarith [hy2]
  have hw2_im : (w ^ 2).im = 2 * w.re * w.im := by
    rw [sq, Complex.mul_im]; ring
  have hy2' : w.im * w.im = 1 - w.re ^ 2 := by rw [← sq]; exact hy2
  have hw3_re : (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re := by
    rw [pow_succ, Complex.mul_re, hw2_re, hw2_im]
    calc (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * w.im * w.im
        = (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * (w.im * w.im) := by ring
      _ = (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * (1 - w.re ^ 2) := by rw [hy2']
      _ = 4 * w.re ^ 3 - 3 * w.re := by ring
  have hw3_im : (w ^ 3).im = (4 * w.re ^ 2 - 1) * w.im := by
    rw [pow_succ, Complex.mul_im, hw2_re, hw2_im]; ring
  have hw4_re : (w ^ 4).re = 8 * w.re ^ 4 - 8 * w.re ^ 2 + 1 := by
    rw [pow_succ, Complex.mul_re, hw3_re, hw3_im]
    calc (4 * w.re ^ 3 - 3 * w.re) * w.re - (4 * w.re ^ 2 - 1) * w.im * w.im
        = (4 * w.re ^ 3 - 3 * w.re) * w.re - (4 * w.re ^ 2 - 1) * (w.im * w.im) := by ring
      _ = (4 * w.re ^ 3 - 3 * w.re) * w.re - (4 * w.re ^ 2 - 1) * (1 - w.re ^ 2) := by rw [hy2']
      _ = 8 * w.re ^ 4 - 8 * w.re ^ 2 + 1 := by ring
  dsimp only [P_exp_poly]
  simp only [add_re, sub_re, mul_re, sub_zero, zero_mul,
    show ((330013 : ℂ) / 2000000).re = 330013 / 2000000 by norm_num,
    show ((17037 : ℂ) / 62500).re = 17037 / 62500 by norm_num,
    show ((17037 : ℂ) / 62500).im = 0 by norm_num,
    show ((75089 : ℂ) / 500000).re = 75089 / 500000 by norm_num,
    show ((75089 : ℂ) / 500000).im = 0 by norm_num,
    show ((631 : ℂ) / 12500).re = 631 / 12500 by norm_num,
    show ((631 : ℂ) / 12500).im = 0 by norm_num,
    show ((631 : ℂ) / 80000).re = 631 / 80000 by norm_num,
    show ((631 : ℂ) / 80000).im = 0 by norm_num]
  rw [hw2_re, hw3_re, hw4_re]
  ring

private lemma re_P_const_poly_on_unit {w : ℂ} (hw : ‖w‖ = 1) :
    (P_const_poly w).re =
      21 / 25 - (19 / 20 : ℝ) * w.re - (1 / 10 : ℝ) * w.re ^ 2 + (1 / 2 : ℝ) * w.re ^ 3 := by
  have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    rw [one_pow, Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have hy2 : w.im ^ 2 = 1 - w.re ^ 2 := by linarith
  have hw2_re : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    rw [sq, Complex.mul_re]; linarith [hy2]
  have hw2_im : (w ^ 2).im = 2 * w.re * w.im := by
    rw [sq, Complex.mul_im]; ring
  have hy2' : w.im * w.im = 1 - w.re ^ 2 := by rw [← sq]; exact hy2
  have hw3_re : (w ^ 3).re = 4 * w.re ^ 3 - 3 * w.re := by
    rw [pow_succ, Complex.mul_re, hw2_re, hw2_im]
    calc (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * w.im * w.im
        = (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * (w.im * w.im) := by ring
      _ = (2 * w.re ^ 2 - 1) * w.re - 2 * w.re * (1 - w.re ^ 2) := by rw [hy2']
      _ = 4 * w.re ^ 3 - 3 * w.re := by ring
  dsimp only [P_const_poly]
  simp only [add_re, sub_re, mul_re,
    show ((79 : ℂ) / 100).re = 79 / 100 by norm_num,
    show ((23 : ℂ) / 40).re = 23 / 40 by norm_num,
    show ((23 : ℂ) / 40).im = 0 by norm_num,
    show ((1 : ℂ) / 20).re = 1 / 20 by norm_num,
    show ((1 : ℂ) / 20).im = 0 by norm_num,
    show ((1 : ℂ) / 8).re = 1 / 8 by norm_num,
    show ((1 : ℂ) / 8).im = 0 by norm_num]
  rw [hw2_re, hw3_re]
  ring

private lemma p_exp_ge_linear (x : ℝ) :
    -(2 / 5 : ℝ) - x ≤ (631 / 10000 : ℝ) * (x - 3 / 5) ^ 2 * (x - 1) ^ 2 := by
  have hsos : (631 / 10000 : ℝ) * (x - 3 / 5) ^ 2 * (x - 1) ^ 2 + x + 2 / 5 =
      (631 / 10000 : ℝ) * (x ^ 2 - (8 / 5) * x - 97 / 50) ^ 2 +
        (80137 / 250000 : ℝ) * (x + 304452 / 400685) ^ 2 + 336021261 / 2003425000000 := by
    ring
  nlinarith [sq_nonneg (x ^ 2 - (8 / 5 : ℝ) * x - 97 / 50),
    sq_nonneg (x + (304452 / 400685 : ℝ))]

private lemma backlund_boundary_majorant {T' : ℝ} (hT : 17 ≤ T')
    {z : ℂ} (hz : ‖z - (5 / 2 : ℂ)‖ = 5 / 2) :
    ‖(riemannZeta (z + (T' : ℂ) * I) + riemannZeta (z - (T' : ℂ) * I)) / 2‖ ≤
      Real.exp (P_exp_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) * (Real.log (T' + 11 / 2) : ℂ) +
        P_const_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ))).re := by
  have hT_pos : 0 < T' := by linarith
  set L : ℝ := Real.log (T' + 11 / 2)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hz_im : |z.im| ≤ 5 / 2 := by
    have h2 : |z.im| = |(z - (5 / 2 : ℂ)).im| := by simp
    rw [h2]; exact (Complex.abs_im_le_norm _).trans hz.le
  set w : ℂ := (z - (5 / 2 : ℂ)) / (5 / 2 : ℂ)
  have hw_norm : ‖w‖ = 1 := by
    have h52 : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by norm_num
    have hn52 : ‖(5 / 2 : ℂ)‖ = 5 / 2 := by
      rw [h52, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    dsimp [w]; rw [norm_div, hz, hn52]; norm_num
  set x : ℝ := w.re
  have hx_bounds : -1 ≤ x ∧ x ≤ 1 := by
    have : |x| ≤ 1 := by rw [← hw_norm]; exact Complex.abs_re_le_norm w
    exact abs_le.mp this
  have hz_re_eq : z.re = (5 / 2 : ℝ) * (1 + x) := by
    have h1 : x = (z.re - 5 / 2) / (5 / 2) := by
      dsimp [x, w]
      have h52 : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by norm_num
      rw [h52, Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  set px : ℝ := (631 / 10000 : ℝ) * (x - 3 / 5) ^ 2 * (x - 1) ^ 2
  set qx : ℝ := 21 / 25 - (19 / 20 : ℝ) * x - (1 / 10 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x ^ 3
  have hPre : (P_exp_poly w * (L : ℂ) + P_const_poly w).re = px * L + qx := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      re_P_exp_poly_on_unit hw_norm, re_P_const_poly_on_unit hw_norm]
  have hpx_nn : 0 ≤ px := by dsimp [px]; positivity
  have hzeta_pm : ∀ s : ℂ, s.re = z.re → 14 ≤ |s.im| → |s.im| + 3 ≤ T' + 11 / 2 →
      ‖riemannZeta s‖ ≤ Real.exp (px * L + qx) := by
    intro s hsre hsim_lo hsim_hi
    by_cases h1 : x ≤ -2 / 5
    · have hs0 : 0 ≤ s.re := by linarith [hz_re_eq, hx_bounds.1]
      have hs32 : s.re ≤ 3 / 2 := by linarith [hz_re_eq, h1]
      have hstrip := norm_riemannZeta_strip_le hs0 hs32 hsim_lo
      have hexp_eq : (3 / 5 : ℝ) * (1 - 2 * s.re / 3) = -(2 / 5 : ℝ) - x := by
        rw [hsre, hz_re_eq]; ring
      rw [hexp_eq] at hstrip
      have hexp_nn : 0 ≤ -(2 / 5 : ℝ) - x := by linarith
      have hpow_le : (|s.im| + 3) ^ (-(2 / 5 : ℝ) - x) ≤ (T' + 11 / 2) ^ (-(2 / 5 : ℝ) - x) :=
        Real.rpow_le_rpow (by positivity) hsim_hi hexp_nn
      have hq_ge : (117 / 100 : ℝ) ≤ qx := by
        have hid : qx - 117 / 100 =
            (4 / 5 - x / 2) * (x + 1) * (-(2 / 5) - x) + (-(3 / 100) * x - 1 / 100) := by
          dsimp [qx]; ring
        have ht1 : 0 ≤ (4 / 5 - x / 2) * (x + 1) * (-(2 / 5) - x) :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith [hx_bounds.1])) (by linarith)
        linarith
      have h16 : (16 / 5 : ℝ) ≤ Real.exp qx := by
        calc (16 / 5 : ℝ) = Real.exp (Real.log (16 / 5)) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp qx := Real.exp_le_exp.mpr (log_16_div_5_le.trans hq_ge)
      have hpow_exp : (T' + 11 / 2) ^ (-(2 / 5 : ℝ) - x) ≤ Real.exp (px * L) := by
        rw [Real.rpow_def_of_pos (by linarith), show L = Real.log (T' + 11 / 2) from rfl, mul_comm]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (p_exp_ge_linear x) hL_pos.le)
      calc ‖riemannZeta s‖
          ≤ (16 / 5 : ℝ) * (|s.im| + 3) ^ (-(2 / 5 : ℝ) - x) := hstrip
        _ ≤ (16 / 5 : ℝ) * (T' + 11 / 2) ^ (-(2 / 5 : ℝ) - x) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ Real.exp qx * Real.exp (px * L) :=
            mul_le_mul h16 hpow_exp (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
        _ = Real.exp (px * L + qx) := by rw [← Real.exp_add, add_comm]
    · push Not at h1
      have hpxL_nn : 0 ≤ px * L := mul_nonneg hpx_nn hL_pos.le
      by_cases h2 : x ≤ -1 / 5
      · have hs32 : 3 / 2 ≤ s.re := by linarith [hsre, hz_re_eq, h1]
        have hq_ge : (101 / 100 : ℝ) ≤ qx := by
          have hid : qx - (1022 / 1000 : ℝ) =
              (-(1 / 5) - x) * (19 / 20 + (x - 1 / 5) / 10 - (x ^ 2 - x / 5 + 1 / 25) / 2) := by
            dsimp [qx]; ring
          have hfac2 : 0 ≤ 19 / 20 + (x - 1 / 5) / 10 - (x ^ 2 - x / 5 + 1 / 25) / 2 := by
            nlinarith
          nlinarith
        calc ‖riemannZeta s‖ ≤ 273 / 100 := norm_riemannZeta_re_ge_three_halves hs32
          _ = Real.exp (Real.log (273 / 100)) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (px * L + qx) := Real.exp_le_exp.mpr (by linarith [log_273_div_100_le])
      · push Not at h2
        by_cases h3 : x ≤ 0
        · have hs2 : 2 ≤ s.re := by linarith [hsre, hz_re_eq, h2]
          have hq_ge : (70 / 100 : ℝ) ≤ qx := by
            have hid : qx - 21 / 25 = (-x) * (19 / 20 + x / 10 - x ^ 2 / 2) := by dsimp [qx]; ring
            nlinarith
          have hnorm2 : ‖riemannZeta s‖ ≤ 2 := by
            have := norm_riemannZeta_re_gt_one_le (s := s) (by linarith)
            have hinv : 1 / (s.re - 1) ≤ 1 := by
              rw [div_le_one (by linarith)]; linarith
            linarith
          calc ‖riemannZeta s‖ ≤ 2 := hnorm2
            _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (px * L + qx) := Real.exp_le_exp.mpr (by linarith [log_2_le_70_100])
        · push Not at h3
          by_cases h4 : x ≤ 1 / 5
          · have hs52 : 5 / 2 ≤ s.re := by linarith [hsre, hz_re_eq, h3]
            have hq_ge : (32 / 100 : ℝ) ≤ qx := by
              have hid : qx - 65 / 100 =
                  (1 / 5 - x) * (19 / 20 + (x + 1 / 5) / 10 - (x ^ 2 + x / 5 + 1 / 25) / 2) := by
                dsimp [qx]; ring
              nlinarith
            calc ‖riemannZeta s‖ ≤ 1371 / 1000 := norm_riemannZeta_re_ge_five_halves hs52
              _ = Real.exp (Real.log (1371 / 1000)) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (px * L + qx) := Real.exp_le_exp.mpr (by linarith [log_1371_div_1000_le])
          · push Not at h4
            have hs3 : 3 ≤ s.re := by linarith [hsre, hz_re_eq, h4]
            have hq_ge : (23 / 100 : ℝ) ≤ qx := by
              have hid : qx - 23 / 100 =
                  (1 / 2 : ℝ) * (x + 31 / 20) * (x - 7 / 8) ^ 2 + (15 / 640 : ℝ) * x +
                    1065 / 64000 := by
                dsimp [qx]; ring
              nlinarith [sq_nonneg (x - 7 / 8 : ℝ)]
            calc ‖riemannZeta s‖ ≤ 5 / 4 := norm_riemannZeta_re_ge_three hs3
              _ = Real.exp (Real.log (5 / 4)) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (px * L + qx) := Real.exp_le_exp.mpr (by linarith [log_5_div_4_le])
  rw [abs_le] at hz_im
  have hp_im_lo : 14 ≤ |(z + (T' : ℂ) * I).im| := by
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [abs_of_pos (by linarith)]; linarith
  have hp_im_hi : |(z + (T' : ℂ) * I).im| + 3 ≤ T' + 11 / 2 := by
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [abs_of_pos (by linarith)]; linarith
  have hm_im_lo : 14 ≤ |(z - (T' : ℂ) * I).im| := by
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [abs_of_neg (by linarith)]; linarith
  have hm_im_hi : |(z - (T' : ℂ) * I).im| + 3 ≤ T' + 11 / 2 := by
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    rw [abs_of_neg (by linarith)]; linarith
  have hbp := hzeta_pm (z + (T' : ℂ) * I) (by simp) hp_im_lo hp_im_hi
  have hbm := hzeta_pm (z - (T' : ℂ) * I) (by simp) hm_im_lo hm_im_hi
  change ‖(riemannZeta (z + (T' : ℂ) * I) + riemannZeta (z - (T' : ℂ) * I)) / 2‖ ≤
    Real.exp (P_exp_poly w * (L : ℂ) + P_const_poly w).re
  rw [hPre]
  calc ‖(riemannZeta (z + (T' : ℂ) * I) + riemannZeta (z - (T' : ℂ) * I)) / 2‖
      = ‖riemannZeta (z + (T' : ℂ) * I) + riemannZeta (z - (T' : ℂ) * I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖riemannZeta (z + (T' : ℂ) * I)‖ + ‖riemannZeta (z - (T' : ℂ) * I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp (px * L + qx) := by linarith

private lemma differentiableOn_backlund_P (L : ℝ) :
    DifferentiableOn ℂ
      (fun z : ℂ => P_exp_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) * (L : ℂ) +
        P_const_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ)))
      (closedBall (5 / 2 : ℂ) (5 / 2)) := by
  intro z _
  have hw : DifferentiableAt ℂ (fun u : ℂ => (u - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) z :=
    (differentiableAt_id.fun_sub (differentiableAt_const _)).div_const _
  have hp1 : DifferentiableAt ℂ (fun u => P_exp_poly ((u - (5 / 2 : ℂ)) / (5 / 2 : ℂ))) z := by
    unfold P_exp_poly
    exact (((((differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_mul hw)).fun_add
      ((differentiableAt_const _).fun_mul (hw.fun_pow 2))).fun_sub
      ((differentiableAt_const _).fun_mul (hw.fun_pow 3))).fun_add
      ((differentiableAt_const _).fun_mul (hw.fun_pow 4)))
  have hp2 : DifferentiableAt ℂ (fun u => P_const_poly ((u - (5 / 2 : ℂ)) / (5 / 2 : ℂ))) z := by
    unfold P_const_poly
    exact ((((differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_mul hw)).fun_sub
      ((differentiableAt_const _).fun_mul (hw.fun_pow 2))).fun_add
      ((differentiableAt_const _).fun_mul (hw.fun_pow 3)))
  exact ((hp1.fun_mul (differentiableAt_const _)).fun_add hp2).differentiableWithinAt

private lemma re_backlund_P_center (L : ℝ) :
    (P_exp_poly (((5 / 2 : ℂ) - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) * (L : ℂ) +
      P_const_poly (((5 / 2 : ℂ) - (5 / 2 : ℂ)) / (5 / 2 : ℂ))).re =
      (330013 / 2000000 : ℝ) * L + 79 / 100 := by
  have hP0 : P_exp_poly (((5 / 2 : ℂ) - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) * (L : ℂ) +
      P_const_poly (((5 / 2 : ℂ) - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) =
      (((330013 / 2000000 : ℝ) * L + 79 / 100 : ℝ) : ℂ) := by
    unfold P_exp_poly P_const_poly; push_cast; ring
  rw [hP0, Complex.ofReal_re]

private lemma backlund_zero_count_arith {S_m L logT R_g : ℝ}
    (hsum_nn : 0 ≤ S_m) (hlogT_nn : 0 ≤ logT)
    (hZ : S_m * Real.log (5 / 4) ≤ (330013 / 2000000 : ℝ) * L + 79 / 100 - R_g)
    (hL_le : L ≤ logT + 281 / 1000)
    (hneg_R : -R_g ≤ 464 / 1000) :
    S_m ≤ (740 / 1000 : ℝ) * logT + 583 / 100 := by
  have hmul := mul_le_mul_of_nonneg_left log_five_fourths_ge hsum_nn
  have hLmul := mul_le_mul_of_nonneg_left hL_le (by norm_num : (0 : ℝ) ≤ 330013 / 2000000)
  linarith

private lemma backlund_zeta_real_zero_count {T' : ℝ} (hT : 17 ≤ T') :
    ∃ Z_real : Finset ℝ,
      (∀ x ∈ Set.Ioo (1 / 2 : ℝ) (5 / 2),
        (riemannZeta ((x : ℂ) + (T' : ℂ) * I)).re = 0 → x ∈ Z_real) ∧
      (Z_real.card : ℝ) ≤ (740 / 1000 : ℝ) * Real.log T' + 583 / 100 := by
  let g : ℂ → ℂ := fun z =>
    (riemannZeta (z + (T' : ℂ) * I) + riemannZeta (z - (T' : ℂ) * I)) / 2
  have hT_pos : 0 < T' := by linarith
  have hball_im : ∀ z ∈ closedBall (5 / 2 : ℂ) (5 / 2), |z.im| ≤ 5 / 2 := by
    intro z hz
    have h1 : ‖z - (5 / 2 : ℂ)‖ ≤ 5 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h2 : |z.im| = |(z - (5 / 2 : ℂ)).im| := by simp
    rw [h2]; exact (Complex.abs_im_le_norm _).trans h1
  have hball_re : ∀ z ∈ closedBall (5 / 2 : ℂ) (5 / 2), 0 ≤ z.re ∧ z.re ≤ 5 := by
    intro z hz
    have h1 : ‖z - (5 / 2 : ℂ)‖ ≤ 5 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have h2 : |z.re - 5 / 2| ≤ 5 / 2 := by
      have : (z - (5 / 2 : ℂ)).re = z.re - 5 / 2 := by simp
      rw [← this]; exact (Complex.abs_re_le_norm _).trans h1
    rw [abs_le] at h2; constructor <;> linarith
  have hne1_pm : ∀ z ∈ closedBall (5 / 2 : ℂ) (5 / 2),
      z + (T' : ℂ) * I ≠ 1 ∧ z - (T' : ℂ) * I ≠ 1 := by
    intro z hz
    have him := hball_im z hz
    rw [abs_le] at him
    constructor <;> intro h <;> (have hi := congrArg Complex.im h; simp at hi; linarith)
  have hg_diff : DifferentiableOn ℂ g (closedBall (5 / 2 : ℂ) (5 / 2)) := by
    intro z hz
    obtain ⟨hp, hm⟩ := hne1_pm z hz
    have hd1 : DifferentiableAt ℂ (fun w => riemannZeta (w + (T' : ℂ) * I)) z :=
      (differentiableAt_riemannZeta hp).comp z (differentiableAt_id.add_const _)
    have hd2 : DifferentiableAt ℂ (fun w => riemannZeta (w - (T' : ℂ) * I)) z :=
      (differentiableAt_riemannZeta hm).comp z (differentiableAt_id.sub_const _)
    exact ((hd1.add hd2).div_const 2).differentiableWithinAt
  have hg_ofReal : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 →
      g (x : ℂ) = ((riemannZeta ((x : ℂ) + (T' : ℂ) * I)).re : ℂ) := by
    intro x hne
    dsimp only [g]
    have hconj_arg : (x : ℂ) - (T' : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (T' : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [hconj_arg, riemannZeta_conj hne, Complex.add_conj]
    push_cast; ring
  have hgc_val : g (5 / 2 : ℂ) = ((riemannZeta ((5 / 2 : ℂ) + (T' : ℂ) * I)).re : ℂ) := by
    have h52 : (5 / 2 : ℂ) = ((5 / 2 : ℝ) : ℂ) := by norm_num
    rw [h52]
    exact hg_ofReal (5 / 2) (by rw [← h52]; exact (hne1_pm (5 / 2) (mem_closedBall_self (by norm_num))).1)
  have hgc_ge : (629 / 1000 : ℝ) ≤ ‖g (5 / 2 : ℂ)‖ := by
    rw [hgc_val, Complex.norm_real, Real.norm_eq_abs]
    have hre := re_riemannZeta_of_re_ge_five_halves (s := (5 / 2 : ℂ) + (T' : ℂ) * I)
      (by simp)
    exact hre.trans (le_abs_self _)
  have hgc_ne : g (5 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hgc_ge)
  -- Majorant holomorphic function `P`
  set L : ℝ := Real.log (T' + 11 / 2)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  let P : ℂ → ℂ := fun z =>
    P_exp_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ)) * (L : ℂ) +
      P_const_poly ((z - (5 / 2 : ℂ)) / (5 / 2 : ℂ))
  have hP_diff : DifferentiableOn ℂ P (closedBall (5 / 2 : ℂ) (5 / 2)) :=
    differentiableOn_backlund_P L
  have hbd : ∀ z : ℂ, ‖z - (5 / 2 : ℂ)‖ = 5 / 2 → ‖g z‖ ≤ Real.exp (P z).re :=
    fun z hz => backlund_boundary_majorant hT hz
  -- Apply Blaschke–`AbsMax` on `closedBall (5/2) (5/2)` with inner radius `r₁ = 2`
  obtain ⟨Z, hZ_iff, hZ_ord, hZ_bound⟩ :=
    blaschke_fourier_zero_count_le g P (5 / 2 : ℂ) (5 / 2) 2 (by norm_num) (by norm_num)
      hg_diff hgc_ne hP_diff hbd
  -- Evaluate `(P (5/2)).re`
  have hPc : (P (5 / 2 : ℂ)).re = (330013 / 2000000 : ℝ) * L + 79 / 100 :=
    re_backlund_P_center L
  -- Bound `∑ m_ρ ≤ (740 / 1000) * log T' + 583 / 100`
  have hL_le : L ≤ Real.log T' + 281 / 1000 := by
    have hfac : T' + 11 / 2 ≤ T' * (45 / 34) := by linarith [hT]
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < T' + 11 / 2) hfac
    rw [Real.log_mul hT_pos.ne' (by norm_num)] at h1
    exact h1.trans (add_le_add le_rfl log_45_div_34_le)
  have hneg_log_gc : -Real.log ‖g (5 / 2 : ℂ)‖ ≤ 464 / 1000 := by
    have h1 : Real.log (629 / 1000 : ℝ) ≤ Real.log ‖g (5 / 2 : ℂ)‖ :=
      Real.log_le_log (by norm_num) hgc_ge
    have h2 : -Real.log (629 / 1000 : ℝ) = Real.log (1000 / 629 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    exact (neg_le_neg h1).trans (h2 ▸ log_1000_div_629_le)
  have hM_le : (∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) ≤
      (740 / 1000 : ℝ) * Real.log T' + 583 / 100 := by
    have hratio_eq : ((5 / 2 : ℝ) / 2) = 5 / 4 := by norm_num
    have hZ' : (∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ)) * Real.log (5 / 4) ≤
        (330013 / 2000000 : ℝ) * L + 79 / 100 - Real.log ‖g (5 / 2 : ℂ)‖ := by
      rw [← hratio_eq, ← hPc]; exact hZ_bound
    exact backlund_zero_count_arith
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith only [hT]))
      hZ' hL_le hneg_log_gc
  -- Real zeros of `Re(ζ(x + i T'))` in `(1/2, 5/2)` inject into `Z`
  let Z_real : Finset ℝ := Z.image Complex.re
  refine ⟨Z_real, ?_, ?_⟩
  · intro x hx h0
    have hx_ne1 : (x : ℂ) + (T' : ℂ) * I ≠ 1 := by
      intro h
      have hi := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero] at hi
      linarith only [hi, hT]
    have hgx : g (x : ℂ) = 0 := by rw [hg_ofReal x hx_ne1, h0, Complex.ofReal_zero]
    have hx_ball : (x : ℂ) ∈ closedBall (5 / 2 : ℂ) 2 := by
      have hsub : (x : ℂ) - (5 / 2 : ℂ) = ((x - 5 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [mem_closedBall, dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hxZ : (x : ℂ) ∈ Z := (hZ_iff (x : ℂ)).mpr ⟨hx_ball, hgx⟩
    exact Finset.mem_image.mpr ⟨(x : ℂ), hxZ, Complex.ofReal_re x⟩
  · have h1 : (Z_real.card : ℝ) ≤ (Z.card : ℝ) := by
      exact_mod_cast Finset.card_image_le (f := Complex.re) (s := Z)
    have h2 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) := by
      calc (Z.card : ℝ) = ∑ _ρ ∈ Z, (1 : ℝ) := by simp
        _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) :=
          Finset.sum_le_sum fun ρ hρ => by exact_mod_cast hZ_ord ρ hρ
    exact (h1.trans h2).trans hM_le

/-- Backlund + Blaschke–Chebyshev bound on the horizontal `ζ'/ζ` edge (`17 ≤ T'`). -/
lemma backlund_zeta_horizontal_le {T' : ℝ} (hT : 17 ≤ T')
    (hnozero : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0) :
    -(1 / Real.pi) *
        (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
            riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im) ≤
      (740 / 1000 : ℝ) * Real.log T' + 683 / 100 := by
  obtain ⟨Z_real, hZ_real_spec, hcard_le⟩ := backlund_zeta_real_zero_count hT
  let F : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + (T' : ℂ) * I)
  let F' : ℝ → ℂ := fun x => deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I)
  have hne1_hor : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_add, add_zero] at hi
    linarith only [hi, hT]
  have hF_deriv : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), HasDerivAt F (F' x) x := by
    intro x _
    have hdz := (differentiableAt_riemannZeta (hne1_hor x)).hasDerivAt
    have hline : HasDerivAt (fun t : ℂ => t + (T' : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).add_const ((T' : ℂ) * I)
    have hcomp := (hdz.comp (x : ℂ) hline).comp_ofReal
    simpa only [mul_one, Function.comp_def] using hcomp
  have hF'_cont : ContinuousOn F' (Set.Icc (1 / 2 : ℝ) (5 / 2)) := by
    have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
    have hd_cont : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
      fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
    exact (hd_cont.comp_continuous (Complex.continuous_ofReal.add continuous_const) hne1_hor).continuousOn
  have hback := backlund_horizontal_arg_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)
    hF_deriv hF'_cont hnozero Z_real hZ_real_spec
  exact hback.trans (by linarith only [hcard_le])

/-! ## Section 4: Argument Principle on `[-3/2, 5/2] × [-T', T']` → `riemannVonMangoldt_upper` -/

private lemma analyticOrderNatAt_xi_eq_zeta {p : ℂ} (hp : p.re = 1 / 2) :
    analyticOrderNatAt xi p = analyticOrderNatAt riemannZeta p := by
  have hp_re : -2 < p.re := by linarith
  have hp0 : p ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hp1 : p ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hopen : IsOpen (({w : ℂ | -2 < w.re} \ {(0 : ℂ)}) \ {(1 : ℂ)}) :=
    ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton).sdiff
      isClosed_singleton
  have hev : xi =ᶠ[𝓝 p] fun w => riemannZeta w * (w * (w - 1) * Gammaℝ w) := by
    filter_upwards [hopen.mem_nhds ⟨⟨hp_re, hp0⟩, hp1⟩] with w hw
    simpa [mul_assoc] using xi_eq_mul_riemannZeta_of_re_gt_neg_two hw.1.1 hw.1.2 hw.2
  have han_z : AnalyticAt ℂ riemannZeta p := analyticAt_riemannZeta hp1
  have han_g : AnalyticAt ℂ (fun w => w * (w - 1) * Gammaℝ w) p := by
    have hdg : DifferentiableOn ℂ (fun w => w * (w - 1) * Gammaℝ w)
        ({w : ℂ | -2 < w.re} \ {(0 : ℂ)}) := fun w hw =>
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (differentiableAt_Gammaℝ_of_re_gt_neg_two hw.1 hw.2)).differentiableWithinAt
    exact (hdg.analyticOnNhd
      ((isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton)) p ⟨hp_re, hp0⟩
  have hg_ne : p * (p - 1) * Gammaℝ p ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp0 (sub_ne_zero.mpr hp1)) (Gammaℝ_ne_zero_of_re_gt_neg_two hp_re hp0)
  have hord_g : analyticOrderAt (fun w => w * (w - 1) * Gammaℝ w) p = 0 :=
    han_g.analyticOrderAt_eq_zero.mpr hg_ne
  have hord : analyticOrderAt xi p = analyticOrderAt riemannZeta p := by
    rw [analyticOrderAt_congr hev]
    change analyticOrderAt (riemannZeta * fun w => w * (w - 1) * Gammaℝ w) p = _
    rw [analyticOrderAt_mul han_z han_g, hord_g, add_zero]
  simp only [analyticOrderNatAt, hord]

private lemma analyticOrderNatAt_xi_conj (p : ℂ) :
    analyticOrderNatAt xi (starRingEnd ℂ p) = analyticOrderNatAt xi p := by
  -- Use `xi (conj z) = conj (xi z)` and `analyticOrderAt_eq_natCast`
  have hnotzero : ∀ q : ℂ, ¬ ∀ᶠ w in 𝓝 q, xi w = 0 := by
    intro q hq
    have h0 := (differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ q) hq (mem_univ (1 : ℂ))
    rw [xi_one] at h0; exact one_ne_zero h0
  have haux : ∀ q : ℂ, analyticOrderNatAt xi q ≤ analyticOrderNatAt xi (starRingEnd ℂ q) := by
    intro q
    set n := analyticOrderNatAt xi q
    have htop : analyticOrderAt xi q ≠ ⊤ := by rw [Ne, analyticOrderAt_eq_top]; exact hnotzero q
    have hord : analyticOrderAt xi q = (n : ℕ∞) := (Nat.cast_analyticOrderNatAt htop).symm
    obtain ⟨g, hg, hg0, hfg⟩ := (differentiable_xi.analyticAt q).analyticOrderAt_eq_natCast.mp hord
    -- `xi w = (w - conj q)^n * conj(g(conj w))` near `conj q`
    let g' : ℂ → ℂ := fun w => starRingEnd ℂ (g (starRingEnd ℂ w))
    have hg'_an : AnalyticAt ℂ g' (starRingEnd ℂ q) := by
      -- Differentiable in a neighborhood of `conj q` since `g` is analytic at `q`
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
      have hdiff : DifferentiableOn ℂ g' (ball (starRingEnd ℂ q) r) := by
        intro w hw
        have hcw : starRingEnd ℂ w ∈ ball q r := by
          rw [mem_ball, dist_eq_norm] at hw ⊢
          have : starRingEnd ℂ w - q = starRingEnd ℂ (w - starRingEnd ℂ q) := by simp
          rw [this, Complex.norm_conj]; exact hw
        have hd := (hball hcw).differentiableAt.hasDerivAt
        exact (hasDerivAt_conj_comp hd).differentiableAt.differentiableWithinAt
      exact (hdiff.analyticOnNhd isOpen_ball) (starRingEnd ℂ q) (mem_ball_self hr)
    have hg'_ne : g' (starRingEnd ℂ q) ≠ 0 := by
      dsimp [g']; simp [hg0]
    have hfg' : ∀ᶠ w in 𝓝 (starRingEnd ℂ q), xi w = (w - starRingEnd ℂ q) ^ n * g' w := by
      have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
      have hcq : starRingEnd ℂ (starRingEnd ℂ q) = q := by simp
      have hpre : ∀ᶠ w in 𝓝 (starRingEnd ℂ q),
          xi (starRingEnd ℂ w) = (starRingEnd ℂ w - q) ^ n • g (starRingEnd ℂ w) :=
        hcont.continuousAt.tendsto.eventually (by rwa [hcq])
      filter_upwards [hpre] with w hw
      have hxiw : xi w = starRingEnd ℂ (xi (starRingEnd ℂ w)) := by rw [xi_conj]; simp
      rw [hxiw, hw, smul_eq_mul, map_mul, map_pow, map_sub]
      simp [g']
    have htop' : analyticOrderAt xi (starRingEnd ℂ q) ≠ ⊤ := by
      rw [Ne, analyticOrderAt_eq_top]; exact hnotzero _
    have hord' : analyticOrderAt xi (starRingEnd ℂ q) = (n : ℕ∞) := by
      rw [analyticOrderAt_congr hfg']
      change analyticOrderAt (((fun w : ℂ => w - starRingEnd ℂ q) ^ n) * g') (starRingEnd ℂ q) = _
      have han_lin : AnalyticAt ℂ (fun w : ℂ => w - starRingEnd ℂ q) (starRingEnd ℂ q) :=
        analyticAt_id.sub analyticAt_const
      rw [analyticOrderAt_mul (han_lin.pow n) hg'_an,
        hg'_an.analyticOrderAt_eq_zero.mpr hg'_ne, add_zero,
        analyticOrderAt_pow han_lin, analyticOrderAt_id_sub_const_self]
      simp
    have hnat' : analyticOrderNatAt xi (starRingEnd ℂ q) = n := by
      have := Nat.cast_analyticOrderNatAt htop'
      rw [hord'] at this
      exact_mod_cast this
    exact hnat'.ge
  exact le_antisymm (by simpa using haux (starRingEnd ℂ p)) (haux p)

lemma analyticOrderNatAt_riemannZeta_conj {p : ℂ} (hp : p.re = 1 / 2) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ p) = analyticOrderNatAt riemannZeta p := by
  have hcp : (starRingEnd ℂ p).re = 1 / 2 := by simpa using hp
  rw [← analyticOrderNatAt_xi_eq_zeta hcp, ← analyticOrderNatAt_xi_eq_zeta hp]
  exact analyticOrderNatAt_xi_conj p

private lemma rvm_transfer_bump {T T' : ℝ} (hT : 17 ≤ T) (hT_lt_T' : T < T')
    (hT'_lt : T' < T + 1 / 100) :
    (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
        (740 / 1000 : ℝ) * Real.log T' + 877 / 100 ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
        (745 / 1000 : ℝ) * Real.log T + (89 / 10 : ℝ) := by
  have hT_pos : 0 < T := by linarith
  have hT'_pos : 0 < T' := by linarith
  have hpi_ge : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have hmain_bump :
      (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      (2 / 1000 : ℝ) * Real.log T := by
    let M : ℝ → ℝ := fun t => (t / (2 * Real.pi)) * Real.log (t / (2 * Real.pi * Real.exp 1))
    let M' : ℝ → ℝ := fun t => (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))
    have hdM : ∀ t ∈ Set.uIcc T T', HasDerivAt M (M' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hT_lt_T'.le] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun u : ℝ => u / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
        simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
      have h2 : HasDerivAt (fun u : ℝ => Real.log (u / (2 * Real.pi * Real.exp 1))) (1 / t) t := by
        have hlin : HasDerivAt (fun u : ℝ => u / (2 * Real.pi * Real.exp 1))
            (1 / (2 * Real.pi * Real.exp 1)) t := by
          simpa using (hasDerivAt_id t).div_const (2 * Real.pi * Real.exp 1)
        refine (hlin.log (div_pos ht_pos (by positivity)).ne').congr_deriv ?_
        field_simp [ht_pos.ne', Real.pi_pos.ne', (Real.exp_pos 1).ne']
      refine (h1.fun_mul h2).congr_deriv ?_
      dsimp [M']
      rw [Real.log_div ht_pos.ne' (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_div ht_pos.ne' (by positivity)]
      field_simp [ht_pos.ne', Real.pi_pos.ne']; ring
    have hcontM' : ContinuousOn M' (Set.uIcc T T') := by
      rw [Set.uIcc_of_le hT_lt_T'.le]
      exact continuousOn_const.mul (ContinuousOn.log (continuousOn_id.div_const _)
        fun t ht => (div_pos (by linarith [ht.1]) (by positivity)).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdM hcontM'.intervalIntegrable
    rw [← hftc]
    have hle := intervalIntegral.integral_mono_on hT_lt_T'.le
      hcontM'.intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := (1 / (2 * Real.pi)) * Real.log T))
      fun t ht => by
        dsimp [M']
        have hrat : t / (2 * Real.pi) ≤ T := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [ht.2, hT'_lt, hpi_ge]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos (by linarith [ht.1]) (by positivity)) hrat) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hcoef : (T' - T) * (1 / (2 * Real.pi)) ≤ 2 / 1000 := by
      have h1 : T' - T ≤ 1 / 100 := by linarith
      have h2 : 1 / (2 * Real.pi) ≤ 1 / (2 * (314 / 100)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      nlinarith
    calc ∫ t in T..T', M' t
        ≤ (T' - T) * ((1 / (2 * Real.pi)) * Real.log T) := hle
      _ = ((T' - T) * (1 / (2 * Real.pi))) * Real.log T := by ring
      _ ≤ (2 / 1000 : ℝ) * Real.log T := mul_le_mul_of_nonneg_right hcoef hlogT_nn
  have hlog_bump : Real.log T' ≤ Real.log T + 1 / 1000 := by
    have h1 : T' ≤ T * (1 + 1 / (100 * T)) := by
      have : T * (1 + 1 / (100 * T)) = T + 1 / 100 := by field_simp [hT_pos.ne']
      linarith
    have h2 := Real.log_le_log hT'_pos h1
    rw [Real.log_mul hT_pos.ne' (by positivity)] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (100 * T) by positivity)
    have h4 : 1 / (100 * T) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  linarith

/-- **Explicit One-Sided Riemann–von Mangoldt Upper Bound (`RiemannZetaZerosOnLine`)**:
for every `T ≥ 17` and every finite set `S` of critical-line zeros of `riemannZeta` with
`0 < ρ.im ≤ T`,
`∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ (T / (2π)) * log (T / (2πe)) + (745/1000) * log T + 89/10`. -/
theorem riemannVonMangoldt_upper
    (hRH : CitedPremises.RiemannZetaZerosOnLine)
    {T : ℝ} (hT : 17 ≤ T)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
        (745 / 1000 : ℝ) * Real.log T + (89 / 10 : ℝ) := by
  classical
  -- Step 1: Pick `T' ∈ (T, T + 1/100)` avoiding all zeros of `riemannZeta` on `Re = 1/2`.
  obtain ⟨Z_loc, hZ_loc_iff, _, _, _, _⟩ := SmoothExplicitFormula.local_expansion_zeta_at_height T
  have hT'_exists : ∃ T' : ℝ, T < T' ∧ T' < T + 1 / 100 ∧
      ∀ s : ℂ, s.im = T' → xi s ≠ 0 := by
    have hinf : (Set.Ioo T (T + 1 / 100)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨T', hT'_oo, hT'_notMem⟩ := hinf.exists_notMem_finset (Z_loc.image Complex.im)
    refine ⟨T', hT'_oo.1, hT'_oo.2, fun s hsim hxi0 => hT'_notMem ?_⟩
    rcases (xi_eq_zero_iff_crit hRH s).mp hxi0 with ⟨hre, hs1, hzs⟩
    have hs_ball : s ∈ closedBall ((2 : ℂ) + (T : ℂ) * I) (29 / 16) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖s - ((2 : ℂ) + (T : ℂ) * I)‖ ^ 2 ≤ (29 / 16 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        rw [hre, hsim]
        nlinarith [hT'_oo.1, hT'_oo.2]
      nlinarith [norm_nonneg (s - ((2 : ℂ) + (T : ℂ) * I))]
    have hsZ : s ∈ Z_loc := (hZ_loc_iff s).mpr ⟨hs_ball, hs1, hzs⟩
    exact Finset.mem_image.mpr ⟨s, hsZ, hsim⟩
  obtain ⟨T', hT_lt_T', hT'_lt, hno_xi_T'⟩ := hT'_exists
  have hT'_ge17 : 17 ≤ T' := le_trans hT hT_lt_T'.le
  have hT'_pos : 0 < T' := by linarith
  -- Step 2: Collect all zeros `S_all` of `xi` in `[-3/2, 5/2] × [-T', T']`.
  let stripSpec := fun n : ℤ => SmoothExplicitFormula.local_expansion_zeta_at_height ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n => (Classical.choose (stripSpec n)).filter
    (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T')
  set N_band : ℤ := Int.ceil T' + 1
  let S_all : Finset ℂ := (Finset.Icc (-N_band) N_band).biUnion Z_strip
  have hS_all_iff : ∀ p : ℂ, p ∈ S_all ↔ (xi p = 0 ∧ -T' < p.im ∧ p.im < T') := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨n, _, hpn⟩
      rcases Finset.mem_filter.mp hpn with ⟨hpZ, hre, hlo, hhi⟩
      have hspec := (Classical.choose_spec (stripSpec n)).1 p |>.mp hpZ
      exact ⟨(xi_eq_zero_iff_crit hRH p).mpr ⟨hre, hspec.2.1, hspec.2.2⟩, hlo, hhi⟩
    · rintro ⟨hxi0, hlo, hhi⟩
      rcases (xi_eq_zero_iff_crit hRH p).mp hxi0 with ⟨hre, hp1, hzp⟩
      set n : ℤ := Int.floor p.im
      have hn_lo : (n : ℝ) ≤ p.im := Int.floor_le p.im
      have hn_hi : p.im < (n : ℝ) + 1 := Int.lt_floor_add_one p.im
      have hn_mem : n ∈ Finset.Icc (-N_band) N_band := by
        rw [Finset.mem_Icc]
        have hTceil : T' ≤ (Int.ceil T' : ℝ) := Int.le_ceil T'
        constructor
        · have : ((-N_band : ℤ) : ℝ) < (n : ℝ) + 1 := by
            push_cast [N_band]; linarith
          have : -N_band < n + 1 := by exact_mod_cast this
          lia
        · have : (n : ℝ) ≤ (N_band : ℝ) := by
            push_cast [N_band]; linarith
          exact_mod_cast this
      refine Finset.mem_biUnion.mpr ⟨n, hn_mem, Finset.mem_filter.mpr ⟨?_, hre, hlo, hhi⟩⟩
      refine ((Classical.choose_spec (stripSpec n)).1 p).mpr ⟨?_, hp1, hzp⟩
      rw [mem_closedBall, dist_eq_norm]
      have hsq : ‖p - ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (29 / 16 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im,
          show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
        rw [hre]
        nlinarith
      nlinarith [norm_nonneg (p - ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]
  -- Step 3: Apply `residue_rectangle_simple_poles` to `deriv xi / xi` on `[-3/2, 5/2] × [-T', T']`
  let f : ℂ → ℂ := fun s => deriv xi s / xi s
  have hxi_ne_bd : ∀ s ∈ (Set.Icc (-3 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ),
      xi s ≠ 0 := by
    rintro s ⟨hsR, hsS⟩ hxi0
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    have hsim_ne_pos : s.im ≠ T' := fun h => hno_xi_T' s h hxi0
    have hsim_ne_neg : s.im ≠ -T' := fun h => by
      have hc : xi (starRingEnd ℂ s) = 0 := by rw [xi_conj, hxi0, map_zero]
      exact hno_xi_T' (starRingEnd ℂ s) (by simp [h]) hc
    have hlo : -T' < s.im := lt_of_le_of_ne hsR.2.1 hsim_ne_neg.symm
    have hhi : s.im < T' := lt_of_le_of_ne hsR.2.2 hsim_ne_pos
    exact hsS ((hS_all_iff s).mpr ⟨hxi0, hlo, hhi⟩)
  have hf_diff : DifferentiableOn ℂ f
      ((Set.Icc (-3 / 2 : ℝ) (5 / 2) ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro s hs
    have han : AnalyticAt ℂ xi s := differentiable_xi.analyticAt s
    exact (han.deriv.differentiableAt.fun_div han.differentiableAt (hxi_ne_bd s hs)).differentiableWithinAt
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, f s = ((analyticOrderNatAt xi p : ℕ) : ℂ) / (s - p) + g s := by
    intro p _
    have hnotz : ¬ ∀ᶠ s in 𝓝 p, xi s = 0 := by
      intro hq
      have h0 := (differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ p) hq (mem_univ (1 : ℂ))
      rw [xi_one] at h0; exact one_ne_zero h0
    obtain ⟨g, hg, hfg⟩ := SmoothExplicitFormula.logDeriv_eq_order_div_add_analytic xi p
      (differentiable_xi.analyticAt p) hnotz
    exact ⟨g, hg, hfg.mono fun s hs => hs.2⟩
  have hres := SmoothExplicitFormula.residue_rectangle_simple_poles f (-3 / 2) (5 / 2) (-T') T'
    S_all (fun p => ((analyticOrderNatAt xi p : ℕ) : ℂ))
    (by norm_num) (by linarith)
    (fun p hp => by
      rcases (hS_all_iff p).mp hp with ⟨hxi0, hlo, hhi⟩
      have hre := ((xi_eq_zero_iff_crit hRH p).mp hxi0).1
      rw [hre]; exact ⟨by norm_num, by norm_num, hlo, hhi⟩)
    hf_diff hpoles
  -- Step 4: Fold all 4 sides of `rectBdInt (-3/2) (5/2) (-T') T' f` via `xi_one_sub` and `xi_conj`
  have hf_cont_ver : ContinuousOn (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) (Set.uIcc (-T') T') := by
    refine ContinuousOn.comp hf_diff.continuousOn
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn ?_
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    refine ⟨?_, fun hp => ?_⟩
    · rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc]; simp [hy.1, hy.2]; norm_num
    · have hre := ((xi_eq_zero_iff_crit hRH _).mp ((hS_all_iff _).mp hp).1).1
      simp at hre; norm_num at hre
  have hf_cont_hor : ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T' : ℂ) * I))
      (Set.uIcc (-3 / 2 : ℝ) (5 / 2)) := by
    refine ContinuousOn.comp hf_diff.continuousOn
      (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    refine ⟨?_, fun hp => ?_⟩
    · rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc]; simp [hx.1, hx.2, hT'_pos.le]
    · have hhi := ((hS_all_iff _).mp hp).2.2
      simp at hhi
  -- Symmetry relations for `f`
  have hf_one_sub : ∀ s : ℂ, f (1 - s) = -f s := fun s => by
    dsimp [f]; rw [← xi_neg_logDeriv_eq_one_sub]
  have hf_conj : ∀ s : ℂ, f (starRingEnd ℂ s) = starRingEnd ℂ (f s) := fun s =>
    xi_logDeriv_conj s
  -- Left vertical equals `- right vertical` (with `-I` sign, they ADD!)
  have hver_left : ∫ y in (-T')..T', f (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
      -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcongr : ∀ y : ℝ, f (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        -f (((5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      intro y
      have heq : (((-3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) = 1 - (((5 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · simp; norm_num
        · simp
      rw [heq, hf_one_sub]
    rw [intervalIntegral.integral_congr fun y _ => hcongr y, intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun y : ℝ => f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) (a := -T') (b := T')
    simp only [neg_neg] at hcomp
    exact congrArg Neg.neg hcomp
  -- `∫_{-T'}^{T'} f(5/2 + y*I) = 2 * (∫_0^{T'} Re(f(5/2 + y*I)) : ℂ)`
  have hver_fold : (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re =
      2 * ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
    have h52 : (((5 / 2 : ℝ) : ℂ)) = (5 / 2 : ℂ) := by norm_num
    rw [h52]
    have hint1 : IntervalIntegrable (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) volume (-T') 0 :=
      (hf_cont_ver.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I)) volume 0 T' :=
      (hf_cont_ver.mono (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩)
        (Set.right_mem_uIcc))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, Complex.add_re]
    have hneg : ∫ y in (-T')..(0 : ℝ), f ((5 / 2 : ℂ) + (y : ℂ) * I) =
        ∫ y in (0 : ℝ)..T', starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I)) := by
      have h1 := intervalIntegral.integral_comp_neg (fun y : ℝ => f ((5 / 2 : ℂ) + (y : ℂ) * I))
        (a := 0) (b := T')
      simp only [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun y _ => ?_
      have hc : (5 / 2 : ℂ) + ((-y : ℝ) : ℂ) * I = starRingEnd ℂ ((5 / 2 : ℂ) + (y : ℂ) * I) := by
        simp [map_div₀, map_ofNat]
      rw [hc, hf_conj]
    rw [hneg]
    have hre1 : (∫ y in (0 : ℝ)..T', starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I))).re =
        ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      have hint_c : IntervalIntegrable (fun y : ℝ => starRingEnd ℂ (f ((5 / 2 : ℂ) + (y : ℂ) * I)))
          volume 0 T' :=
        (Complex.continuous_conj.comp_continuousOn
          (hf_cont_ver.mono (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hT'_pos.le⟩)
            (Set.right_mem_uIcc)))).intervalIntegrable
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c]
      exact intervalIntegral.integral_congr fun y _ => by simp
    have hre2 : (∫ y in (0 : ℝ)..T', f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
        ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint2]
      rfl
    rw [hre1, hre2]; ring
  -- Horizontal edges: `Im(∫ f(x - iT') - ∫ f(x + iT')) = -4 * ∫_{1/2}^{5/2} Im(f(x + iT'))`
  have hhor_fold : ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I))).im =
      -4 * ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
    have hbot : ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I) =
        ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I)) :=
      intervalIntegral.integral_congr fun x _ => by
        have hc : (x : ℂ) + ((-T' : ℝ) : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (T' : ℂ) * I) := by
          apply Complex.ext <;> simp
        rw [hc, hf_conj]
    rw [hbot, Complex.sub_im]
    have him1 : (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I))).im =
        -(∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im) := by
      have hint_hc : IntervalIntegrable (fun x : ℝ => starRingEnd ℂ (f ((x : ℂ) + (T' : ℂ) * I)))
          volume (-3 / 2) (5 / 2) :=
        (Complex.continuous_conj.comp_continuousOn hf_cont_hor).intervalIntegrable
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint_hc,
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ => by simp
    have him2 : (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)).im =
        ∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hf_cont_hor.intervalIntegrable]
      rfl
    rw [him1, him2]
    have hint_im1 : IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) volume (-3 / 2) (1 / 2) :=
      (Complex.continuous_im.comp_continuousOn
        (hf_cont_hor.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; norm_num)))).intervalIntegrable
    have hint_im2 : IntervalIntegrable (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) :=
      (Complex.continuous_im.comp_continuousOn
        (hf_cont_hor.mono (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; norm_num) Set.right_mem_uIcc))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_im1 hint_im2]
    have hsym : ∫ x in (-3 / 2 : ℝ)..(1 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im =
        ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => (f ((x : ℂ) + (T' : ℂ) * I)).im) (1 : ℝ) (a := -3 / 2) (b := 1 / 2)
      have ha_eq : (1 : ℝ) - (-3 / 2) = 5 / 2 := by norm_num
      have hb_eq : (1 : ℝ) - (1 / 2) = 1 / 2 := by norm_num
      rw [ha_eq, hb_eq] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have heq : ((1 - x : ℝ) : ℂ) + (T' : ℂ) * I =
          starRingEnd ℂ (1 - ((x : ℂ) + (T' : ℂ) * I)) := by
        apply Complex.ext <;> simp
      rw [heq, hf_conj, hf_one_sub, Complex.conj_im, Complex.neg_im, neg_neg]
    rw [hsym]; ring
  -- Extract imaginary part of `rectBdInt = 2πi * ∑ m_ρ`
  have hsum_all_eq : ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) =
      (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
    have him := congrArg Complex.im hres
    dsimp only [SmoothExplicitFormula.rectBdInt] at him
    rw [hver_left] at him
    have hsimp_lhs :
        ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)) +
          I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
          I * -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))).im =
        4 * ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
      have hrearr :
          ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I)) +
            I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
            I * -(∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
          ((∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
            (∫ x in (-3 / 2 : ℝ)..(5 / 2 : ℝ), f ((x : ℂ) + (T' : ℂ) * I))) +
            2 * (I * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) := by ring
      rw [hrearr, Complex.add_im, hhor_fold, show (2 * (I * ∫ y in (-T')..T',
        f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I))).im =
        2 * (∫ y in (-T')..T', f (((5 / 2 : ℝ) : ℂ) + (y : ℂ) * I)).re by simp, hver_fold]
      ring
    have hsimp_rhs : (2 * (Real.pi : ℂ) * I * ∑ p ∈ S_all, ((analyticOrderNatAt xi p : ℕ) : ℂ)).im =
        2 * Real.pi * ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) := by
      have hsum_cast : (∑ p ∈ S_all, ((analyticOrderNatAt xi p : ℕ) : ℂ)) =
          ((∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsum_cast]
      simp [mul_assoc]
    rw [hsimp_lhs, hsimp_rhs] at him
    have hmul : (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) =
        (2 * ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im))) / Real.pi := by ring
    rw [hmul, eq_div_iff Real.pi_pos.ne']
    linarith
  -- Step 5: Pair `S` with `S.image conj ⊆ S_all` (disjoint!) to get `2 * ∑_S ≤ ∑_{S_all}`
  have hS_sub : S ⊆ S_all := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hre, him0, himT, hz⟩
    have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    exact (hS_all_iff ρ).mpr ⟨(xi_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hρ1, hz⟩,
      by linarith, lt_of_le_of_lt himT hT_lt_T'⟩
  have hSc_sub : S.image (starRingEnd ℂ) ⊆ S_all := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨ρ, hρ, rfl⟩
    rcases hS ρ hρ with ⟨hre, him0, himT, hz⟩
    have hρ1 : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hxi0 : xi ρ = 0 := (xi_eq_zero_iff_crit hRH ρ).mpr ⟨hre, hρ1, hz⟩
    exact (hS_all_iff _).mpr ⟨by rw [xi_conj, hxi0, map_zero],
      by simp; linarith, by simp; linarith⟩
  have hdisj : Disjoint S (S.image (starRingEnd ℂ)) := by
    rw [Finset.disjoint_left]
    intro ρ hρ hρc
    rcases Finset.mem_image.mp hρc with ⟨q, hq, hqeq⟩
    have h1 := (hS ρ hρ).2.1
    have h2 := (hS q hq).2.1
    have him := congrArg Complex.im hqeq
    simp at him; linarith
  have hsum_Sc : ∑ q ∈ S.image (starRingEnd ℂ), (analyticOrderNatAt xi q : ℝ) =
      ∑ ρ ∈ S, (analyticOrderNatAt xi ρ : ℝ) := by
    rw [Finset.sum_image fun a _ b _ h => by simpa using congrArg (starRingEnd ℂ) h]
    exact Finset.sum_congr rfl fun ρ _ => by rw [analyticOrderNatAt_xi_conj]
  have hS_le_half : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (1 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) := by
    have heq_ord : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) =
        ∑ ρ ∈ S, (analyticOrderNatAt xi ρ : ℝ) :=
      Finset.sum_congr rfl fun ρ hρ => by rw [analyticOrderNatAt_xi_eq_zeta (hS ρ hρ).1]
    have hle_all : ∑ ρ ∈ S ∪ S.image (starRingEnd ℂ), (analyticOrderNatAt xi ρ : ℝ) ≤
        ∑ p ∈ S_all, (analyticOrderNatAt xi p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hS_sub hSc_sub)
        fun _ _ _ => Nat.cast_nonneg _
    rw [Finset.sum_union hdisj, hsum_Sc, hsum_all_eq] at hle_all
    have hmul2 : (2 / Real.pi) *
        ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
          (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im)) =
        2 * ((1 / Real.pi) *
          ((∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re) -
            (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im))) := by ring
    rw [heq_ord]; linarith
  -- Step 6: Split `f = deriv ζ / ζ + (1/s + 1/(s-1)) + deriv Γ_ℝ / Γ_ℝ` on both edges
  have hnozero_hor : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (5 / 2), riemannZeta ((x : ℂ) + (T' : ℂ) * I) ≠ 0 := by
    intro x hx hz0
    have hne1 : (x : ℂ) + (T' : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hne0 : (x : ℂ) + (T' : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have hxi0 : xi ((x : ℂ) + (T' : ℂ) * I) = 0 := by
      rw [xi_eq_mul_riemannZeta_of_re_gt_neg_two (by simp; linarith [hx.1]) hne0 hne1, hz0, zero_mul]
    exact hno_xi_T' ((x : ℂ) + (T' : ℂ) * I) (by simp) hxi0
  have hnozero_ver : ∀ y : ℝ, riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) ≠ 0 := fun y h => by
    have hre := re_riemannZeta_of_re_ge_five_halves (s := (5 / 2 : ℂ) + (y : ℂ) * I)
      (by simp)
    rw [h, Complex.zero_re] at hre; norm_num at hre
  have hver_split : ∫ y in (0 : ℝ)..T', (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
      (∫ y in (0 : ℝ)..T', (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
        riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re) +
      (∫ y in (0 : ℝ)..T', ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
        1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re) +
      (∫ y in (0 : ℝ)..T', (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
        Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) := by
    have hpt : ∀ y ∈ Set.uIcc (0 : ℝ) T',
        (f ((5 / 2 : ℂ) + (y : ℂ) * I)).re =
          (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
            riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re +
          ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
            1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re +
          (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
            Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re := by
      intro y _
      have hne0 : (5 / 2 : ℂ) + (y : ℂ) * I ≠ 0 := Complex.ne_zero_of_re_pos (by simp)
      have hne1 : (5 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; norm_num at this
      have heq := xi_logDeriv_eq_of_re_gt_neg_two (by simp; norm_num) hne0 hne1 (hnozero_ver y)
      dsimp [f]; rw [heq]
      simp only [Complex.add_re]; ring
    have hi_z : IntervalIntegrable (fun y : ℝ =>
        (deriv riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I) /
          riemannZeta ((5 / 2 : ℂ) + (y : ℂ) * I)).re) volume 0 T' := by
      have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
      have hline : Continuous (fun y : ℝ => (5 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hne1 : ∀ y : ℝ, (5 / 2 : ℂ) + (y : ℂ) * I ≠ 1 := fun y h => by
        have := congrArg Complex.re h; simp at this; norm_num at this
      have hcd : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
      have hcz : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).continuousAt.continuousWithinAt
      exact (Complex.continuous_re.comp
        ((hcd.comp_continuous hline hne1).div (hcz.comp_continuous hline hne1)
          hnozero_ver)).intervalIntegrable _ _
    have hi_r : IntervalIntegrable (fun y : ℝ =>
        ((1 : ℂ) / ((5 / 2 : ℂ) + (y : ℂ) * I) +
          1 / ((5 / 2 : ℂ) + (y : ℂ) * I - 1)).re) volume 0 T' := by
      have hline : Continuous (fun y : ℝ => (5 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact (Complex.continuous_re.comp
        ((continuous_const.div hline fun y => Complex.ne_zero_of_re_pos (by simp)).add
          (continuous_const.div (hline.sub continuous_const) fun y =>
            Complex.ne_zero_of_re_pos (by simp; norm_num)))).intervalIntegrable _ _
    have hi_g : IntervalIntegrable (fun y : ℝ =>
        (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
          Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) volume 0 T' := by
      have hcongr : (fun y : ℝ => (deriv Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I) /
          Gammaℝ ((5 / 2 : ℂ) + (y : ℂ) * I)).re) = fun y : ℝ =>
          -(Real.log Real.pi) / 2 + (1 / 2 : ℝ) *
            (Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)).re :=
        funext fun y => by
          rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; norm_num)
            (Complex.ne_zero_of_re_pos (by simp))]; simp
      rw [hcongr]
      have hcd : Continuous (fun y : ℝ => Complex.digamma (((5 / 2 : ℂ) + (y : ℂ) * I) / 2)) :=
        differentiableOn_digamma_rightHalf_rvm.continuousOn.comp_continuous
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).div_const 2)
          fun y => by change 0 < (((5 / 2 : ℂ) + (y : ℂ) * I) / 2).re; simp
      exact (continuous_const.add (continuous_const.mul (Complex.continuous_re.comp hcd))).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hi_z.add hi_r) hi_g,
      intervalIntegral.integral_add hi_z hi_r]
  have hhor_split : ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (f ((x : ℂ) + (T' : ℂ) * I)).im =
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
        riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im) +
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
        1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im) +
      (∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ), (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
        Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im) := by
    have hpt : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2),
        (f ((x : ℂ) + (T' : ℂ) * I)).im =
          (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
            riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im +
          ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
            1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im +
          (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
            Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hne0 : (x : ℂ) + (T' : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne1 : (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have heq := xi_logDeriv_eq_of_re_gt_neg_two (by simp; linarith [hx.1]) hne0 hne1 (hnozero_hor x hx)
      dsimp [f]; rw [heq]; simp only [Complex.add_im]; ring
    have hi_z : IntervalIntegrable (fun x : ℝ =>
        (deriv riemannZeta ((x : ℂ) + (T' : ℂ) * I) /
          riemannZeta ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) := by
      have han : AnalyticOnNhd ℂ riemannZeta {s : ℂ | s ≠ 1} := fun s hs => analyticAt_riemannZeta hs
      have hline : Continuous (fun x : ℝ => (x : ℂ) + (T' : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      have hne1 : ∀ x : ℝ, (x : ℂ) + (T' : ℂ) * I ≠ 1 := fun x h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hcd : ContinuousOn (deriv riemannZeta) {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).deriv.continuousAt.continuousWithinAt
      have hcz : ContinuousOn riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (han s hs).continuousAt.continuousWithinAt
      refine (Complex.continuous_im.comp_continuousOn ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact (hcd.comp_continuous hline hne1).continuousOn.div
        (hcz.comp_continuous hline hne1).continuousOn hnozero_hor
    have hi_r : IntervalIntegrable (fun x : ℝ =>
        ((1 : ℂ) / ((x : ℂ) + (T' : ℂ) * I) +
          1 / ((x : ℂ) + (T' : ℂ) * I - 1)).im) volume (1 / 2) (5 / 2) := by
      have hline : Continuous (fun x : ℝ => (x : ℂ) + (T' : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      exact (Complex.continuous_im.comp
        ((continuous_const.div hline fun x h => by have := congrArg Complex.im h; simp at this; linarith).add
          (continuous_const.div (hline.sub continuous_const) fun x h => by
            have := congrArg Complex.im h; simp at this; linarith))).intervalIntegrable _ _
    have hi_g : IntervalIntegrable (fun x : ℝ =>
        (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) /
          Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im) volume (1 / 2) (5 / 2) := by
      have hcongr : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2),
          (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im =
            (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im := by
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; linarith [hx.1])
          (fun h => by have := congrArg Complex.im h; simp at this; linarith)]
        simp
      refine (ContinuousOn.congr (f := fun x : ℝ =>
        (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im) ?_ hcongr).intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        (differentiableOn_digamma_rightHalf_rvm.continuousOn.comp
          ((Complex.continuous_ofReal.add continuous_const).div_const 2).continuousOn
          fun x hx => by change 0 < (((x : ℂ) + (T' : ℂ) * I) / 2).re; simp; linarith [hx.1]))
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add (hi_z.add hi_r) hi_g,
      intervalIntegral.integral_add hi_z hi_r]
  -- Drop horizontal `Γ_ℝ` term since `Im(Γ_ℝ'/Γ_ℝ(x + i T')) > 0` for `x ∈ [1/2, 5/2]`
  have hhor_Gamma_nn : 0 ≤ ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
      (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun x hx => ?_
    rw [logDeriv_Gammaℝ_of_re_gt_neg_two (by simp; linarith [hx.1])
      (fun h => by have := congrArg Complex.im h; simp at this; linarith)]
    simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.ofReal_im,
      neg_zero, zero_div, zero_add,
      show ((1 / 2 : ℂ) * Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im =
        (1 / 2 : ℝ) * (Complex.digamma (((x : ℂ) + (T' : ℂ) * I) / 2)).im by simp]
    have hpos := im_digamma_pos_of_pos
      (z := ((x : ℂ) + (T' : ℂ) * I) / 2)
      (by simp; linarith [hx.1]) (by simp; linarith)
    linarith
  -- Assemble all 4 bounds at `T'`
  have h1 := integral_re_logDeriv_Gammaℝ_five_halves_le hT'_ge17
  have h2 := integral_re_logDeriv_zeta_five_halves_le hT'_pos.le
  have h3 := integral_rat_edges_five_halves_le hT'_ge17
  have h4 := backlund_zeta_horizontal_le hT'_ge17 hnozero_hor
  have hT'_bound : ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      (T' / (2 * Real.pi)) * Real.log (T' / (2 * Real.pi * Real.exp 1)) +
        (740 / 1000 : ℝ) * Real.log T' + 877 / 100 := by
    rw [hver_split, hhor_split] at hS_le_half
    have hdrop : (0 : ℝ) ≤ (1 / Real.pi) * ∫ x in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        (deriv Gammaℝ ((x : ℂ) + (T' : ℂ) * I) / Gammaℝ ((x : ℂ) + (T' : ℂ) * I)).im :=
      mul_nonneg (by positivity) hhor_Gamma_nn
    linarith
  exact hT'_bound.trans (rvm_transfer_bump hT hT_lt_T' hT'_lt)

end

end BuchstabSwitchingK2.FiniteSlabs
