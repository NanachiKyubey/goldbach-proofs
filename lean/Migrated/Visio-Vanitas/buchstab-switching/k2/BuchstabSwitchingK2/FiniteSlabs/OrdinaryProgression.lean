import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import BuchstabSwitchingK2.External.SmoothExplicitFormula.BochnerWeilExplicitFormula
import BuchstabSwitchingK2.External.SmoothExplicitFormula.CesaroExplicitFormula
import BuchstabSwitchingK2.FiniteSlabs.CertTypes
import BuchstabSwitchingK2.FiniteSlabs.GridInterval

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite Slab Ordinary Progression Explicit Formulas (`OrdinaryProgression.lean`)

Proves directly from `BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise` (zero `sorry`, zero
custom `axiom`, zero `native_decide`, zero `Float`, zero `set_option backward.*`) the exact
smoothed prime-progression explicit formula error bounds used by `CertTypes.checkCellCert` for BOTH:

1. **Quadratic weight** `w_quad(u) = u * (1 - u)` on `[0, 1]` (`X = N / 6`, Mellin kernel
   `mellinQuad s = 1 / ((s + 1) * (s + 2))`);
2. **Linear weight** `w_linear(u) = 1 - u` (`cesaroKernel`, `X = N / 2`, Mellin kernel
   `mellinCesaro s = 1 / (s * (s + 1))`).
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open Complex Set Filter Topology Metric MeasureTheory ArithmeticFunction
open BuchstabSwitchingK2.SmoothExplicitFormula
open scoped BigOperators LSeries.notation

noncomputable section

/-! ### Part 1: Numerical Constants, Digamma Series & Dirichlet Series Bounds -/

private def ceilDivNat (a b : ℕ) : ℕ := (a + b - 1) / b

private lemma div_le_ceilDivNat_real (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hbR]
  unfold ceilDivNat
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hdiv : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod _ b
    lia
  exact_mod_cast h1

private lemma natDiv_real_le_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

/-- Exact rational lower bound `57 / 100 < Real.eulerMascheroniConstant`. -/
theorem eulerMascheroniConstant_gt_57_div_100 : (57 / 100 : ℝ) < Real.eulerMascheroniConstant := by
  have hlt : Real.eulerMascheroniSeq 80 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 80
  have hsum_nat : (4965450 : ℕ) ≤ ∑ k ∈ Finset.range 80, 1000000 / (k + 1) := by decide
  have hharm : (4965450 / 1000000 : ℝ) ≤ (harmonic 80 : ℝ) := by
    have hcast : (harmonic 80 : ℝ) = ∑ k ∈ Finset.range 80, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold harmonic
      push_cast
      simp [one_div]
    rw [hcast, div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
    have h1 : (4965450 : ℝ) ≤ ∑ k ∈ Finset.range 80, ((1000000 / (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ∑ k ∈ Finset.range 80, ((1000000 / (k + 1) : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.range 80, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) * 1000000 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := natDiv_real_le_div 1000000 (Nat.succ_pos k)
      have heq : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) * 1000000 = 1000000 / ((k + 1 : ℕ) : ℝ) := by ring
      rw [heq]
      simpa using hk
    exact h1.trans h2
  have hlog3 : Real.log 3 < 109862 / 100000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep : (1316075 / 1000000 : ℝ) ^ 4 ≤ Real.exp (109862 / 100000 : ℝ) := by
      apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le (by norm_num) hstep
  have hlog81 : Real.log (80 + 1 : ℝ) < 439448 / 100000 := by
    have h81 : (80 + 1 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h81, Real.log_pow]
    push_cast
    linarith
  have hseq : (57 / 100 : ℝ) < Real.eulerMascheroniSeq 80 := by
    unfold Real.eulerMascheroniSeq
    linarith
  exact lt_trans hseq hlt

/-- Exact lower bound `11447 / 10000 < Real.log Real.pi`. -/
theorem log_pi_gt_11447 : (11447 / 10000 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have hstep : Real.exp (11447 / 10000 : ℝ) ≤ (133133 / 100000 : ℝ) ^ 4 := by
    apply exp_upper_of_dyadic 4 8 (by decide) (by decide)
    · rw [abs_of_nonneg (by norm_num)]; norm_num
    · rw [abs_of_nonneg (by norm_num)]
      norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpi := Real.pi_gt_d6
  exact lt_of_le_of_lt hstep (by norm_num at hpi ⊢; linarith)

/-- Exact upper bound `Real.log Real.pi < 11448 / 10000`. -/
theorem log_pi_lt_11448 : Real.log Real.pi < (11448 / 10000 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have hstep : (133135 / 100000 : ℝ) ^ 4 ≤ Real.exp (11448 / 10000 : ℝ) := by
    apply exp_lower_of_dyadic 4 8 (by decide) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpi := Real.pi_lt_d4
  exact lt_of_lt_of_le (by norm_num at hpi ⊢; linarith) hstep

/-- Public Gauss series term `1/(k+1) - 1/(z+k)` for `Complex.digamma`. -/
def digammaTerm (k : ℕ) (z : ℂ) : ℂ :=
  ((k + 1 : ℕ) : ℂ)⁻¹ - (z + (k : ℂ))⁻¹

/-- Public Gauss series representation of `Complex.digamma` on `0 < z.re`. -/
def digammaSeries (z : ℂ) : ℂ :=
  -(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k z

lemma digammaTerm_eq_div {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    digammaTerm k z = (z - 1) / (((k + 1 : ℕ) : ℂ) * (z + (k : ℂ))) := by
  unfold digammaTerm
  have hk1 : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hzk : z + (k : ℂ) ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  field_simp [hk1, hzk]
  push_cast
  ring

lemma norm_digammaTerm_le_of_pos_re {z : ℂ} (hz : 0 < z.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖digammaTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := by
  rw [digammaTerm_eq_div hz, norm_div, norm_mul, Complex.norm_natCast]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by lia)
  have hzk_ge : (k : ℝ) ≤ ‖z + (k : ℂ)‖ := by
    have hre : (k : ℝ) ≤ (z + (k : ℂ)).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hk1_ge : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hprod : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * ‖z + (k : ℂ)‖ := by
    nlinarith [norm_nonneg (z + (k : ℂ))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod

lemma summable_digammaTerm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => digammaTerm k z) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ => ‖z - 1‖ * ((k : ℝ) ^ 2)⁻¹) ?_ ?_
  · exact (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
    simpa [div_eq_mul_inv] using norm_digammaTerm_le_of_pos_re hz hk

private lemma not_neg_nat_of_re_pos' {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma differentiableOn_digammaSeries :
    DifferentiableOn ℂ digammaSeries {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum_unif : SummableLocallyUniformlyOn digammaTerm {z : ℂ | 0 < z.re} := by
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
    calc ‖digammaTerm k z‖ ≤ ‖z - 1‖ / (k : ℝ) ^ 2 := norm_digammaTerm_le_of_pos_re hz_re hk
      _ ≤ C / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right hz1 (sq_nonneg _)
      _ = C * ((k : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
  have hd_tsum : DifferentiableOn ℂ (fun z => ∑' k : ℕ, digammaTerm k z) {z : ℂ | 0 < z.re} := by
    refine hsum_unif.differentiableOn hopen fun k z hz => ?_
    have hz' : 0 < z.re := hz
    have hzk : z + (k : ℂ) ≠ 0 :=
      Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
    unfold digammaTerm
    exact (differentiableAt_const _).sub ((differentiableAt_id.add_const _).inv hzk)
  exact (differentiableOn_const _).add hd_tsum

private lemma differentiableOn_digamma_rightHalf' :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdG : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    fun z hz => (Complex.differentiableAt_Gamma z (not_neg_nat_of_re_pos' hz)).differentiableWithinAt
  have hanG : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hdG.analyticOnNhd hopen
  intro z hz
  rw [Complex.digamma_def]
  have ha := hanG z hz
  exact (ha.deriv.differentiableAt.fun_div ha.differentiableAt
    (Complex.Gamma_ne_zero (not_neg_nat_of_re_pos' hz))).differentiableWithinAt

private lemma digamma_ofReal_eq_deriv_log_Gamma' {t : ℝ} (ht : 0 < t) :
    Complex.digamma (t : ℂ) = ((deriv (Real.log ∘ Real.Gamma) t : ℝ) : ℂ) := by
  have ht_re : 0 < (t : ℂ).re := by simp [ht]
  have hdC : DifferentiableAt ℂ Complex.Gamma (t : ℂ) :=
    Complex.differentiableAt_Gamma (t : ℂ) (not_neg_nat_of_re_pos' ht_re)
  have hdR : DifferentiableAt ℝ Real.Gamma t :=
    Real.differentiableAt_Gamma fun m => ne_of_gt (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcompC : HasDerivAt (fun x : ℝ => Complex.Gamma (x : ℂ)) (deriv Complex.Gamma (t : ℂ)) t :=
    hdC.hasDerivAt.comp_ofReal
  have hcompR : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma t : ℝ) : ℂ) t :=
    hdR.hasDerivAt.ofReal_comp
  have hfun : (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) = fun x : ℝ => Complex.Gamma (x : ℂ) := by
    ext x; exact (Complex.Gamma_ofReal x).symm
  have hder_eq : deriv Complex.Gamma (t : ℂ) = ((deriv Real.Gamma t : ℝ) : ℂ) :=
    hcompC.unique (hfun ▸ hcompR)
  have hlog_der : deriv (Real.log ∘ Real.Gamma) t = deriv Real.Gamma t / Real.Gamma t := by
    rw [Function.comp_def, deriv.log hdR (Real.Gamma_pos_of_pos ht).ne']
  rw [Complex.digamma_def, logDeriv_apply, hder_eq, Complex.Gamma_ofReal, hlog_der,
    Complex.ofReal_div]

/-- Public Gauss series identity `Complex.digamma z = digammaSeries z` on `0 < z.re`. -/
theorem digamma_eq_digammaSeries {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma z = digammaSeries z := by
  have hIoo : ∀ x : ℝ, x ∈ Ioo (1 : ℝ) 2 → Complex.digamma (x : ℂ) = digammaSeries (x : ℂ) := by
    intro x ⟨hx1, hx2⟩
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
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
            Complex.digamma (x : ℂ) =
          ((deriv f ((n : ℝ) + 1) - deriv f (x + (n : ℝ)) : ℝ) : ℂ) := by
      intro n
      have h1 := Complex.digamma_apply_add_nat (not_neg_nat_of_re_pos' hx_re) n
      have h2 := Complex.digamma_nat_add_one n
      have hharm : ((harmonic n : ℚ) : ℂ) = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
        unfold harmonic; push_cast; rfl
      rw [hharm] at h2
      have hsum_split : ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ) =
          (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹) -
            ∑ k ∈ Finset.range n, ((x : ℂ) + (k : ℂ))⁻¹ := by
        unfold digammaTerm; exact Finset.sum_sub_distrib _ _
      have hn1_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hxn_eq : ((x : ℂ) + (n : ℂ)) = ((x + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
      have hd_n1 := digamma_ofReal_eq_deriv_log_Gamma' (show 0 < (n : ℝ) + 1 by positivity)
      have hd_xn := digamma_ofReal_eq_deriv_log_Gamma' (show 0 < x + (n : ℝ) by positivity)
      rw [← hn1_eq] at hd_n1
      rw [← hxn_eq] at hd_xn
      rw [hsum_split, Complex.ofReal_sub, ← hd_n1, ← hd_xn]
      linear_combination h1 - h2
    have htend_diff : Tendsto (fun n : ℕ =>
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
      rw [hpartial n, Complex.norm_real, Real.norm_eq_abs]
      have hlo := hmono ((n : ℝ) + 1) (x + (n : ℝ)) (by positivity) (by linarith)
      have hhi := hmono (x + (n : ℝ)) (((n : ℝ) + 1) + 1) (by positivity) (by linarith)
      rw [hder_rec ((n : ℝ) + 1) (by positivity)] at hhi
      rw [abs_le]; constructor <;> linarith
    have htend_lhs : Tendsto (fun n : ℕ =>
        (-(Real.eulerMascheroniConstant : ℂ) + ∑ k ∈ Finset.range n, digammaTerm k (x : ℂ)) -
          Complex.digamma (x : ℂ)) atTop (𝓝 (digammaSeries (x : ℂ) - Complex.digamma (x : ℂ))) :=
      ((tendsto_const_nhds.add (summable_digammaTerm hx_re).hasSum.tendsto_sum_nat).sub
        tendsto_const_nhds)
    exact (sub_eq_zero.mp (tendsto_nhds_unique htend_lhs htend_diff)).symm
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have han1 : AnalyticOnNhd ℂ Complex.digamma U := differentiableOn_digamma_rightHalf'.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ digammaSeries U := differentiableOn_digammaSeries.analyticOnNhd hopen
  have hz0 : (3 / 2 : ℂ) ∈ U := by change (0 : ℝ) < (3 / 2 : ℂ).re; norm_num
  have hfreq : ∃ᶠ w in 𝓝[≠] (3 / 2 : ℂ), Complex.digamma w = digammaSeries w := by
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
    refine hIoo _ ⟨?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((m + 3 : ℕ) : ℝ) := by positivity
      linarith
    · have : 1 / ((m + 3 : ℕ) : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by lia : 3 ≤ m + 3))
      linarith
  exact han1.eqOn_of_preconnected_of_frequently_eq han2
    (convex_halfSpace_re_gt 0).isPreconnected hz0 hfreq hz

/-- Conjugate symmetry `starRingEnd ℂ (digamma z) = digamma (starRingEnd ℂ z)` on `0 < z.re`. -/
theorem digamma_conj {z : ℂ} (hz : 0 < z.re) :
    starRingEnd ℂ (Complex.digamma z) = Complex.digamma (starRingEnd ℂ z) := by
  have hz' : 0 < (starRingEnd ℂ z).re := by simpa using hz
  rw [digamma_eq_digammaSeries hz, digamma_eq_digammaSeries hz']
  unfold digammaSeries
  rw [map_add, map_neg, Complex.conj_ofReal]
  congr 1
  have hsum := (summable_digammaTerm hz).hasSum
  have hconj : HasSum (fun k : ℕ => starRingEnd ℂ (digammaTerm k z))
      (starRingEnd ℂ (∑' k : ℕ, digammaTerm k z)) :=
    hsum.map (starRingEnd ℂ) Complex.continuous_conj
  have hterm : (fun k : ℕ => starRingEnd ℂ (digammaTerm k z)) =
      fun k : ℕ => digammaTerm k (starRingEnd ℂ z) := by
    ext k
    unfold digammaTerm
    simp [map_sub, map_add]
  rw [hterm] at hconj
  exact hconj.tsum_eq.symm

/-- Real-part prefix upper bound for `digamma (x : ℂ)` at real `x ≥ 1` and `N ≥ 1` using only
`Complex.digamma_apply_add_nat` and `Real.convexOn_log_Gamma` (no `tsum`). -/
theorem re_digamma_ofReal_le_prefix_Icc {x : ℝ} (hx1 : 1 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.digamma (x : ℂ)).re ≤
      -Real.eulerMascheroniConstant +
        (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ)))) +
        (x - 1) / (N : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx_re : 0 < (x : ℂ).re := by simp [hx_pos]
  rw [digamma_eq_digammaSeries hx_re]
  unfold digammaSeries
  have hsum := summable_digammaTerm hx_re
  have hre_sum : Summable (fun k : ℕ => (digammaTerm k (x : ℂ)).re) := by
    simpa [Function.comp_def] using Complex.reCLM.summable hsum
  have hre_lhs : (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k (x : ℂ)).re =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (digammaTerm k (x : ℂ)).re := by
    rw [add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum hsum
  rw [hre_lhs, ← hre_sum.sum_add_tsum_nat_add N]
  have hterm_re : ∀ k : ℕ, (digammaTerm k (x : ℂ)).re =
      1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ)) := by
    intro k
    unfold digammaTerm
    have hc1 : (((k + 1 : ℕ) : ℂ)) = ((((k + 1 : ℕ) : ℝ) : ℂ)) := by norm_cast
    have hc2 : (x : ℂ) + (k : ℂ) = ((x + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc1, hc2, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
      Complex.ofReal_re, one_div, one_div]
  have hpref : ∑ k ∈ Finset.range N, (digammaTerm k (x : ℂ)).re =
      ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / (x + (k : ℝ))) :=
    Finset.sum_congr rfl fun k _ => hterm_re k
  rw [hpref, ← add_assoc]
  have htele_sum : HasSum (fun j : ℕ => 1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / ((m + N : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have hadd : Tendsto (fun m : ℕ => (m : ℝ) + (N : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop (N : ℝ) tendsto_natCast_atTop_atTop
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hadd
      have hlim1 : Tendsto (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Nat.cast_add] using hlim
      simpa [sub_zero] using hlim1.const_sub (1 / (N : ℝ))
    · intro j
      have hj_pos : (0 : ℝ) < ((j + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have hle : ((j + N : ℕ) : ℝ) ≤ ((j + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hj_pos hle)
  have htele := htele_sum.mul_left (x - 1)
  have hle_pt : ∀ j : ℕ, (digammaTerm (j + N) (x : ℂ)).re ≤
      (x - 1) * (1 / ((j + N : ℕ) : ℝ) - 1 / ((j + N + 1 : ℕ) : ℝ)) := by
    intro j
    rw [hterm_re]
    set a : ℝ := ((j + N : ℕ) : ℝ)
    have ha : 0 < a := Nat.cast_pos.mpr (by lia)
    have ha1 : ((j + N + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
    rw [ha1]
    have ha1_pos : 0 < a + 1 := by linarith
    have hax : 0 < x + a := by linarith
    have hlhs : 1 / (a + 1) - 1 / (x + a) = (x - 1) / ((a + 1) * (x + a)) := by
      field_simp [ha1_pos.ne', hax.ne']; ring
    have hrhs : (x - 1) * (1 / a - 1 / (a + 1)) = (x - 1) / ((a + 1) * a) := by
      field_simp [ha.ne', ha1_pos.ne']; ring
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_left (by linarith) (mul_pos ha1_pos ha)
      (mul_le_mul_of_nonneg_left (by linarith) ha1_pos.le)
  have hts : (∑' j : ℕ, (digammaTerm (j + N) (x : ℂ)).re) ≤ (x - 1) / (N : ℝ) := by
    have h := ((summable_nat_add_iff N).mpr hre_sum).tsum_le_tsum hle_pt htele.summable
    rw [htele.tsum_eq] at h
    exact h.trans_eq (by ring)
  exact add_le_add le_rfl hts

/-- Integer-scaled rational prefix upper bound for `digamma (num / den)` when `den ≤ num`. -/
private lemma re_digamma_rat_le {num den N M : ℕ} (hden : 0 < den) (h1 : den ≤ num)
    (hN : 1 ≤ N)
    (hsum : ∑ k ∈ Finset.range N, ceilDivNat (1000000 * (num - den)) ((k + 1) * (num + den * k)) ≤ M) :
    (Complex.digamma (((num : ℝ) / (den : ℝ)) : ℂ)).re ≤
      -57 / 100 + (M : ℝ) / 1000000 + ((num : ℝ) / (den : ℝ) - 1) / (N : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hden h1)
  have hx1 : (1 : ℝ) ≤ (num : ℝ) / (den : ℝ) := (one_le_div hdenR).mpr (by exact_mod_cast h1)
  have hpref := re_digamma_ofReal_le_prefix_Icc hx1 hN
  have hγ := eulerMascheroniConstant_gt_57_div_100
  have hsum_le : ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((num : ℝ) / (den : ℝ) + (k : ℝ))) ≤
      (M : ℝ) / 1000000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Finset.sum_mul]
    have hM_real : (∑ k ∈ Finset.range N,
        ((ceilDivNat (1000000 * (num - den)) ((k + 1) * (num + den * k)) : ℕ) : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast hsum
    refine (Finset.sum_le_sum fun k _ => ?_).trans hM_real
    have hpos_b : 0 < (k + 1) * (num + den * k) := Nat.mul_pos (Nat.succ_pos k) (by lia)
    have hterm_eq : (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((num : ℝ) / (den : ℝ) + (k : ℝ))) * 1000000 =
        ((1000000 * (num - den) : ℕ) : ℝ) / (((k + 1) * (num + den * k) : ℕ) : ℝ) := by
      have hsub : ((num - den : ℕ) : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub h1
      have hden_ne : (den : ℝ) ≠ 0 := hdenR.ne'
      have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hkd_ne : (num : ℝ) + (den : ℝ) * (k : ℝ) ≠ 0 := by positivity
      have hkd_ne' : (k : ℝ) * (den : ℝ) + (num : ℝ) ≠ 0 := by positivity
      have hnk_ne : (num : ℝ) / (den : ℝ) + (k : ℝ) ≠ 0 := by positivity
      push_cast
      rw [hsub]
      field_simp [hden_ne, hk1_ne, hkd_ne, hkd_ne', hnk_ne]
      ring
    rw [hterm_eq]
    exact div_le_ceilDivNat_real (1000000 * (num - den)) hpos_b
  rw [← Complex.ofReal_div]
  linarith

/-- Real `digamma` monotonicity on `(0, ∞)`: `0 < x ≤ y → Re(digamma x) ≤ Re(digamma y)`. -/
theorem re_digamma_ofReal_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Complex.digamma (x : ℂ)).re ≤ (Complex.digamma (y : ℂ)).re := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hxc : 0 < ((x : ℂ)).re := by simpa using hx
  have hyc : 0 < ((y : ℂ)).re := by simpa using hy
  rw [digamma_eq_digammaSeries hxc, digamma_eq_digammaSeries hyc]
  unfold digammaSeries
  have hsx := Complex.reCLM.summable (summable_digammaTerm hxc)
  have hsy := Complex.reCLM.summable (summable_digammaTerm hyc)
  have hl : (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k (x : ℂ)).re =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (digammaTerm k (x : ℂ)).re := by
    rw [add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_digammaTerm hxc)
  have hr : (-(Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, digammaTerm k (y : ℂ)).re =
      -Real.eulerMascheroniConstant + ∑' k : ℕ, (digammaTerm k (y : ℂ)).re := by
    rw [add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_digammaTerm hyc)
  rw [hl, hr]
  have hle : ∀ k : ℕ, (digammaTerm k (x : ℂ)).re ≤ (digammaTerm k (y : ℂ)).re := by
    intro k
    have hre : ∀ t : ℝ, (digammaTerm k (t : ℂ)).re = 1 / ((k + 1 : ℕ) : ℝ) - 1 / (t + (k : ℝ)) := by
      intro t
      unfold digammaTerm
      have hc1 : (((k + 1 : ℕ) : ℂ)) = ((((k + 1 : ℕ) : ℝ) : ℂ)) := by norm_cast
      have hc2 : (t : ℂ) + (k : ℂ) = ((t + (k : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc1, hc2, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub,
        Complex.ofReal_re, one_div, one_div]
    rw [hre x, hre y]
    have hxk : 0 < x + (k : ℝ) := by positivity
    linarith [one_div_le_one_div_of_le hxk (show x + (k : ℝ) ≤ y + (k : ℝ) by linarith)]
  linarith [hsx.tsum_le_tsum hle hsy]

theorem re_digamma_1215_le : (Complex.digamma ((243 / 200 : ℝ) : ℂ)).re ≤ -262 / 1000 := by
  have h := re_digamma_rat_le (num := 243) (den := 200) (N := 40) (M := 301750)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith

theorem re_digamma_1715_le : (Complex.digamma ((343 / 200 : ℝ) : ℂ)).re ≤ 229 / 1000 := by
  have h := re_digamma_rat_le (num := 343) (den := 200) (N := 40) (M := 780120)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith

theorem re_digamma_103_le : (Complex.digamma ((103 / 100 : ℝ) : ℂ)).re ≤ -521 / 1000 := by
  have h := re_digamma_rat_le (num := 103) (den := 100) (N := 30) (M := 47330)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith

theorem re_digamma_125_le : (Complex.digamma ((5 / 4 : ℝ) : ℂ)).re ≤ -220 / 1000 := by
  have h := re_digamma_rat_le (num := 5) (den := 4) (N := 30) (M := 341620)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith

theorem re_digamma_1425_le : (Complex.digamma ((57 / 40 : ℝ) : ℂ)).re ≤ -28 / 1000 := by
  have h := re_digamma_rat_le (num := 57) (den := 40) (N := 30) (M := 527340)
    (by decide) (by decide) (by decide) (by decide)
  norm_num at h ⊢; linarith

/-- Elementary harmonic-sum upper bound `∑ k < K, 1 / (k + 1) ≤ 1 + Real.log K` for `1 ≤ K`. -/
theorem sum_inv_succ_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K with
  | zero => lia
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm1
      rw [Finset.sum_range_succ]
      have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hp2 : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hp2.ne' hp1.ne']
        have hinv := Real.one_sub_inv_le_log_of_pos (div_pos hp2 hp1)
        have heq : 1 - (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((m + 1 + 1 : ℕ) : ℝ) := by
          field_simp [hp1.ne', hp2.ne']; push_cast; ring
        linarith
      linarith

/-- Logarithmic growth bound `‖Complex.digamma z‖ ≤ 10 + 5 * Real.log (1 + ‖z‖)` on `1 / 4 ≤ z.re`. -/
theorem norm_digamma_le_log_of_quarter_le_re {z : ℂ} (hz : 1 / 4 ≤ z.re) :
    ‖Complex.digamma z‖ ≤ 10 + 5 * Real.log (1 + ‖z‖) := by
  have hz_pos : 0 < z.re := by linarith
  rw [digamma_eq_digammaSeries hz_pos]
  unfold digammaSeries
  have hsum := summable_digammaTerm hz_pos
  set K : ℕ := Nat.floor ‖z‖ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_ge : ‖z‖ < (K : ℝ) := by
    have := Nat.lt_floor_add_one ‖z‖
    simpa [K] using this
  have hK_le : (K : ℝ) ≤ 1 + ‖z‖ := by
    have hfl := Nat.floor_le (norm_nonneg z)
    dsimp [K]; push_cast; linarith
  rw [← hsum.sum_add_tsum_nat_add K]
  have hγ : ‖-(Real.eulerMascheroniConstant : ℂ)‖ ≤ 2 / 3 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant)]
    exact Real.eulerMascheroniConstant_lt_two_thirds.le
  have hhead : ‖∑ k ∈ Finset.range K, digammaTerm k z‖ ≤ 5 * (1 + Real.log (K : ℝ)) := by
    calc ‖∑ k ∈ Finset.range K, digammaTerm k z‖
        ≤ ∑ k ∈ Finset.range K, ‖digammaTerm k z‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range K, 5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          unfold digammaTerm
          have h1 : ‖(((k + 1 : ℕ) : ℂ))⁻¹‖ = 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_inv, Complex.norm_natCast, one_div]
          have h2 : ‖(z + (k : ℂ))⁻¹‖ ≤ 4 / ((k + 1 : ℕ) : ℝ) := by
            rw [norm_inv, ← one_div]
            have hre : ((k + 1 : ℕ) : ℝ) / 4 ≤ (z + (k : ℂ)).re := by
              simp; linarith
            have hnorm_ge : ((k + 1 : ℕ) : ℝ) / 4 ≤ ‖z + (k : ℂ)‖ :=
              hre.trans (Complex.re_le_norm _)
            rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hnorm_ge) (by positivity)]
            linarith
          have htri := norm_sub_le ((((k + 1 : ℕ) : ℂ))⁻¹) ((z + (k : ℂ))⁻¹)
          have h5 : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) + 4 / ((k + 1 : ℕ) : ℝ) =
              5 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by ring
          linarith
      _ = 5 * ∑ k ∈ Finset.range K, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ 5 * (1 + Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log hK1) (by norm_num)
  have htail : ‖∑' j : ℕ, digammaTerm (j + K) z‖ ≤ 2 := by
    have htele1 : HasSum (fun j : ℕ => 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) (1 / (K : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
            (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
            1 / (K : ℝ) - 1 / ((m + K : ℕ) : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (K : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlim' : Tendsto (fun m : ℕ => 1 / ((m + K : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [one_div, Nat.cast_add] using hlim
        simpa [sub_zero] using tendsto_const_nhds.sub hlim'
      · intro j
        have hj_pos : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
        linarith [one_div_le_one_div_of_le hj_pos (show ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _)]
    have htele := htele1.mul_left ‖z - 1‖
    have hpt : ∀ j : ℕ, ‖digammaTerm (j + K) z‖ ≤
        ‖z - 1‖ * (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) := by
      intro j
      rw [digammaTerm_eq_div hz_pos, norm_div, norm_mul, Complex.norm_natCast]
      have hjp : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by lia)
      have hj1 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := by positivity
      have hzk_ge : ((j + K : ℕ) : ℝ) ≤ ‖z + ((j + K : ℕ) : ℂ)‖ := by
        have hre : ((j + K : ℕ) : ℝ) ≤ (z + ((j + K : ℕ) : ℂ)).re := by simp; linarith
        exact hre.trans (Complex.re_le_norm _)
      have hrhs : ‖z - 1‖ * (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
          ‖z - 1‖ / (((j + K + 1 : ℕ) : ℝ) * ((j + K : ℕ) : ℝ)) := by
        field_simp [hjp.ne', hj1.ne']; push_cast; ring
      rw [hrhs]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hzk_ge hj1.le)
    have hsum_shift : Summable (fun j : ℕ => ‖digammaTerm (j + K) z‖) :=
      (summable_nat_add_iff K).mpr hsum.norm
    have hnorm_le := (norm_tsum_le_tsum_norm hsum_shift).trans (hsum_shift.tsum_le_tsum hpt htele.summable)
    rw [htele.tsum_eq] at hnorm_le
    have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by lia)
    have hfrac : ‖z - 1‖ * (1 / (K : ℝ)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hK_pos]
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    exact hnorm_le.trans hfrac
  have hlogK : Real.log (K : ℝ) ≤ Real.log (1 + ‖z‖) :=
    Real.log_le_log (by exact_mod_cast (by lia : 0 < K)) hK_le
  have htri1 := norm_add_le (-(Real.eulerMascheroniConstant : ℂ))
    ((∑ k ∈ Finset.range K, digammaTerm k z) + ∑' j : ℕ, digammaTerm (j + K) z)
  have htri2 := norm_add_le (∑ k ∈ Finset.range K, digammaTerm k z)
    (∑' j : ℕ, digammaTerm (j + K) z)
  linarith

private def ppFin60 : Finset ℕ :=
  {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59}

private def ppCap60 (n : ℕ) : ℕ :=
  match n with
  | 2 => 12885 | 3 => 7627 | 4 => 2402 | 5 => 3240 | 7 => 1742 | 8 => 448 | 9 => 531
  | 16 => 102 | 25 => 72 | 27 => 42 | 32 => 19 | 49 => 23
  | _ => if n ≤ 20 then ceilDivNat 30000000 (n ^ 2 * 268) else ceilDivNat 41200000 (n ^ 2 * 360)

private lemma ppFin60_cover_aux :
    ∀ n ∈ Finset.range 61, n ∈ ppFin60 ∨ n = 0 ∨ n = 1 ∨ ∃ a ∈ Finset.range 61,
      1 < a ∧ a < n ∧ a ∣ n ∧ Nat.Coprime a (n / a) := by decide

private lemma ppFin60_subset_range : ppFin60 ⊆ Finset.range 61 := by decide

private lemma sum_ppCap60_le : ∑ n ∈ ppFin60, ppCap60 n ≤ 32250 := by decide

/-- Sharp upper bound `∑' n, Λ n / n^(243 / 100) ≤ 335 / 1000` (used for `primitive_beta_offset = -1/16`). -/
theorem neg_logDeriv_zeta_243_le :
    (∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) ≤ 335 / 1000 := by
  have hterm_nn : ∀ n : ℕ, 0 ≤ (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hrpow_lb : ∀ {a b : ℝ}, 0 ≤ a → 1 ≤ b → a ^ (7 : ℕ) ≤ b ^ (17 : ℕ) →
      a ≤ b ^ (243 / 100 : ℝ) := by
    intro a b ha hb hpow
    have hl : a = (a ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hr : b ^ (17 / 7 : ℝ) = (b ^ (17 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h1 : a ≤ b ^ (17 / 7 : ℝ) := by
      rw [hl, hr]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))
  have hrpow43_lb : ∀ {a b : ℝ}, 0 ≤ a → 1 ≤ b → a ^ (7 : ℕ) ≤ b ^ (3 : ℕ) →
      a ≤ b ^ (43 / 100 : ℝ) := by
    intro a b ha hb hpow
    have hl : a = (a ^ (7 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
    have hr : b ^ (3 / 7 : ℝ) = (b ^ (3 : ℕ)) ^ (1 / 7 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h1 : a ≤ b ^ (3 / 7 : ℝ) := by
      rw [hl, hr]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hb (by norm_num))
  have h61_rpow : (58 / 10 : ℝ) ≤ (61 : ℝ) ^ (43 / 100 : ℝ) :=
    hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have hlog61 : Real.log (61 : ℝ) ≤ 412 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (16736 / 10000 : ℝ) ^ 8 ≤ Real.exp (412 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 8 8 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog_tail : ∀ n : ℕ, 61 ≤ n → Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
    have hn61 : (61 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : Real.log ((n : ℝ) / 61) ≤ (100 / 43 : ℝ) * (((n : ℝ) / 61) ^ (43 / 100 : ℝ) - 1) := by
      have hlog_sub := Real.log_le_sub_one_of_pos
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 61) (43 / 100 : ℝ))
      rw [Real.log_rpow (by positivity)] at hlog_sub
      linarith
    have hlog_split : Real.log (n : ℝ) = Real.log 61 + Real.log ((n : ℝ) / 61) := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]; ring
    have hrpow_div : ((n : ℝ) / 61) ^ (43 / 100 : ℝ) = (n : ℝ) ^ (43 / 100 : ℝ) / (61 : ℝ) ^ (43 / 100 : ℝ) :=
      Real.div_rpow hn_pos.le (by norm_num) _
    have hnrpow_ge : (58 / 10 : ℝ) ≤ (n : ℝ) ^ (43 / 100 : ℝ) :=
      h61_rpow.trans (Real.rpow_le_rpow (by norm_num) hn61 (by norm_num))
    have hdiv_le : (n : ℝ) ^ (43 / 100 : ℝ) / (61 : ℝ) ^ (43 / 100 : ℝ) ≤
        (n : ℝ) ^ (43 / 100 : ℝ) / (58 / 10 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by norm_num) h61_rpow
    rw [hrpow_div] at h1
    rw [hlog_split]
    linarith
  have htail_pt : ∀ j : ℕ, (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ)) ≤
      (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) := by
    intro j
    have hn61 : 61 ≤ j + 61 := by lia
    have hn_pos : (0 : ℝ) < ((j + 61 : ℕ) : ℝ) := by positivity
    have hΛ_le : (Λ (j + 61) : ℝ) ≤ Real.log ((j + 61 : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have hrpow_split : ((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ) =
        ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) * ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have h1 : (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ)) ≤
        (3 / 4 : ℝ) / ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [hrpow_split]
      have hnum : (Λ (j + 61) : ℝ) ≤ (3 / 4 : ℝ) * ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) :=
        hΛ_le.trans (hlog_tail (j + 61) hn61)
      have hpos43 : 0 < ((j + 61 : ℕ) : ℝ) ^ (43 / 100 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      rw [div_le_div_iff₀ (mul_pos hpos43 (by positivity)) (by positivity)]
      nlinarith
    have h2 : (3 / 4 : ℝ) / ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) ≤
        (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) := by
      have hp0 : (0 : ℝ) < ((j + 60 : ℕ) : ℝ) := by positivity
      have hrhs : (3 / 4 : ℝ) * (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) =
          (3 / 4 : ℝ) / (((j + 60 : ℕ) : ℝ) * ((j + 61 : ℕ) : ℝ)) := by
        field_simp [hp0.ne', hn_pos.ne']; push_cast; ring
      rw [hrhs]
      have hsq : ((j + 60 : ℕ) : ℝ) * ((j + 61 : ℕ) : ℝ) ≤ ((j + 61 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (j + 60)) hn_pos.le
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    exact h1.trans h2
  have htele1 : HasSum (fun j : ℕ => 1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) (1 / (60 : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          (1 / ((j + 60 : ℕ) : ℝ) - 1 / ((j + 61 : ℕ) : ℝ)) =
          1 / (60 : ℝ) - 1 / ((m + 60 : ℕ) : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hpart]
      have hlim : Tendsto (fun m : ℕ => ((m : ℝ) + (60 : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim' : Tendsto (fun m : ℕ => 1 / ((m + 60 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [one_div, Nat.cast_add] using hlim
      simpa [sub_zero] using tendsto_const_nhds.sub hlim'
    · intro j
      have hp0 : (0 : ℝ) < ((j + 60 : ℕ) : ℝ) := by positivity
      linarith [one_div_le_one_div_of_le hp0 (show ((j + 60 : ℕ) : ℝ) ≤ ((j + 61 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ _)]
  have htele := htele1.mul_left (3 / 4 : ℝ)
  have hsummable : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))) := by
    rw [← summable_nat_add_iff 61]
    exact Summable.of_nonneg_of_le (fun j => hterm_nn (j + 61)) htail_pt htele.summable
  rw [← hsummable.sum_add_tsum_nat_add 61]
  have htail_le : (∑' j : ℕ, (Λ (j + 61) : ℝ) / (((j + 61 : ℕ) : ℝ) ^ (243 / 100 : ℝ))) ≤ 1 / 80 := by
    have hts := ((summable_nat_add_iff 61).mpr hsummable).tsum_le_tsum htail_pt htele.summable
    rw [htele.tsum_eq] at hts
    linarith
  -- Finite prefix: restrict `Finset.range 61` to the 25 prime powers `≤ 60`!
  have hpp_cover : ∀ n ∈ Finset.range 61, IsPrimePow n → n ∈ ppFin60 := by
    intro n hn hpp
    rcases ppFin60_cover_aux n hn with h | hnot
    · exact h
    · exfalso
      rcases hnot with rfl | rfl | ⟨a, _, ha1, han, hadvd, hcop⟩
      · exact hpp.ne_zero rfl
      · exact hpp.ne_one rfl
      · rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk, hpk⟩
        have hb1 : 1 < n / a := by
          have hmul := Nat.mul_div_cancel' hadvd
          by_contra hle
          have : n / a ≤ 1 := Nat.le_of_not_lt hle
          have : a * (n / a) ≤ a * 1 := Nat.mul_le_mul_left a this
          lia
        have ha_dvd : a ∣ p ^ k := by rw [hpk]; exact hadvd
        have hb_dvd : n / a ∣ p ^ k := by rw [hpk]; exact Nat.div_dvd_of_dvd hadvd
        obtain ⟨i, _, hi_eq⟩ := (Nat.dvd_prime_pow hp).mp ha_dvd
        obtain ⟨j, _, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hb_dvd
        have hi : 0 < i := by
          rcases Nat.eq_zero_or_pos i with rfl | h
          · simp at hi_eq; lia
          · exact h
        have hj : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | h
          · simp at hj_eq; lia
          · exact h
        have hp_dvd_a : p ∣ a := hi_eq ▸ dvd_pow_self p hi.ne'
        have hp_dvd_b : p ∣ n / a := hj_eq ▸ dvd_pow_self p hj.ne'
        exact hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hp_dvd_a hp_dvd_b))
  have hsum_eq : ∑ n ∈ Finset.range 61, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) =
      ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) := by
    symm
    refine Finset.sum_subset ppFin60_subset_range fun n hn hnot => ?_
    have hnp : ¬ IsPrimePow n := fun hpp => hnot (hpp_cover n hn hpp)
    simp [ArithmeticFunction.vonMangoldt_apply, hnp]
  rw [hsum_eq]
  have hlog2 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith
  have hlog3 : Real.log 3 ≤ 1099 / 1000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (13162 / 10000 : ℝ) ^ 4 ≤ Real.exp (1099 / 1000 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog5 : Real.log 5 ≤ 161 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (14955 / 10000 : ℝ) ^ 4 ≤ Real.exp (161 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog7 : Real.log 7 ≤ 195 / 100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hstep : (16282 / 10000 : ℝ) ^ 4 ≤ Real.exp (195 / 100 : ℝ) := by
      apply exp_lower_of_dyadic 4 6 (by decide) (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) hstep
  have hlog20 : Real.log 20 ≤ 3 := by
    have h20 : (20 : ℝ) = 2 * 2 * 5 := by norm_num
    rw [h20, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h2p : (538 / 100 : ℝ) ≤ (2 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h3p : (1441 / 100 : ℝ) ≤ (3 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h4p : (289 / 10 : ℝ) ≤ (4 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h5p : (497 / 10 : ℝ) ≤ (5 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h7p : (112 : ℝ) ≤ (7 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h8p : (155 : ℝ) ≤ (8 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h9p : (207 : ℝ) ≤ (9 : ℝ) ^ (243 / 100 : ℝ) := hrpow_lb (by norm_num) (by norm_num) (by norm_num)
  have h10_43 : (268 / 100 : ℝ) ≤ (10 : ℝ) ^ (43 / 100 : ℝ) := hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have h20_43 : (360 / 100 : ℝ) ≤ (20 : ℝ) ^ (43 / 100 : ℝ) := hrpow43_lb (by norm_num) (by norm_num) (by norm_num)
  have hge10 : ∀ n : ℕ, 10 ≤ n → ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) ≤ (n : ℝ) ^ (243 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : (n : ℝ) ^ (243 / 100 : ℝ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (h10_43.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))) (by positivity)
  have hge20 : ∀ n : ℕ, 20 ≤ n → ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) ≤ (n : ℝ) ^ (243 / 100 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsplit : (n : ℝ) ^ (243 / 100 : ℝ) = (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ (43 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (h20_43.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))) (by positivity)
  have hΛ_pow : ∀ (p k : ℕ), p.Prime → 1 ≤ k → Λ (p ^ k) = Real.log (p : ℝ) := fun p k hp hk => by
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by lia), ArithmeticFunction.vonMangoldt_apply_prime hp]
  -- Integer-scaled majorant `ppCap60 n / 100000` summed by `sum_ppCap60_le`!
  have hΛ4 : Λ 4 = Real.log 2 := by
    have h := hΛ_pow 2 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ8 : Λ 8 = Real.log 2 := by
    have h := hΛ_pow 2 3 (by decide) (by decide); norm_num at h; exact h
  have hΛ9 : Λ 9 = Real.log 3 := by
    have h := hΛ_pow 3 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ16 : Λ 16 = Real.log 2 := by
    have h := hΛ_pow 2 4 (by decide) (by decide); norm_num at h; exact h
  have hΛ25 : Λ 25 = Real.log 5 := by
    have h := hΛ_pow 5 2 (by decide) (by decide); norm_num at h; exact h
  have hΛ27 : Λ 27 = Real.log 3 := by
    have h := hΛ_pow 3 3 (by decide) (by decide); norm_num at h; exact h
  have hΛ32 : Λ 32 = Real.log 2 := by
    have h := hΛ_pow 2 5 (by decide) (by decide); norm_num at h; exact h
  have hΛ49 : Λ 49 = Real.log 7 := by
    have h := hΛ_pow 7 2 (by decide) (by decide); norm_num at h; exact h
  have h10_ceil : ∀ n : ℕ, 10 ≤ n → n ≤ 20 → (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (ceilDivNat 30000000 (n ^ 2 * 268) : ℝ) / 100000 := by
    intro n h10 h20
    have hΛ : Λ n ≤ 3 := ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by positivity) (by exact_mod_cast h20)).trans hlog20)
    have h1 : (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ 3 / ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) :=
      div_le_div₀ (by norm_num) hΛ (by positivity) (hge10 n h10)
    have h2 := div_le_ceilDivNat_real 30000000 (show 0 < n ^ 2 * 268 by positivity)
    have h3 : (3 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (268 / 100 : ℝ)) =
        ((30000000 : ℕ) : ℝ) / ((n ^ 2 * 268 : ℕ) : ℝ) / 100000 := by
      push_cast; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
    rw [h3] at h1
    exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
  have h20_ceil : ∀ n : ℕ, 20 ≤ n → n ≤ 61 → (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤
      (ceilDivNat 41200000 (n ^ 2 * 360) : ℝ) / 100000 := by
    intro n h20 h61
    have hΛ : Λ n ≤ 412 / 100 := ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log (by positivity) (by exact_mod_cast h61)).trans hlog61)
    have h1 : (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ (412 / 100 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) :=
      div_le_div₀ (by norm_num) hΛ (by positivity) (hge20 n h20)
    have h2 := div_le_ceilDivNat_real 41200000 (show 0 < n ^ 2 * 360 by positivity)
    have h3 : (412 / 100 : ℝ) / ((n : ℝ) ^ (2 : ℕ) * (360 / 100 : ℝ)) =
        ((41200000 : ℕ) : ℝ) / ((n ^ 2 * 360 : ℕ) : ℝ) / 100000 := by
      push_cast; field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
    rw [h3] at h1
    exact h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))
  have hcap_pt : ∀ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ (ppCap60 n : ℝ) / 100000 := by
    intro n hn
    by_cases hspec : n ∈ ({2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49} : Finset ℕ)
    · fin_cases hspec
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 2)]
        exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h2p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 3)]
        exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) h3p).trans (by norm_num [ppCap60])
      · rw [hΛ4]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h4p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 5)]
        exact (div_le_div₀ (by norm_num) hlog5 (by norm_num) h5p).trans (by norm_num [ppCap60])
      · rw [ArithmeticFunction.vonMangoldt_apply_prime (by decide : Nat.Prime 7)]
        exact (div_le_div₀ (by norm_num) hlog7 (by norm_num) h7p).trans (by norm_num [ppCap60])
      · rw [hΛ8]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) h8p).trans (by norm_num [ppCap60])
      · rw [hΛ9]; exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) h9p).trans (by norm_num [ppCap60])
      · rw [hΛ16]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) (hge10 16 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ25]; exact (div_le_div₀ (by norm_num) hlog5 (by norm_num) (hge20 25 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ27]; exact (div_le_div₀ (by norm_num) hlog3 (by norm_num) (hge20 27 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ32]; exact (div_le_div₀ (by norm_num) hlog2 (by norm_num) (hge20 32 (by decide))).trans (by norm_num [ppCap60])
      · rw [hΛ49]; exact (div_le_div₀ (by norm_num) hlog7 (by norm_num) (hge20 49 (by decide))).trans (by norm_num [ppCap60])
    · have hbounds : 10 ≤ n ∧ n ≤ 61 ∧ ppCap60 n =
          if n ≤ 20 then ceilDivNat 30000000 (n ^ 2 * 268) else ceilDivNat 41200000 (n ^ 2 * 360) := by
        revert n hn hspec; decide
      rcases hbounds with ⟨h10, h61, hcap_eq⟩
      rw [hcap_eq]
      split_ifs with hle20
      · exact h10_ceil n h10 hle20
      · exact h20_ceil n (by lia) h61
  have hpref_le : ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ)) ≤ 32250 / 100000 := by
    calc ∑ n ∈ ppFin60, (Λ n : ℝ) / ((n : ℝ) ^ (243 / 100 : ℝ))
        ≤ ∑ n ∈ ppFin60, (ppCap60 n : ℝ) / 100000 := Finset.sum_le_sum hcap_pt
      _ = (∑ n ∈ ppFin60, (ppCap60 n : ℝ)) / 100000 := (Finset.sum_div ..).symm
      _ ≤ 32250 / 100000 := div_le_div_of_nonneg_right (by exact_mod_cast sum_ppCap60_le) (by norm_num)
  linarith

/-! ### Part 2: Exact Partial-Fraction & Hadamard–Poisson Identities -/

/-- Exact two-pole vertical-line cancellation: for any `s₁, s₂ : ℂ` and `σ₁ : ℝ` strictly to the
right of both poles (`s₁.re < σ₁`, `s₂.re < σ₁`), the symmetric truncated integral
`∫ y in -T..T, (1 / ((σ₁ + y*I) - s₁) - 1 / ((σ₁ + y*I) - s₂))` tends to `0` as `T → ∞`. -/
theorem tendsto_vertical_two_pole_zero (s₁ s₂ : ℂ) {σ₁ : ℝ}
    (h1 : s₁.re < σ₁) (h2 : s₂.re < σ₁) :
    Tendsto (fun T : ℝ =>
      ∫ y : ℝ in -T..T,
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂)))
      atTop (𝓝 0) := by
  have hone : ∀ (a b : ℝ) (ha : 0 < a),
      ∀ T : ℝ, ∫ y : ℝ in -T..T, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
        ((Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a) : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) : ℝ) : ℂ) * I := by
    intro a b ha T
    -- Compute real and imaginary parts separately via FTC!
    have hre_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => Real.arctan ((u - b) / a))
        (a / (a ^ 2 + (y - b) ^ 2)) y := by
      intro y
      have hlin : HasDerivAt (fun u : ℝ => (u - b) / a) (1 / a) y := by
        simpa using ((hasDerivAt_id y).sub_const b).div_const a
      refine (hlin.arctan).congr_deriv ?_
      have ha_ne : a ≠ 0 := ha.ne'
      have hden_ne : a ^ 2 + (y - b) ^ 2 ≠ 0 := by positivity
      field_simp [ha_ne, hden_ne]
    have him_deriv : ∀ y : ℝ, HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * Real.log (a ^ 2 + (u - b) ^ 2))
        (-(y - b) / (a ^ 2 + (y - b) ^ 2)) y := by
      intro y
      have hsq : HasDerivAt (fun u : ℝ => a ^ 2 + (u - b) ^ 2) (2 * (y - b)) y := by
        have h1 : HasDerivAt (fun u : ℝ => u - b) 1 y := by
          simpa using (hasDerivAt_id y).sub_const b
        have h2 := h1.pow 2
        simpa [pow_one] using (hasDerivAt_const y (a ^ 2)).fun_add h2
      have hpos : a ^ 2 + (y - b) ^ 2 ≠ 0 := by positivity
      refine ((hsq.log hpos).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      field_simp [hpos]
    have hre_cont : Continuous (fun y : ℝ => a / (a ^ 2 + (y - b) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show a ^ 2 + (y - b) ^ 2 ≠ 0 by positivity)
    have him_cont : Continuous (fun y : ℝ => -(y - b) / (a ^ 2 + (y - b) ^ 2)) :=
      (continuous_id.sub continuous_const).neg.div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show a ^ 2 + (y - b) ^ 2 ≠ 0 by positivity)
    have hre_int : ∫ y : ℝ in -T..T, a / (a ^ 2 + (y - b) ^ 2) =
        Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hre_deriv y)
        (hre_cont.intervalIntegrable _ _)
    have him_int : ∫ y : ℝ in -T..T, -(y - b) / (a ^ 2 + (y - b) ^ 2) =
        -(1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => him_deriv y)
        (him_cont.intervalIntegrable _ _)]
      rw [Real.log_div (by positivity) (by positivity)]
      ring
    have hcongr : ∫ y : ℝ in -T..T, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
        (∫ y : ℝ in -T..T, ((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) +
          (∫ y : ℝ in -T..T, ((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) * I := by
      have h1 : ∀ y : ℝ, (1 : ℂ) / (((a : ℂ) + ((y - b : ℝ) : ℂ) * I)) =
          (((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) +
            (((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) * I := by
        intro y
        have hden_pos : 0 < a ^ 2 + (y - b) ^ 2 := by positivity
        have hne : ((a : ℂ) + ((y - b : ℝ) : ℂ) * I) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [div_eq_iff hne]
        apply Complex.ext <;>
          simp only [add_mul, mul_add, mul_assoc,
            Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im] <;>
          field_simp [hden_pos.ne'] <;> ring
      simp_rw [h1]
      have hi1 : IntervalIntegrable (fun y : ℝ => ((a / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ)) volume (-T) T :=
        (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y : ℝ => ((-(y - b) / (a ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) * I) volume (-T) T :=
        ((Complex.continuous_ofReal.comp him_cont).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_mul_const]
    rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hre_int, him_int]
    push_cast
    ring
  have ha1 : 0 < σ₁ - s₁.re := by linarith
  have ha2 : 0 < σ₁ - s₂.re := by linarith
  have hrewrite : ∀ T : ℝ,
      (∫ y : ℝ in -T..T,
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂))) =
      ((Real.arctan ((T - s₁.im) / (σ₁ - s₁.re)) - Real.arctan ((-T - s₁.im) / (σ₁ - s₁.re))) -
       (Real.arctan ((T - s₂.im) / (σ₁ - s₂.re)) - Real.arctan ((-T - s₂.im) / (σ₁ - s₂.re))) : ℝ) -
      ((((1 / 2 : ℝ) * Real.log (((σ₁ - s₁.re) ^ 2 + (T - s₁.im) ^ 2) / ((σ₁ - s₁.re) ^ 2 + (-T - s₁.im) ^ 2))) -
        ((1 / 2 : ℝ) * Real.log (((σ₁ - s₂.re) ^ 2 + (T - s₂.im) ^ 2) / ((σ₁ - s₂.re) ^ 2 + (-T - s₂.im) ^ 2))) : ℝ) : ℂ) * I := by
    intro T
    have hc1 : ∀ y : ℝ, ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ =
        ((σ₁ - s₁.re : ℝ) : ℂ) + ((y - s₁.im : ℝ) : ℂ) * I := fun y => by
      apply Complex.ext <;> simp
    have hc2 : ∀ y : ℝ, ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ =
        ((σ₁ - s₂.re : ℝ) : ℂ) + ((y - s₂.im : ℝ) : ℂ) * I := fun y => by
      apply Complex.ext <;> simp
    simp_rw [hc1, hc2]
    have hint1 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((σ₁ - s₁.re : ℝ) : ℂ) + ((y - s₁.im : ℝ) : ℂ) * I)) volume (-T) T :=
      (continuous_const.div (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
        (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y : ℝ => (1 : ℂ) / (((σ₁ - s₂.re : ℝ) : ℂ) + ((y - s₂.im : ℝ) : ℂ) * I)) volume (-T) T :=
      (continuous_const.div (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
        (fun y h0 => by have := congrArg Complex.re h0; simp at this; linarith)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hint1 hint2, hone _ _ ha1 T, hone _ _ ha2 T]
    push_cast
    ring
  simp_rw [hrewrite]
  have harctan_lim : ∀ (a b : ℝ) (ha : 0 < a),
      Tendsto (fun T : ℝ => Real.arctan ((T - b) / a) - Real.arctan ((-T - b) / a)) atTop (𝓝 Real.pi) := by
    intro a b ha
    have ht1 : Tendsto (fun T : ℝ => (T - b) / a) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha
    have ht2 : Tendsto (fun T : ℝ => (-T - b) / a) atTop atBot := by
      have hneg : Tendsto (fun T : ℝ => -T - b) atTop atBot := by
        simpa [sub_eq_add_neg] using tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds
      simpa [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr ha)
    have htop := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
    have hbot := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht2
    simpa [Function.comp_def, sub_neg_eq_add, add_halves] using htop.sub hbot
  have hlog_lim : ∀ (a b : ℝ) (ha : 0 < a),
      Tendsto (fun T : ℝ => (1 / 2 : ℝ) * Real.log ((a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2))) atTop (𝓝 0) := by
    intro a b ha
    have hratio : Tendsto (fun T : ℝ => (a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2)) atTop (𝓝 1) := by
      have hinv0 : Tendsto (fun T : ℝ => 1 / T) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Tendsto (fun T : ℝ => 1 / T ^ 2) atTop (𝓝 0) := by
        simpa [one_div, sq] using hinv0.mul hinv0
      have hnum : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2) + (1 - b * (1 / T)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2)) atTop (𝓝 0) := by
          simpa using hinv2.const_mul (a ^ 2)
        have h2 : Tendsto (fun T : ℝ => (1 - b * (1 / T)) ^ 2) atTop (𝓝 1) := by
          have hb : Tendsto (fun T : ℝ => 1 - b * (1 / T)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (hinv0.const_mul b)
          simpa using hb.pow 2
        simpa using h1.add h2
      have hden : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2) + (1 + b * (1 / T)) ^ 2) atTop (𝓝 1) := by
        have h1 : Tendsto (fun T : ℝ => a ^ 2 * (1 / T ^ 2)) atTop (𝓝 0) := by
          simpa using hinv2.const_mul (a ^ 2)
        have h2 : Tendsto (fun T : ℝ => (1 + b * (1 / T)) ^ 2) atTop (𝓝 1) := by
          have hb : Tendsto (fun T : ℝ => 1 + b * (1 / T)) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add (hinv0.const_mul b)
          simpa using hb.pow 2
        simpa using h1.add h2
      have hev : (fun T : ℝ => (a ^ 2 * (1 / T ^ 2) + (1 - b * (1 / T)) ^ 2) /
            (a ^ 2 * (1 / T ^ 2) + (1 + b * (1 / T)) ^ 2)) =ᶠ[atTop]
          fun T : ℝ => (a ^ 2 + (T - b) ^ 2) / (a ^ 2 + (-T - b) ^ 2) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
        have hT0 : T ≠ 0 := hT.ne'
        have hd1 : a ^ 2 + (-T - b) ^ 2 ≠ 0 := by positivity
        field_simp [hT0, hd1]
        ring
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr' hev
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog
    simpa [Function.comp_def] using hlog.const_mul (1 / 2 : ℝ)
  have hre0 : Tendsto (fun T : ℝ =>
      ((Real.arctan ((T - s₁.im) / (σ₁ - s₁.re)) - Real.arctan ((-T - s₁.im) / (σ₁ - s₁.re))) -
       (Real.arctan ((T - s₂.im) / (σ₁ - s₂.re)) - Real.arctan ((-T - s₂.im) / (σ₁ - s₂.re))) : ℝ))
      atTop (𝓝 0) := by
    simpa using (harctan_lim _ _ ha1).sub (harctan_lim _ _ ha2)
  have him0 : Tendsto (fun T : ℝ =>
      ((1 / 2 : ℝ) * Real.log (((σ₁ - s₁.re) ^ 2 + (T - s₁.im) ^ 2) / ((σ₁ - s₁.re) ^ 2 + (-T - s₁.im) ^ 2))) -
      ((1 / 2 : ℝ) * Real.log (((σ₁ - s₂.re) ^ 2 + (T - s₂.im) ^ 2) / ((σ₁ - s₂.re) ^ 2 + (-T - s₂.im) ^ 2))))
      atTop (𝓝 0) := by
    simpa using (hlog_lim _ _ ha1).sub (hlog_lim _ _ ha2)
  have hc1 := (Complex.continuous_ofReal.tendsto 0).comp hre0
  have hc2 := ((Complex.continuous_ofReal.tendsto 0).comp him0).mul_const I
  simpa [Function.comp_def] using hc1.sub hc2

/-- Elementary vertical tail bound `∫_{-T}^T (A + B * log(2 + R + |y|)) / (R^2 + (y - t)^2) dy`
is `O((A + B * log(2 + R + |t|)) / R)` uniformly in `T ≥ 0`. -/
private lemma integral_log_div_sq_le {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 2 ≤ R) :
    ∀ t : ℝ, ∀ T : ℝ, 0 ≤ T →
      ∫ y : ℝ in -T..T, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
        ((Real.pi + 32) / R) * (A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R)) := by
  intro t T hT
  have hR_pos : 0 < R := by linarith
  have hsub : ∀ y : ℝ, Real.log (2 + R + |y|) ≤
      Real.log (2 + R + |t|) + Real.log R + 2 * Real.sqrt (|y - t| / R) := by
    intro y
    have htri : |y| ≤ |t| + |y - t| := by
      have := abs_add_le t (y - t); simpa [add_sub_cancel] using this
    have hmul : 2 + R + |y| ≤ (2 + R + |t|) * (R * (1 + |y - t| / R)) := by
      have h1 : R * (1 + |y - t| / R) = R + |y - t| := by field_simp [hR_pos.ne']
      rw [h1]
      nlinarith [abs_nonneg t, abs_nonneg (y - t)]
    have hlog1 : Real.log (2 + R + |y|) ≤
        Real.log (2 + R + |t|) + Real.log R + Real.log (1 + |y - t| / R) := by
      have h := Real.log_le_log (by positivity) hmul
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hR_pos.ne' (by positivity)] at h
      linarith
    have hlog2 : Real.log (1 + |y - t| / R) ≤ 2 * Real.sqrt (|y - t| / R) := by
      have hv_nn : 0 ≤ |y - t| / R := by positivity
      have hsq : 1 + |y - t| / R ≤ (1 + Real.sqrt (|y - t| / R)) ^ 2 := by
        have hsr : Real.sqrt (|y - t| / R) ^ 2 = |y - t| / R := Real.sq_sqrt hv_nn
        nlinarith [Real.sqrt_nonneg (|y - t| / R)]
      have h1 : Real.log (1 + |y - t| / R) ≤ 2 * Real.log (1 + Real.sqrt (|y - t| / R)) := by
        calc Real.log (1 + |y - t| / R)
            ≤ Real.log ((1 + Real.sqrt (|y - t| / R)) ^ 2) :=
              Real.log_le_log (by positivity) hsq
          _ = 2 * Real.log (1 + Real.sqrt (|y - t| / R)) := by
              rw [Real.log_pow]; push_cast; ring
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sqrt (|y - t| / R) by positivity)
      linarith
    linarith
  have hsqrt_maj : ∀ y : ℝ, Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2) ≤
      4 * R ^ (-(1 / 2 : ℝ)) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
    intro y
    set u : ℝ := |y - t|
    have hu_nn : 0 ≤ u := abs_nonneg _
    have hru_pos : 0 < R + u := by linarith
    have hsq_ineq : (R + u) ^ 3 * u ≤ 16 * (R ^ 2 + u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (R - u), sq_nonneg (R ^ 2 - u ^ 2), sq_nonneg (2 * R - u)]
    have hsqrt_eq : Real.sqrt (u / R) = Real.sqrt u * R ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div hu_nn, div_eq_mul_inv, Real.sqrt_eq_rpow R, ← Real.rpow_neg hR_pos.le]
    have hlhs : Real.sqrt (u / R) / (R ^ 2 + u ^ 2) =
        R ^ (-(1 / 2 : ℝ)) * (Real.sqrt u / (R ^ 2 + u ^ 2)) := by
      rw [hsqrt_eq]; ring
    have hmain : Real.sqrt u / (R ^ 2 + u ^ 2) ≤ 4 * (R + u) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hru_pos.le, div_le_iff₀ (by positivity)]
      have hmul_pos : 0 < (R + u) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hru_pos _
      have hrw : 4 * ((R + u) ^ (3 / 2 : ℝ))⁻¹ * (R ^ 2 + u ^ 2) =
          ((R ^ 2 + u ^ 2) * 4) / (R + u) ^ (3 / 2 : ℝ) := by ring
      rw [hrw, le_div_iff₀ hmul_pos]
      have hsq_pos : 0 ≤ Real.sqrt u * (R + u) ^ (3 / 2 : ℝ) := by positivity
      have hrhs_pos : 0 ≤ (R ^ 2 + u ^ 2) * 4 := by positivity
      have hpow2 : (Real.sqrt u * (R + u) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((R ^ 2 + u ^ 2) * 4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu_nn, ← Real.rpow_natCast ((R + u) ^ _),
          ← Real.rpow_mul hru_pos.le]
        have h3 : ((3 / 2 : ℝ) * (2 : ℕ)) = (3 : ℕ) := by norm_num
        rw [h3, Real.rpow_natCast]
        nlinarith
      nlinarith
    have hR2 : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR_pos.le _
    have heq : (y - t) ^ 2 = u ^ 2 := by dsimp [u]; exact (sq_abs (y - t)).symm
    rw [heq, hlhs]
    have h := mul_le_mul_of_nonneg_left hmain hR2
    linarith
  -- Integrate `1 / (R^2 + (y - t)^2) ≤ π / R` and `(R + |y - t|)^(-3/2) ≤ 4 * R^(-1/2)`!
  have hint_atan : ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ Real.pi / R := by
    have hder : ∀ y : ℝ, HasDerivAt (fun u : ℝ => (1 / R) * Real.arctan ((u - t) / R))
        (1 / (R ^ 2 + (y - t) ^ 2)) y := by
      intro y
      have hlin : HasDerivAt (fun u : ℝ => (u - t) / R) (1 / R) y := by
        simpa using ((hasDerivAt_id y).sub_const t).div_const R
      refine ((hlin.arctan).const_mul (1 / R)).congr_deriv ?_
      have hden : R ^ 2 + (y - t) ^ 2 ≠ 0 := by positivity
      field_simp [hR_pos.ne', hden]
    have hcont : Continuous (fun y : ℝ => 1 / (R ^ 2 + (y - t) ^ 2)) :=
      continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hder y)
      (hcont.intervalIntegrable _ _)]
    have h1 := Real.arctan_lt_pi_div_two ((T - t) / R)
    have h2 := Real.neg_pi_div_two_lt_arctan ((-T - t) / R)
    have hdiff : Real.arctan ((T - t) / R) - Real.arctan ((-T - t) / R) ≤ Real.pi := by linarith
    calc (1 / R) * Real.arctan ((T - t) / R) - (1 / R) * Real.arctan ((-T - t) / R)
        = (1 / R) * (Real.arctan ((T - t) / R) - Real.arctan ((-T - t) / R)) := by ring
      _ ≤ (1 / R) * Real.pi := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = Real.pi / R := by ring
  have hint_rpow : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤ 4 * R ^ (-(1 / 2 : ℝ)) := by
    have hcont : Continuous (fun y : ℝ => (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
      (continuous_const.add (continuous_id.sub continuous_const).abs).rpow_const
        (fun y => Or.inl (show R + |y - t| ≠ 0 by linarith [abs_nonneg (y - t)]))
    -- Bound on `[-T, T]` by splitting at `t` (enlarging `[-T, T]` to `[min (-T) t, max T t]`):
    set Lo : ℝ := min (-T) t
    set Hi : ℝ := max T t
    have hL_le : Lo ≤ -T := min_le_left _ _
    have hL_t : Lo ≤ t := min_le_right _ _
    have hT_U : T ≤ Hi := le_max_left _ _
    have ht_U : t ≤ Hi := le_max_right _ _
    have hsub_int : ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤
        ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
      have h1 : ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
          (∫ y : ℝ in Lo..(-T), (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
          ((∫ y : ℝ in (-T)..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))) +
            ∫ y : ℝ in T..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ))) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable (-T) T) (hcont.intervalIntegrable T Hi),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable Lo (-T)) (hcont.intervalIntegrable (-T) Hi)]
      have hnn1 : 0 ≤ ∫ y : ℝ in Lo..(-T), (R + |y - t|) ^ (-(3 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hL_le fun y _ => Real.rpow_nonneg (by linarith [abs_nonneg (y - t)]) _
      have hnn2 : 0 ≤ ∫ y : ℝ in T..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) :=
        intervalIntegral.integral_nonneg hT_U fun y _ => Real.rpow_nonneg (by linarith [abs_nonneg (y - t)]) _
      linarith
    have hsplit_t : ∫ y : ℝ in Lo..Hi, (R + |y - t|) ^ (-(3 / 2 : ℝ)) =
        (∫ y : ℝ in Lo..t, (R + (t - y)) ^ (-(3 / 2 : ℝ))) +
        ∫ y : ℝ in t..Hi, (R + (y - t)) ^ (-(3 / 2 : ℝ)) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable Lo t) (hcont.intervalIntegrable t Hi)]
      congr 1
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hL_t] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), neg_sub]
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le ht_U] at hy
        rw [abs_of_nonneg (by linarith [hy.1])]
    have hleft : ∫ y : ℝ in Lo..t, (R + (t - y)) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      have hder : ∀ y ∈ Set.uIcc Lo t, HasDerivAt (fun u : ℝ => 2 * (R + (t - u)) ^ (-(1 / 2 : ℝ)))
          ((R + (t - y)) ^ (-(3 / 2 : ℝ))) y := by
        intro y hy
        rw [Set.uIcc_of_le hL_t] at hy
        have hpos : 0 < R + (t - y) := by linarith [hy.2]
        have hlin : HasDerivAt (fun u : ℝ => R + (t - u)) (-1) y := by
          simpa using (hasDerivAt_const y R).fun_add ((hasDerivAt_const y t).fun_sub (hasDerivAt_id y))
        refine ((hlin.rpow_const (Or.inl hpos.ne')).const_mul 2).congr_deriv ?_
        have heq : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
        rw [heq]; ring
      have hcontL : ContinuousOn (fun y : ℝ => (R + (t - y)) ^ (-(3 / 2 : ℝ))) (Set.uIcc Lo t) := by
        refine (continuousOn_const.add (continuousOn_const.sub continuousOn_id)).rpow_const fun y hy => ?_
        rw [Set.uIcc_of_le hL_t] at hy
        exact Or.inl (show R + (t - y) ≠ 0 by linarith [hy.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontL.intervalIntegrable)]
      have hnn : 0 ≤ 2 * (R + (t - Lo)) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      simp only [sub_self, add_zero]
      linarith
    have hright : ∫ y : ℝ in t..Hi, (R + (y - t)) ^ (-(3 / 2 : ℝ)) ≤ 2 * R ^ (-(1 / 2 : ℝ)) := by
      have hder : ∀ y ∈ Set.uIcc t Hi, HasDerivAt (fun u : ℝ => -2 * (R + (u - t)) ^ (-(1 / 2 : ℝ)))
          ((R + (y - t)) ^ (-(3 / 2 : ℝ))) y := by
        intro y hy
        rw [Set.uIcc_of_le ht_U] at hy
        have hpos : 0 < R + (y - t) := by linarith [hy.1]
        have hlin : HasDerivAt (fun u : ℝ => R + (u - t)) 1 y := by
          simpa using (hasDerivAt_const y R).fun_add ((hasDerivAt_id y).sub_const t)
        refine ((hlin.rpow_const (Or.inl hpos.ne')).const_mul (-2)).congr_deriv ?_
        have heq : (-(1 / 2 : ℝ)) - 1 = -(3 / 2 : ℝ) := by norm_num
        rw [heq]; ring
      have hcontR : ContinuousOn (fun y : ℝ => (R + (y - t)) ^ (-(3 / 2 : ℝ))) (Set.uIcc t Hi) := by
        refine (continuousOn_const.add (continuousOn_id.sub continuousOn_const)).rpow_const fun y hy => ?_
        rw [Set.uIcc_of_le ht_U] at hy
        exact Or.inl (show R + (y - t) ≠ 0 by linarith [hy.1])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcontR.intervalIntegrable)]
      have hnn : 0 ≤ 2 * (R + (Hi - t)) ^ (-(1 / 2 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
      simp only [sub_self, add_zero]
      linarith
    linarith
  set C0 : ℝ := A + B * Real.log (2 + R + |t|) + B * Real.log R
  have hC0_nn : 0 ≤ C0 := by
    have h1 : 0 ≤ Real.log (2 + R + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h2 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    dsimp [C0]; positivity
  have hpt : ∀ y : ℝ, (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
      C0 * (1 / (R ^ 2 + (y - t) ^ 2)) +
        (8 * B * R ^ (-(1 / 2 : ℝ))) * (R + |y - t|) ^ (-(3 / 2 : ℝ)) := by
    intro y
    have hden_pos : 0 < R ^ 2 + (y - t) ^ 2 := by positivity
    have h1 : A + B * Real.log (2 + R + |y|) ≤ C0 + 2 * B * Real.sqrt (|y - t| / R) := by
      have hs := hsub y
      have hmul := mul_le_mul_of_nonneg_left hs hB
      dsimp [C0]; linarith
    have h2 : (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2) ≤
        C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by
      have hdiv := div_le_div_of_nonneg_right h1 hden_pos.le
      have heq : (C0 + 2 * B * Real.sqrt (|y - t| / R)) / (R ^ 2 + (y - t) ^ 2) =
          C0 * (1 / (R ^ 2 + (y - t) ^ 2)) + 2 * B * (Real.sqrt (|y - t| / R) / (R ^ 2 + (y - t) ^ 2)) := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hsqrt_maj y) (show 0 ≤ 2 * B by linarith)
    linarith
  have hcontL : Continuous (fun y : ℝ => (A + B * Real.log (2 + R + |y|)) / (R ^ 2 + (y - t) ^ 2)) :=
    (continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_abs).log fun y => show 2 + R + |y| ≠ 0 by linarith [abs_nonneg y]))).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity)
  have hcont1 : Continuous (fun y : ℝ => C0 * (1 / (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity))
  have hcont2 : Continuous (fun y : ℝ => (8 * B * R ^ (-(1 / 2 : ℝ))) * (R + |y - t|) ^ (-(3 / 2 : ℝ))) :=
    continuous_const.mul ((continuous_const.add (continuous_id.sub continuous_const).abs).rpow_const
      fun y => Or.inl (show R + |y - t| ≠ 0 by linarith [abs_nonneg (y - t)]))
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -T ≤ T)
    (hcontL.intervalIntegrable (-T) T) ((hcont1.add hcont2).intervalIntegrable (-T) T)
    (fun y _ => hpt y)
  simp only [Pi.add_apply] at hint_le
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have hR_inv : R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ)) = 1 / R := by
    rw [← Real.rpow_add hR_pos]
    have heq : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -(1 : ℝ) := by norm_num
    rw [heq, Real.rpow_neg_one, one_div]
  have hterm1 : C0 * ∫ y : ℝ in -T..T, 1 / (R ^ 2 + (y - t) ^ 2) ≤ C0 * (Real.pi / R) :=
    mul_le_mul_of_nonneg_left hint_atan hC0_nn
  have hterm2 : (8 * B * R ^ (-(1 / 2 : ℝ))) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ)) ≤
      (32 / R) * B := by
    have h := mul_le_mul_of_nonneg_left hint_rpow (show 0 ≤ 8 * B * R ^ (-(1 / 2 : ℝ)) by positivity)
    calc (8 * B * R ^ (-(1 / 2 : ℝ))) * ∫ y : ℝ in -T..T, (R + |y - t|) ^ (-(3 / 2 : ℝ))
        ≤ (8 * B * R ^ (-(1 / 2 : ℝ))) * (4 * R ^ (-(1 / 2 : ℝ))) := h
      _ = 32 * B * (R ^ (-(1 / 2 : ℝ)) * R ^ (-(1 / 2 : ℝ))) := by ring
      _ = 32 * B * (1 / R) := by rw [hR_inv]
      _ = (32 / R) * B := by ring
  have hB_le : B ≤ C0 + 2 * B := by linarith
  have hfinal : C0 * (Real.pi / R) + (32 / R) * B ≤
      ((Real.pi + 32) / R) * (C0 + 2 * B) := by
    have h1 : C0 * (Real.pi / R) ≤ (Real.pi / R) * (C0 + 2 * B) := by
      have : 0 ≤ Real.pi / R := by positivity
      nlinarith
    have h2 : (32 / R) * B ≤ (32 / R) * (C0 + 2 * B) := by
      have : 0 ≤ 32 / R := by positivity
      nlinarith
    have hsum := add_le_add h1 h2
    exact hsum.trans_eq (by ring)
  have hC0_eq : C0 + 2 * B = A + B * Real.log (2 + R + |t|) + B * (2 + Real.log R) := by
    dsimp [C0]; ring
  rw [hC0_eq] at hfinal
  linarith

/-! #### Conjugate Symmetry & Functional Equation Helpers for `LFunction` / `completedLFunction` / `xi` -/

private lemma level_ne_one_of_ne_one' {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) :
    f ≠ 1 := by
  intro hf1
  subst hf1
  exact hψ (Subsingleton.elim ψ 1)

private lemma gammaFactor_ne_zero_of_re_pos' {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor ψ s ≠ 0 := by
  rcases ψ.even_or_odd with hψ | hψ
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [hψ.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

private lemma differentiableOn_Gammaℝ_rightHalf' :
    DifferentiableOn ℂ Gammaℝ {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s :=
    ((differentiableAt_id.neg).div_const 2).const_cpow (Or.inl hpi)
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) s :=
    (Complex.differentiableAt_Gamma (s / 2) (not_neg_nat_of_re_pos' hs2)).comp s
      (differentiableAt_id.div_const 2)
  rw [show Gammaℝ = fun z => (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from funext Gammaℝ_def]
  exact (hd1.mul hd2).differentiableWithinAt

private lemma differentiableOn_gammaFactor_rightHalf' {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    DifferentiableOn ℂ (DirichletCharacter.gammaFactor ψ) {s : ℂ | 0 < s.re} := by
  have hd_GR := differentiableOn_Gammaℝ_rightHalf'
  rcases ψ.even_or_odd with hψ | hψ
  · rw [show DirichletCharacter.gammaFactor ψ = Gammaℝ from funext hψ.gammaFactor_def]
    exact hd_GR
  · rw [show DirichletCharacter.gammaFactor ψ = fun s => Gammaℝ (s + 1) from funext hψ.gammaFactor_def]
    intro s hs
    have hs1 : s + 1 ∈ {w : ℂ | 0 < w.re} := by
      have hs' : 0 < s.re := hs
      change 0 < (s + 1).re; simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    exact ((hd_GR.differentiableAt (hopen.mem_nhds hs1)).comp s
      (differentiableAt_id.add_const 1)).differentiableWithinAt

/-- Logarithmic derivative of `gammaFactor ψ` on `0 < s.re`. -/
theorem logDeriv_gammaFactor_eq {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 0 < s.re) :
    deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s =
      if ψ (-1) = 1 then -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2)
      else -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2) := by
  rcases ψ.even_or_odd with hψ | hψ
  · have hev : ψ (-1) = 1 := hψ
    simp only [hev, ↓reduceIte]
    have hfun : DirichletCharacter.gammaFactor ψ = Gammaℝ := funext hψ.gammaFactor_def
    rw [hfun]
    exact logDeriv_Gammaℝ_eq hs
  · have hnot : ¬ (ψ (-1) = 1) := fun he => by
      have h2 : ψ (-1) = -1 := hψ
      have : (1 : ℂ) = -1 := he.symm.trans h2
      norm_num at this
    simp only [hnot, ↓reduceIte]
    have hfun : DirichletCharacter.gammaFactor ψ = fun z => Gammaℝ (z + 1) := funext hψ.gammaFactor_def
    rw [hfun]
    have hs1 : 0 < (s + 1).re := by simp; linarith
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hd_GR : DifferentiableAt ℂ Gammaℝ (s + 1) :=
      differentiableOn_Gammaℝ_rightHalf'.differentiableAt (hopen.mem_nhds hs1)
    have hcomp : deriv (fun z => Gammaℝ (z + 1)) s = deriv Gammaℝ (s + 1) := by
      simpa [Function.comp_def] using (hd_GR.hasDerivAt.comp s ((hasDerivAt_id s).add_const (1 : ℂ))).deriv
    rw [hcomp]
    exact logDeriv_Gammaℝ_eq hs1

/-- Logarithmic growth bound for `gammaFactor ψ` on `1 / 2 ≤ s.re`:
`‖(γ_ψ'/γ_ψ)(s)‖ ≤ 6 + (5 / 2) * log (2 + ‖s‖)`. -/
theorem norm_logDeriv_gammaFactor_le_log {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      6 + (5 / 2 : ℝ) * Real.log (2 + ‖s‖) := by
  have hs_pos : 0 < s.re := by linarith
  rw [logDeriv_gammaFactor_eq ψ hs_pos]
  have hpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 5 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    have h := log_pi_lt_11448
    linarith
  split_ifs
  · have hre : 1 / 4 ≤ (s / 2).re := by rw [div_ofNat_re]; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre
    have hns : 1 + ‖s / 2‖ ≤ 2 + ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma (s / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    linarith
  · have hre : 1 / 4 ≤ ((s + 1) / 2).re := by simp; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre
    have hns : 1 + ‖(s + 1) / 2‖ ≤ 2 + ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 := norm_add_le s (1 : ℂ)
      rw [norm_one] at h1
      linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    linarith

/-- Parity invariance of inverse character: `ψ⁻¹ (-1) = 1 ↔ ψ (-1) = 1`. -/
lemma isEven_inv_iff {f : ℕ} (ψ : DirichletCharacter ℂ f) :
    ψ⁻¹ (-1) = 1 ↔ ψ (-1) = 1 := by
  have hu : IsUnit ((-1 : ZMod f)) := isUnit_one.neg
  have hmul : ψ (-1) * ψ⁻¹ (-1) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  constructor
  · intro h; rw [h, mul_one] at hmul; exact hmul
  · intro h; rw [h, one_mul] at hmul; exact hmul

/-- Conjugate symmetry of `gammaFactor` log-derivative on `0 < s.re`:
`starRingEnd ℂ ((γ_ψ'/γ_ψ)(s)) = (γ_{ψ⁻¹}'/γ_{ψ⁻¹})(starRingEnd ℂ s)`. -/
theorem logDeriv_gammaFactor_conj {f : ℕ} (ψ : DirichletCharacter ℂ f) {s : ℂ} (hs : 0 < s.re) :
    starRingEnd ℂ (deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s) =
      deriv (DirichletCharacter.gammaFactor ψ⁻¹) (starRingEnd ℂ s) /
        DirichletCharacter.gammaFactor ψ⁻¹ (starRingEnd ℂ s) := by
  have hs' : 0 < (starRingEnd ℂ s).re := by simpa using hs
  rw [logDeriv_gammaFactor_eq ψ hs, logDeriv_gammaFactor_eq ψ⁻¹ hs']
  simp only [isEven_inv_iff]
  have hhalf_conj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  split_ifs
  · rw [map_add, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_mul,
      hhalf_conj, digamma_conj (by rw [div_ofNat_re]; linarith), map_div₀, map_ofNat]
  · rw [map_add, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat, map_mul,
      hhalf_conj, digamma_conj (by simp; linarith), map_div₀, map_add, map_one, map_ofNat]

/-- Conjugate symmetry `starRingEnd ℂ (χ n) = χ⁻¹ n` for every Dirichlet character `χ`. -/
lemma dirichlet_conj_eq_inv {f : ℕ} (χ : DirichletCharacter ℂ f) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ⁻¹ n := by
  by_cases hu : IsUnit (n : ZMod f)
  · have hmul : χ n * χ⁻¹ n = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
    have hnorm : ‖χ n‖ = 1 := by
      have hle1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have hle2 : ‖χ⁻¹ n‖ ≤ 1 := χ⁻¹.norm_le_one n
      have hp : ‖χ n‖ * ‖χ⁻¹ n‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [norm_nonneg (χ n), norm_nonneg (χ⁻¹ n)]
    have hsq : starRingEnd ℂ (χ n) * χ n = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hne : χ n ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (by rw [hsq, mul_comm (χ⁻¹ n), hmul])
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, _root_.map_zero]

/-- Conjugate symmetry of `LFunction`: for `ψ ≠ 1` and ALL `s : ℂ`,
`LFunction ψ⁻¹ s = starRingEnd ℂ (LFunction ψ (starRingEnd ℂ s))`. -/
theorem LFunction_inv_eq_conj {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction ψ⁻¹ s = starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  let g : ℂ → ℂ := fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z))
  have hg_diff : Differentiable ℂ g := fun z => by
    have hL := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ z)).hasDerivAt
    have hG : HasDerivAt g (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ z))) z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 := hasDerivAt_iff_tendsto_slope.mp hL
      have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
      have hmap : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw ((starRingEnd ℂ).injective h)
      have hcomp := (hcont.tendsto _).comp (h1.comp hmap)
      refine hcomp.congr fun w => ?_
      simp only [Function.comp_def, slope_def_field, g, map_div₀, map_sub, Complex.conj_conj]
    exact hG.differentiableAt
  have han1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ⁻¹) Set.univ :=
    (DirichletCharacter.differentiable_LFunction hψinv).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have heq_right : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction ψ⁻¹ z = g z := by
    intro z hz
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp [g]
    rw [DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hz, DirichletCharacter.LFunction_eq_LSeries ψ hz']
    unfold LSeries
    have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re ψ hz'
    have hconj : HasSum (fun n : ℕ => starRingEnd ℂ (LSeries.term (↗ψ) (starRingEnd ℂ z) n))
        (starRingEnd ℂ (∑' n : ℕ, LSeries.term (↗ψ) (starRingEnd ℂ z) n)) :=
      hsum.hasSum.map (starRingEnd ℂ) Complex.continuous_conj
    have hterm : (fun n : ℕ => starRingEnd ℂ (LSeries.term (↗ψ) (starRingEnd ℂ z) n)) =
        fun n : ℕ => LSeries.term (↗ψ⁻¹) z n := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, map_div₀]
        congr 1
        · exact dirichlet_conj_eq_inv ψ n
        · have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
            ← Complex.exp_conj, map_mul, Complex.conj_conj]
          congr 2
          have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
            rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
              Complex.ofReal_log (Nat.cast_nonneg n)]
          rw [hlog, Complex.conj_ofReal]
    rw [hterm] at hconj
    exact hconj.tsum_eq
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), DirichletCharacter.LFunction ψ⁻¹ z = g z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), DirichletCharacter.LFunction ψ⁻¹ z = g z :=
      Filter.mem_of_superset (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) (fun z hz => heq_right z hz)
    exact hev.frequently
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 isPreconnected_univ (Set.mem_univ 2) hfreq (Set.mem_univ s)

/-- Conjugate symmetry of `L'/L`: for `ψ ≠ 1` and ALL `s : ℂ`,
`deriv (LFunction ψ⁻¹) s / LFunction ψ⁻¹ s = starRingEnd ℂ (deriv (LFunction ψ) (starRingEnd ℂ s) / LFunction ψ (starRingEnd ℂ s))`. -/
theorem logDeriv_LFunction_inv_eq_conj {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) (s : ℂ) :
    deriv (DirichletCharacter.LFunction ψ⁻¹) s / DirichletCharacter.LFunction ψ⁻¹ s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s) /
        DirichletCharacter.LFunction ψ (starRingEnd ℂ s)) := by
  have hfun : DirichletCharacter.LFunction ψ⁻¹ =
      fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z)) :=
    funext (LFunction_inv_eq_conj ψ hψ)
  have hder : deriv (DirichletCharacter.LFunction ψ⁻¹) s =
      starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s)) := by
    rw [hfun]
    have hL := (DirichletCharacter.differentiable_LFunction hψ (starRingEnd ℂ s)).hasDerivAt
    have hG : HasDerivAt (fun z => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ z)))
        (starRingEnd ℂ (deriv (DirichletCharacter.LFunction ψ) (starRingEnd ℂ s))) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have h1 := hasDerivAt_iff_tendsto_slope.mp hL
      have hcont : Continuous (fun w : ℂ => starRingEnd ℂ w) := Complex.continuous_conj
      have hmap : Tendsto (fun w : ℂ => starRingEnd ℂ w) (𝓝[≠] s) (𝓝[≠] (starRingEnd ℂ s)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨(hcont.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw ((starRingEnd ℂ).injective h)
      have hcomp := (hcont.tendsto _).comp (h1.comp hmap)
      refine hcomp.congr fun w => ?_
      simp only [Function.comp_def, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
    exact hG.deriv
  rw [hder, LFunction_inv_eq_conj ψ hψ s, map_div₀]

/-- `LFunction_eq_zero` symmetry under conjugation and character inversion. -/
lemma completedLFunction_logDeriv_eq_right' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1) {s : ℂ} (hs : 0 < s.re)
    (hL_ne : DirichletCharacter.LFunction ψ s ≠ 0) :
    deriv (DirichletCharacter.completedLFunction ψ) s / DirichletCharacter.completedLFunction ψ s =
      deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s +
        deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 s]
      fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w := by
    filter_upwards [hopen.mem_nhds hs] with w hw
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hf1)
    exact ((eq_div_iff (gammaFactor_ne_zero_of_re_pos' ψ hw)).mp h1).symm
  have hd_L : DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) s :=
    DirichletCharacter.differentiable_LFunction hψ s
  have hd_g : DifferentiableAt ℂ (DirichletCharacter.gammaFactor ψ) s :=
    (differentiableOn_gammaFactor_rightHalf' ψ).differentiableAt (hopen.mem_nhds hs)
  have hg_ne := gammaFactor_ne_zero_of_re_pos' ψ hs
  change logDeriv (DirichletCharacter.completedLFunction ψ) s = _
  have hld : logDeriv (DirichletCharacter.completedLFunction ψ) s =
      logDeriv (fun w => DirichletCharacter.LFunction ψ w * DirichletCharacter.gammaFactor ψ w) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  rw [hld, logDeriv_fun_mul s hL_ne hg_ne hd_L hd_g, logDeriv_apply, logDeriv_apply]

lemma completedLFunction_neg_logDeriv_eq_one_sub' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    {w : ℂ} (hw : DirichletCharacter.completedLFunction ψ w ≠ 0) :
    -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) =
      (Real.log (f : ℝ) : ℂ) +
        deriv (DirichletCharacter.completedLFunction ψ⁻¹) (1 - w) /
          DirichletCharacter.completedLFunction ψ⁻¹ (1 - w) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  set z : ℂ := 1 - w
  have h1z : 1 - z = w := by dsimp [z]; ring
  have hfe_fun : (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) =
      fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u := by
    ext u
    simpa [mul_assoc] using hprim.completedLFunction_one_sub u
  have hlhs_ld : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      -(deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w) := by
    have hcomp := logDeriv_comp (f := DirichletCharacter.completedLFunction ψ)
      (g := fun u : ℂ => 1 - u) (x := z)
      (DirichletCharacter.differentiable_completedLFunction hψ (1 - z))
      ((differentiableAt_const 1).sub differentiableAt_id)
    have hd_sub : deriv (fun u : ℂ => (1 : ℂ) - u) z = -1 :=
      (((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).congr_deriv (zero_sub 1)).deriv
    change logDeriv (DirichletCharacter.completedLFunction ψ ∘ fun u : ℂ => 1 - u) z = _
    rw [hcomp, hd_sub, h1z, logDeriv_apply]; ring
  have hrhs_ne : (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) *
      DirichletCharacter.completedLFunction ψ⁻¹ z) ≠ 0 := by
    have hval := congrFun hfe_fun z
    rwa [← h1z, hval] at hw
  have hp1_ne : (f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, zero_mul])
  have hp2_ne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 :=
    fun h0 => hrhs_ne (by rw [h0, mul_zero])
  have hd_pow : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2))
      ((f : ℂ) ^ (z - 1 / 2) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (((hasDerivAt_id z).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hf_ne)).congr_deriv ?_
    dsimp only [id]
    have hcast : ((f : ℝ) : ℂ) = (f : ℂ) := by norm_cast
    rw [← hcast, ← Complex.ofReal_log (Nat.cast_nonneg f)]; ring
  have hd_p1 : HasDerivAt (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ)
      (((f : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber ψ) * (Real.log (f : ℝ) : ℂ)) z := by
    refine (hd_pow.mul_const (DirichletCharacter.rootNumber ψ)).congr_deriv ?_; ring
  have hld_eq : logDeriv (fun u : ℂ => DirichletCharacter.completedLFunction ψ (1 - u)) z =
      logDeriv (fun u : ℂ => ((f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) *
        DirichletCharacter.completedLFunction ψ⁻¹ u) z := by
    rw [hfe_fun]
  rw [← hlhs_ld, hld_eq,
    logDeriv_fun_mul z hp1_ne hp2_ne hd_p1.differentiableAt
      (DirichletCharacter.differentiable_completedLFunction hψinv z)]
  have h1 : logDeriv (fun u : ℂ => (f : ℂ) ^ (u - 1 / 2) * DirichletCharacter.rootNumber ψ) z =
      (Real.log (f : ℝ) : ℂ) := by
    rw [logDeriv_apply, hd_p1.deriv, mul_div_cancel_left₀ _ hp1_ne]
  rw [h1, logDeriv_apply]

lemma completedLFunction_eq_zero_iff_crit' {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (s : ℂ) :
    DirichletCharacter.completedLFunction ψ s = 0 ↔
      (s.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ s = 0) := by
  have hf1 : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  constructor
  · intro hc0
    rcases lt_or_ge 0 s.re with hs_pos | hs_np
    · have hLz : DirichletCharacter.LFunction ψ s = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1), hc0, zero_div]
      have hs_lt1 : s.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hLz
      exact ⟨hPrimLine f ψ hprim s hs_pos hs_lt1 hLz, hLz⟩
    · exfalso
      have h1s_ge1 : 1 ≤ (1 - s).re := by simp; linarith
      have h1s_pos : 0 < (1 - s).re := by linarith
      have hfe := hprim.completedLFunction_one_sub (1 - s)
      rw [show (1 : ℂ) - (1 - s) = s by ring] at hfe
      rw [hc0] at hfe
      have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
      have hcomp2 : DirichletCharacter.completedLFunction ψ 2 ≠ 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 2 (Or.inr hf1)] at hL2
        exact fun h0 => hL2 (by rw [h0, zero_div])
      have hrne : DirichletCharacter.rootNumber ψ ≠ 0 := by
        have hfe2 := hprim.completedLFunction_one_sub (-1 : ℂ)
        rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring] at hfe2
        intro hr0; rw [hr0, mul_zero, zero_mul] at hfe2; exact hcomp2 hfe2
      have hfpow_ne : (f : ℂ) ^ ((1 - s) - 1 / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => (Nat.cast_ne_zero.mpr (NeZero.ne f)) h.1
      have hinv0 : DirichletCharacter.completedLFunction ψ⁻¹ (1 - s) = 0 :=
        (mul_eq_zero.mp hfe.symm).resolve_left (mul_ne_zero hfpow_ne hrne)
      have hLinv0 : DirichletCharacter.LFunction ψ⁻¹ (1 - s) = 0 := by
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s) (Or.inr hf1),
          hinv0, zero_div]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) h1s_ge1 hLinv0
  · rintro ⟨hhalf, hLz⟩
    have hs_pos : 0 < s.re := by linarith
    have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ s (Or.inr hf1)
    rw [hLz] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right (gammaFactor_ne_zero_of_re_pos' ψ hs_pos)

/-- Uniform bound on `‖L'/L(s, χ)‖ ≤ 20` for `3 / 2 ≤ s.re`. -/
theorem norm_logDeriv_LFunction_three_halves_le {f : ℕ} [NeZero f]
    (χ : DirichletCharacter ℂ f) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 20 := by
  have hs1 : 1 < s.re := by linarith
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1] at hL
  rw [← norm_neg, ← neg_div, ← hL]
  unfold LSeries
  have hsum_norm : Summable (fun n : ℕ => ‖LSeries.term (↗χ * ↗Λ) s n‖) :=
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hsum_dom : Summable (fun n : ℕ => (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by simp; norm_num)
    refine h.norm.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hpt : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) s n‖ ≤ (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, norm_div, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hn_pos]
      have hχ1 : ‖χ n‖ ≤ 1 := χ.norm_le_one n
      have hrp : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
      calc ‖χ n‖ * Λ n / (n : ℝ) ^ s.re
          ≤ 1 * Λ n / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hχ1 ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
        _ = Λ n / (n : ℝ) ^ s.re := by rw [one_mul]
        _ ≤ Λ n / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hrp
  have hle_tsum := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hpt hsum_dom)
  have h20 : (∑' n : ℕ, (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ))) ≤ 20 := by
    have hpt2 : ∀ j : ℕ, (Λ (j + 2) : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
        16 * (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
      intro j
      have hn_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      have hk_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log ((j + 2 : ℕ) : ℝ) ≤ 4 * ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hn_pos] at h; linarith
      have h1 : (Λ (j + 2) : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
          4 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) := by
        have hsplit : ((j + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
            ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; norm_num
        rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
        have hΛ := ArithmeticFunction.vonMangoldt_le_log.trans hlog
        nlinarith [Real.rpow_pos_of_pos hn_pos (5 / 4 : ℝ)]
      have h2 : 1 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) ≤
          4 * (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
        set a : ℝ := ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        set b : ℝ := ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        have ha_pos : 0 < a := Real.rpow_pos_of_pos hk_pos _
        have hb_pos : 0 < b := Real.rpow_pos_of_pos hn_pos _
        have hab : a ≤ b := Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_succ (j + 1)) (by norm_num)
        have ha4 : a ^ 4 = ((j + 1 : ℕ) : ℝ) := by
          dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        have hb4 : b ^ 4 = ((j + 2 : ℕ) : ℝ) := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hb5 : ((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ) = b ^ 5 := by
          dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        have hdiff4 : b ^ 4 - a ^ 4 = 1 := by rw [ha4, hb4]; push_cast; ring
        have hfac : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
        have hcub : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
          have hsq1 : a ^ 2 ≤ b ^ 2 := by nlinarith
          have hsq2 : a ^ 3 ≤ b ^ 3 := by nlinarith
          nlinarith
        have h1_le : 1 ≤ 4 * b ^ 3 * (b - a) := by
          rw [← hdiff4, hfac]
          have hba : 0 ≤ b - a := sub_nonneg.mpr hab
          nlinarith
        rw [hb5, div_le_iff₀ (by positivity)]
        have hsub_eq : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp [ha_pos.ne', hb_pos.ne']
        rw [hsub_eq]
        have hmul : 4 * ((b - a) / (a * b)) * b ^ 5 = (4 * b ^ 3 * (b - a)) * (b / a) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [hmul]
        have hba1 : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
        nlinarith
      have h4eq : (4 : ℝ) / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ)) =
          4 * (1 / (((j + 2 : ℕ) : ℝ) ^ (5 / 4 : ℝ))) := by ring
      linarith
    have htele1 : HasSum (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) -
        1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ m : ℕ, ∑ j ∈ Finset.range m,
            (1 / ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
            1 - 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
          have hr : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
              (by simpa [Nat.cast_add] using tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hr
        simpa [sub_zero] using tendsto_const_nhds.sub hlim
      · intro j
        have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by positivity
        have hle : ((j + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (j + 1)) (by norm_num)
        linarith [one_div_le_one_div_of_le h1 hle]
    have htele := htele1.mul_left 16
    rw [← hsum_dom.sum_add_tsum_nat_add 2]
    have h01 : ∑ n ∈ Finset.range 2, (Λ n : ℝ) / ((n : ℝ) ^ (3 / 2 : ℝ)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, zero_add]
    have hts := ((summable_nat_add_iff 2).mpr hsum_dom).tsum_le_tsum hpt2 htele.summable
    rw [htele.tsum_eq] at hts
    linarith
  exact hle_tsum.trans h20

/-- Uniform bound on `‖ζ'/ζ(s)‖ ≤ 20` for `3 / 2 ≤ s.re`. -/
theorem norm_logDeriv_zeta_three_halves_le {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 20 := by
  have h1 := norm_logDeriv_LFunction_three_halves_le (1 : DirichletCharacter ℂ 1) hs
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  simpa [hL] using h1

private lemma log_le_rpow_quarter' {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h; linarith

private lemma tendsto_log_sq_div_sq_zero (A B : ℝ) :
    Tendsto (fun M : ℕ => (A + B * Real.log ((M : ℝ) + 3)) ^ 2 / ((M : ℝ) ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    have ha : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun M : ℕ => 1 / (M : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    simpa using (ha.mul hb).const_mul ((|A| + 4 * |B| + 4 * |B|) ^ 2)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with M hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hlog : Real.log ((M : ℝ) + 3) ≤ 8 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1' := log_le_rpow_quarter' (show 0 < (M : ℝ) + 3 by positivity)
    have hle : (M : ℝ) + 3 ≤ 16 * (M : ℝ) := by linarith
    have h16 : (16 * (M : ℝ)) ^ (1 / 4 : ℝ) = 2 * (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM_pos.le]
      have : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]
    have hr := (Real.rpow_le_rpow (by positivity) hle (by norm_num)).trans_eq h16
    linarith
  have hMq : 1 ≤ (M : ℝ) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one hM1 (by norm_num)
  have habs : |A + B * Real.log ((M : ℝ) + 3)| ≤ (|A| + 8 * |B|) * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have htri := abs_add_le A (B * Real.log ((M : ℝ) + 3))
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith))] at htri
    have hA' : |A| ≤ |A| * (M : ℝ) ^ (1 / 4 : ℝ) := le_mul_of_one_le_right (abs_nonneg A) hMq
    have hB' : |B| * Real.log ((M : ℝ) + 3) ≤ 8 * |B| * (M : ℝ) ^ (1 / 4 : ℝ) := by
      nlinarith [abs_nonneg B]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsq : (A + B * Real.log ((M : ℝ) + 3)) ^ 2 ≤
      (|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
    have h1' : (A + B * Real.log ((M : ℝ) + 3)) ^ 2 = |A + B * Real.log ((M : ℝ) + 3)| ^ 2 :=
      (sq_abs _).symm
    have h2' := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h3' : ((|A| + 8 * |B|) * (M : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
        (|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num]
      ring
    linarith
  have hden : (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2 = (1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ)) := by
    have hM2 : (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      have hsr : (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) = (M : ℝ) := by
        rw [← Real.rpow_add hM_pos]; norm_num
      nlinarith
    have hMh_ne : (M : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
    rw [hM2]; field_simp [hM_pos.ne', hMh_ne]
  calc (A + B * Real.log ((M : ℝ) + 3)) ^ 2 / (M : ℝ) ^ 2
      ≤ ((|A| + 4 * |B| + 4 * |B|) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ)) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsq (sq_nonneg _)
    _ = (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ 2) := by ring
    _ = (|A| + 4 * |B| + 4 * |B|) ^ 2 * ((1 / (M : ℝ)) * (1 / (M : ℝ) ^ (1 / 2 : ℝ))) := by rw [hden]

private lemma mem_closedBall_strip_of_crit' {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ρ ∈ closedBall ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) := by
  rw [mem_closedBall, dist_eq_norm]
  have hfl1 : (Int.floor ρ.im : ℝ) ≤ ρ.im := Int.floor_le ρ.im
  have hfl2 : ρ.im < (Int.floor ρ.im : ℝ) + 1 := Int.lt_floor_add_one ρ.im
  have him : |ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, sub_im, add_im, mul_im, hre]
    have him2 : (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (ρ.im - ((Int.floor ρ.im : ℝ) + 1 / 2))]
    norm_num at him2 ⊢; nlinarith
  nlinarith [norm_nonneg (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I))]

private lemma floor_im_mem_Icc_of_bound {M : ℕ} {T' y : ℝ}
    (hTM2 : T' ≤ (M : ℝ) + 1) (hy1 : -T' < y) (hy2 : y < T') :
    Int.floor y ∈ Finset.Icc (-(M : ℤ) - 1) (M : ℤ) := by
  rw [Finset.mem_Icc]
  constructor
  · have h1 : (-(M : ℤ) - 1 : ℤ) ≤ y := by push_cast; linarith
    exact Int.le_floor.mpr h1
  · have hlt : Int.floor y < (M : ℤ) + 1 := Int.floor_lt.mpr (by push_cast; linarith)
    lia

private lemma eventually_abs_im_lt_natCast' (S : Finset ℂ) :
    ∀ᶠ M : ℕ in atTop, ∀ ρ ∈ S, |ρ.im| < (M : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a.im|, ih] with M ha hs ρ hρ
    rcases Finset.mem_insert.mp hρ with rfl | hρs
    · exact ha
    · exact hs ρ hρs

/-- Logarithmic growth bound for `gammaFactor ψ` on `1 / 4 ≤ s.re`:
`‖(γ_ψ'/γ_ψ)(s)‖ ≤ 10 + (5 / 2) * log (3 + ‖s‖)`. -/
theorem norm_logDeriv_gammaFactor_le_log_quarter {f : ℕ} (ψ : DirichletCharacter ℂ f)
    {s : ℂ} (hs : 1 / 4 ≤ s.re) :
    ‖deriv (DirichletCharacter.gammaFactor ψ) s / DirichletCharacter.gammaFactor ψ s‖ ≤
      10 + (5 / 2 : ℝ) * Real.log (3 + ‖s‖) := by
  have hs_pos : 0 < s.re := by linarith
  rw [logDeriv_gammaFactor_eq ψ hs_pos]
  have hpi : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 3 / 5 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    linarith [log_pi_lt_11448]
  split_ifs
  · have hs2_re : 0 < (s / 2).re := by rw [div_ofNat_re]; linarith
    have hrec := Complex.digamma_apply_add_nat (not_neg_nat_of_re_pos' hs2_re) 1
    simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero] at hrec
    have hdig_eq : Complex.digamma (s / 2) = Complex.digamma (s / 2 + 1) - (s / 2)⁻¹ := by
      linear_combination -hrec
    rw [hdig_eq]
    have hre1 : 1 / 4 ≤ (s / 2 + 1).re := by simp [div_ofNat_re]; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre1
    have hns : 1 + ‖s / 2 + 1‖ ≤ 3 + ‖s‖ := by
      have h1 := norm_add_le (s / 2) (1 : ℂ)
      rw [norm_div, Complex.norm_ofNat, norm_one] at h1
      linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have hinv : ‖(s / 2)⁻¹‖ ≤ 8 := by
      rw [norm_inv, ← one_div]
      have hre_lb : (1 / 8 : ℝ) ≤ (s / 2).re := by rw [div_ofNat_re]; linarith
      have hnorm_ge : (1 / 8 : ℝ) ≤ ‖s / 2‖ := hre_lb.trans (Complex.re_le_norm _)
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hnorm_ge)]
      linarith
    have htri1 := norm_add_le (-(Real.log Real.pi : ℂ) / 2)
      ((1 / 2 : ℂ) * (Complex.digamma (s / 2 + 1) - (s / 2)⁻¹))
    have htri2 := norm_sub_le (Complex.digamma (s / 2 + 1)) ((s / 2)⁻¹)
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri1
    linarith
  · have hre : 1 / 4 ≤ ((s + 1) / 2).re := by simp; linarith
    have hd := norm_digamma_le_log_of_quarter_le_re hre
    have hns : 1 + ‖(s + 1) / 2‖ ≤ 3 + ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]
      have h1 := norm_add_le s (1 : ℂ)
      rw [norm_one] at h1
      linarith [norm_nonneg s]
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le (-(Real.log Real.pi : ℂ) / 2) ((1 / 2 : ℂ) * Complex.digamma ((s + 1) / 2))
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at htri
    linarith

private lemma completedLFunction_horizontal_bound {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {M : ℕ} (hM4 : 4 ≤ M) {σ₁ T' : ℝ} (hσ1_leM : σ₁ ≤ (M : ℝ))
    (hTM1 : (M : ℝ) ≤ T') (hTM2 : T' ≤ (M : ℝ) + 1)
    (hTM_hor : ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2) :
    ∀ (xr yr : ℝ), 1 - σ₁ ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      DirichletCharacter.completedLFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.completedLFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3100 * ((Real.log (f : ℝ) + Real.log (680 : ℝ) + 30) +
            2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  have hM4R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hT'_pos : 0 < T' := by linarith
  set B : ℝ := (Real.log (f : ℝ) + Real.log (680 : ℝ) + 30) +
      2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)
  have hlog680_nn : 0 ≤ Real.log (680 : ℝ) := Real.log_nonneg (by norm_num)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogM_nn : 0 ≤ Real.log ((M : ℝ) + 3) := Real.log_nonneg (by linarith)
  have hB_ge10 : 10 ≤ B := by dsimp [B]; linarith
  have hB_ge1 : 1 ≤ B := by linarith
  have hlogf_leB : Real.log (f : ℝ) ≤ B := by dsimp [B]; linarith
  have hright_half : ∀ (xr yr : ℝ), 1 / 2 ≤ xr → xr ≤ σ₁ → (yr = T' ∨ yr = -T') →
      ∀ (χ : DirichletCharacter ℂ f), (χ = ψ ∨ χ = ψ⁻¹) →
        DirichletCharacter.completedLFunction χ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.completedLFunction χ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.completedLFunction χ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3050 * B ^ 2 := by
    intro xr yr hxr1 hxr2 hyr χ hχ
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have hχ_ne1 : χ ≠ 1 := by rcases hχ with rfl | rfl; exact hψ; exact hψinv
    have hf1_ne : f ≠ 1 := level_ne_one_of_ne_one' χ hχ_ne1
    have hz_re_pos : 0 < z.re := by simp [z]; linarith
    have hL_ne_and_bd : DirichletCharacter.LFunction χ z ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z‖ ≤
          3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
      by_cases hxr32 : xr ≤ 3 / 2
      · rcases hχ with rfl | rfl
        · exact hTM_hor xr yr (by linarith) hxr32 hyr
        · have hyr' : -yr = T' ∨ -yr = -T' := by
            rcases hyr with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (neg_neg T')
          have h := hTM_hor xr (-yr) (by linarith) hxr32 hyr'
          have hzc : starRingEnd ℂ z = (xr : ℂ) + ((-yr : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp [z]
          refine ⟨?_, ?_⟩
          · rw [LFunction_inv_eq_conj ψ hψ z, hzc]
            intro h0; exact h.1 ((starRingEnd ℂ).injective (by simpa using h0))
          · rw [logDeriv_LFunction_inv_eq_conj ψ hψ z, hzc, norm_conj]
            exact h.2
      · have hge32 : 3 / 2 ≤ z.re := by simp [z]; linarith
        refine ⟨DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by linarith), ?_⟩
        have h20 := norm_logDeriv_LFunction_three_halves_le χ hge32
        have hlog_ge : 1 ≤ Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) := by
          have h680 : Real.exp 1 ≤ 680 * ((M : ℝ) + 3) := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) h680
          rw [Real.log_exp] at this; linarith
        have hsq_ge : 1 ≤ (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
          simpa using pow_le_pow_left₀ zero_le_one hlog_ge 2
        linarith
    have hcomp_ne : DirichletCharacter.completedLFunction χ z ≠ 0 := by
      intro h0
      have h1 := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hf1_ne)
      rw [h0, zero_div] at h1
      exact hL_ne_and_bd.1 h1
    refine ⟨hcomp_ne, ?_⟩
    rw [completedLFunction_logDeriv_eq_right' χ hχ_ne1 hz_re_pos hL_ne_and_bd.1]
    have hg_bd := norm_logDeriv_gammaFactor_le_log χ (s := z) (by simp [z]; linarith)
    have hnz : 2 + ‖z‖ ≤ 2 * ((M : ℝ) + 3) ^ 2 := by
      have hz_le : ‖z‖ ≤ xr + |yr| := by
        have := norm_add_le (xr : ℂ) ((yr : ℂ) * I)
        simpa [z, Complex.norm_real, abs_of_pos (show 0 < xr by linarith)] using this
      have hy_le : |yr| ≤ (M : ℝ) + 1 := by
        rcases hyr with rfl | rfl
        · rw [abs_of_pos hT'_pos]; exact hTM2
        · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM2
      nlinarith
    have hlog_z : Real.log (2 + ‖z‖) ≤ Real.log 2 + 2 * Real.log ((M : ℝ) + 3) := by
      calc Real.log (2 + ‖z‖)
          ≤ Real.log (2 * ((M : ℝ) + 3) ^ 2) := Real.log_le_log (by positivity) hnz
        _ = Real.log 2 + Real.log (((M : ℝ) + 3) ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + 2 * Real.log ((M : ℝ) + 3) := by rw [Real.log_pow]; push_cast; ring
    have hlog_680 : Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3)) ≤ B := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      dsimp [B]; linarith
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction χ) z / DirichletCharacter.LFunction χ z)
      (deriv (DirichletCharacter.gammaFactor χ) z / DirichletCharacter.gammaFactor χ z)
    have hsq1 : (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hlogf_nn (Real.log_nonneg (by linarith))) hlog_680 2
    have hB_le_sq : B ≤ B ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hB_ge1 (by linarith : 0 ≤ B)
    have hg_lin : 6 + (5 / 2 : ℝ) * Real.log (2 + ‖z‖) ≤ 50 * B ^ 2 := by
      have h1 : 6 + (5 / 2 : ℝ) * Real.log (2 + ‖z‖) ≤ 6 + (5 / 2 : ℝ) * (Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) := by
        linarith
      have h2 : 6 + (5 / 2 : ℝ) * (Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ≤ 5 * B := by
        dsimp [B]; linarith
      linarith
    linarith [hL_ne_and_bd.2]
  intro xr yr hxr1 hxr2 hyr
  rcases le_or_gt (1 / 2 : ℝ) xr with hge | hlt
  · have h := hright_half xr yr hge hxr2 hyr ψ (Or.inl rfl)
    have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
    exact ⟨h.1, by linarith [h.2]⟩
  · have h1x1 : 1 / 2 ≤ 1 - xr := by linarith
    have h1x2 : 1 - xr ≤ σ₁ := by linarith
    have hyr' : -yr = T' ∨ -yr = -T' := by
      rcases hyr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg T')
    have h := hright_half (1 - xr) (-yr) h1x1 h1x2 hyr' ψ⁻¹ (Or.inr rfl)
    set z : ℂ := (xr : ℂ) + (yr : ℂ) * I
    have h1z : 1 - z = ((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [z]
    have hcomp_ne : DirichletCharacter.completedLFunction ψ z ≠ 0 := by
      intro h0
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine z).mp h0).1
      simp [z] at this; linarith
    refine ⟨hcomp_ne, ?_⟩
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hcomp_ne
    rw [h1z] at hfe
    rw [← norm_neg, hfe]
    have htri := norm_add_le (Real.log (f : ℝ) : ℂ)
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) (((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ (((1 - xr : ℝ) : ℂ) + ((-yr : ℝ) : ℂ) * I))
    rw [Complex.norm_real, Real.norm_of_nonneg hlogf_nn] at htri
    have hB_le_sq : B ≤ B ^ 2 := by
      simpa [sq] using mul_le_mul_of_nonneg_left hB_ge1 (by linarith : 0 ≤ B)
    linarith [h.2]

private lemma completedLFunction_two_pole_vertical_right {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hψ : ψ ≠ 1)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hR1 : R ≤ σ₁ - a₁) (hR2' : R ≤ σ₁ - a₂) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / (((σ₁ : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hpt : ∀ y ∈ Set.uIcc (-T') T',
      ‖(-(deriv (DirichletCharacter.completedLFunction ψ) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((σ₁ : ℂ) + (y : ℂ) * I))) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₁) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - s₂))‖ ≤
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2)) := by
    intro y _
    set w : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
    have hR_pos : 0 < R := by linarith
    have hw1 : w - s₁ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₁] at this; linarith
    have hw2 : w - s₂ ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [w, s₂] at this; linarith
    have hL_ne : DirichletCharacter.LFunction ψ w ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [w]; linarith)
    have hcomp_bd : ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)‖ ≤
        26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|) := by
      rw [norm_neg, completedLFunction_logDeriv_eq_right' ψ hψ (by simp [w]; linarith) hL_ne]
      have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := w) (by simp [w]; linarith)
      have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := w) (by simp [w]; linarith)
      have hnw : 2 + ‖w‖ ≤ (2 + σ₁) * (2 + R + |y|) := by
        have := norm_add_le (σ₁ : ℂ) ((y : ℂ) * I)
        have hw' : ‖w‖ ≤ σ₁ + |y| := by
          simpa [w, Complex.norm_real, abs_of_pos (show 0 < σ₁ by linarith)] using this
        nlinarith [abs_nonneg y]
      have hlogw : Real.log (2 + ‖w‖) ≤ Real.log (2 + σ₁) + Real.log (2 + R + |y|) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) hnw
      have htri := norm_add_le
        (deriv (DirichletCharacter.LFunction ψ) w / DirichletCharacter.LFunction ψ w)
        (deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w)
      linarith
    have hK_bd : ‖1 / (w - s₁) - 1 / (w - s₂)‖ ≤ |a₁ - a₂| / (R ^ 2 + (y - t) ^ 2) := by
      have hK_eq : 1 / (w - s₁) - 1 / (w - s₂) = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by
        field_simp [hw1, hw2]; ring
      rw [hK_eq, norm_div, norm_mul]
      have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
        have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
        rw [heq, Complex.norm_real, Real.norm_eq_abs]
      have hd1 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₁]; nlinarith
      have hd2 : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₂‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, s₂]; nlinarith
      have hprod : R ^ 2 + (y - t) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
        have hsq : (R ^ 2 + (y - t) ^ 2) ^ 2 ≤ (‖w - s₁‖ * ‖w - s₂‖) ^ 2 := by
          rw [mul_pow, sq]; exact mul_le_mul hd1 hd2 (by positivity) (by positivity)
        exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [hnum]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    rw [norm_mul]
    have hlog_s1_nn : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
    have hlog_y_nn : 0 ≤ Real.log (2 + R + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
    calc ‖-(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)‖ * ‖1 / (w - s₁) - 1 / (w - s₂)‖
        ≤ (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) *
          (|a₁ - a₂| / (R ^ 2 + (y - t) ^ 2)) :=
          mul_le_mul hcomp_bd hK_bd (norm_nonneg _) (by positivity)
      _ = |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
          (R ^ 2 + (y - t) ^ 2)) := by ring
  have hcont_dom : Continuous (fun y : ℝ =>
      |a₁ - a₂| * ((26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |y|)) /
        (R ^ 2 + (y - t) ^ 2))) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul
      ((continuous_const.add continuous_abs).log fun y => show 2 + R + |y| ≠ 0 by linarith [abs_nonneg y]))).div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun y => show R ^ 2 + (y - t) ^ 2 ≠ 0 by positivity))
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -T' ≤ T')
    (Eventually.of_forall fun y hy => hpt y (Set.Ioc_subset_Icc_self hy |> fun h => by rwa [Set.uIcc_of_le (by linarith)]))
    (hcont_dom.intervalIntegrable (-T') T')
  rw [intervalIntegral.integral_const_mul] at hint_bd
  have hlog_s1_nn' : 0 ≤ Real.log (2 + σ₁) := Real.log_nonneg (by linarith)
  have hlog_bd := integral_log_div_sq_le (A := 26 + (5 / 2 : ℝ) * Real.log (2 + σ₁)) (B := 5 / 2)
    (by positivity) (by norm_num) hR2 t T' hT'
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_mul, hnorm_fac]
  calc (1 / (2 * Real.pi)) * ‖∫ y : ℝ in -T'..T', _‖
      ≤ (1 / (2 * Real.pi)) * (|a₁ - a₂| * (((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)))) :=
        mul_le_mul_of_nonneg_left
          (hint_bd.trans (mul_le_mul_of_nonneg_left hlog_bd (abs_nonneg _)))
          (by positivity)
    _ = (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := by ring

private lemma continuous_one_div_vertical_sub (a : ℝ) (c : ℂ) (h : a ≠ c.re) :
    Continuous (fun y : ℝ => (1 : ℂ) / (((a : ℂ) + (y : ℂ) * I) - c)) := by
  have hline : Continuous (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c) := by fun_prop
  have hne : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I) - c ≠ 0 := fun y h0 =>
    h (by have := congrArg Complex.re h0; simp at this; linarith)
  simp only [one_div]
  exact continuous_iff_continuousAt.mpr fun y =>
    ContinuousAt.comp (g := Inv.inv) (f := fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) - c)
      (continuousAt_inv₀ (hne y)) (hline.continuousAt (x := y))

private lemma analyticAt_one_div_sub (a b : ℂ) (h : b ≠ a) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) b := by
  have hopen : IsOpen {w : ℂ | w ≠ a} := isOpen_ne
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => (1 : ℂ) / (w - a)) {w : ℂ | w ≠ a} :=
    fun w hw => ((differentiableAt_const (1 : ℂ)).fun_div (differentiableAt_id.sub_const a)
      (sub_ne_zero.mpr hw)).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds h)

private lemma completedLFunction_two_pole_vertical_left {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ t σ₁ R T' : ℝ} (hσ1_ge3 : 3 ≤ σ₁) (hR2 : 2 ≤ R)
    (hL1 : R ≤ σ₁ + a₁ - 1) (hL2 : R ≤ σ₁ + a₂ - 1) (hT' : 0 ≤ T') :
    ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T',
      (-(deriv (DirichletCharacter.completedLFunction ψ) (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))) *
        (1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₁ : ℂ) + (t : ℂ) * I)) -
         1 / ((((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) - ((a₂ : ℂ) + (t : ℂ) * I)))‖ ≤
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₂ : ℂ) + (t : ℂ) * I))) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - ((a₁ : ℂ) + (t : ℂ) * I))))‖ +
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  have hf1_ne : f ≠ 1 := level_ne_one_of_ne_one' ψ hψ
  have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast NeZero.one_le
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg hf1
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  have hchg : ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) := by
    simpa [neg_neg] using (intervalIntegral.integral_comp_neg (a := -T') (b := T')
      (fun y : ℝ => G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))).symm
  have hfe_pt : ∀ y : ℝ, G (((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      (Real.log (f : ℝ) : ℂ) *
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))) +
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) := by
    intro y
    set w : ℂ := ((1 - σ₁ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I
    have h1w : 1 - w = (σ₁ : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [w]
    have hw_eq : w = 1 - ((σ₁ : ℂ) + (y : ℂ) * I) := by rw [← h1w]; ring
    have hw_ne0 : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
      intro h0
      have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
      simp [w] at this; linarith
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hw_ne0
    rw [h1w] at hfe
    have hK_flip : K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)) =
        1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
      dsimp [K]
      have h1 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by ring
      have h2 : 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) := by ring
      rw [h1, h2, div_neg, div_neg]; ring
    dsimp [G]
    rw [hfe, hw_eq, add_mul]
    conv_lhs => arg 1; rw [hK_flip]
  have hcont1 : Continuous (fun y : ℝ => (Real.log (f : ℝ) : ℂ) *
      (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))) :=
    continuous_const.mul
      ((continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
       (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith)))
  have hcont2 : Continuous (fun y : ℝ =>
      (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
        K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) := by
    refine Continuous.mul ?_ ?_
    · refine continuous_iff_continuousAt.mpr fun y => ?_
      set z : ℂ := (σ₁ : ℂ) + (y : ℂ) * I
      have han : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ⁻¹) z :=
        (DirichletCharacter.differentiable_completedLFunction hψinv).differentiableOn.analyticOnNhd
          isOpen_univ z (Set.mem_univ z)
      have hne : DirichletCharacter.completedLFunction ψ⁻¹ z ≠ 0 := by
        intro h0
        have hL0 : DirichletCharacter.LFunction ψ⁻¹ z = 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ⁻¹ z (Or.inr hf1_ne), h0, zero_div]
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [z]; linarith) hL0
      have hline_cont : ContinuousAt (fun y : ℝ => (σ₁ : ℂ) + (y : ℂ) * I) y :=
        ((continuous_const (y := (σ₁ : ℂ))).add
          (Complex.continuous_ofReal.mul (continuous_const (y := Complex.I)))).continuousAt
      exact ContinuousAt.comp
        (g := fun w : ℂ => deriv (DirichletCharacter.completedLFunction ψ⁻¹) w /
          DirichletCharacter.completedLFunction ψ⁻¹ w)
        (han.deriv.differentiableAt.fun_div han.differentiableAt hne).continuousAt hline_cont
    · have hK_eq_fun : (fun y : ℝ => K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
          fun y : ℝ => 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) -
            1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) := by
        ext y; dsimp [K]
        rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
          show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
          div_neg, div_neg]; ring
      rw [hK_eq_fun]
      exact (continuous_one_div_vertical_sub σ₁ (1 - s₂) (by simp [s₂]; linarith)).sub
        (continuous_one_div_vertical_sub σ₁ (1 - s₁) (by simp [s₁]; linarith))
  change ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ _
  rw [hchg]
  simp_rw [hfe_pt]
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable (μ := volume) (-T') T')
      (hcont2.intervalIntegrable (μ := volume) (-T') T'),
    intervalIntegral.integral_const_mul, mul_add]
  have htri := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))))
    ((1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I)))
  have hnorm_fac : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hp1 : ‖(1 / (2 * (Real.pi : ℂ))) * ((Real.log (f : ℝ) : ℂ) *
      ∫ y : ℝ in -T'..T',
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁))))‖ =
      (Real.log (f : ℝ) / (2 * Real.pi)) *
        ‖∫ y : ℝ in -T'..T',
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖ := by
    rw [norm_mul, norm_mul, hnorm_fac, Complex.norm_real, Real.norm_of_nonneg hlogf_nn]; ring
  -- Reuse `completedLFunction_two_pole_vertical_right` on `ψ⁻¹` with `a₁' = 1 - a₁`, `a₂' = 1 - a₂`, `t' = -t`!
  have hp2 : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))‖ ≤
      (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R)) := by
    have hflip_int : (∫ y : ℝ in -T'..T',
        (deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I)) *
          K (1 - ((σ₁ : ℂ) + (y : ℂ) * I))) =
        ∫ y : ℝ in -T'..T',
          (-(deriv (DirichletCharacter.completedLFunction ψ⁻¹) ((σ₁ : ℂ) + (y : ℂ) * I) /
            DirichletCharacter.completedLFunction ψ⁻¹ ((σ₁ : ℂ) + (y : ℂ) * I))) *
          (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) -
           1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      have h1 : 1 - s₁ = ((1 - a₁ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₁]
      have h2 : 1 - s₂ = ((1 - a₂ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [s₂]
      dsimp [K]
      rw [show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₁ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)) by ring,
        show 1 - ((σ₁ : ℂ) + (y : ℂ) * I) - s₂ = -(((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) by ring,
        h1, h2, div_neg, div_neg]
      ring
    rw [hflip_int]
    have hbd := completedLFunction_two_pole_vertical_right ψ⁻¹ hψinv (a₁ := 1 - a₁) (a₂ := 1 - a₂) (t := -t)
      hσ1_ge3 hR2 (by linarith) (by linarith) hT'
    have habs_a : |(1 - a₁) - (1 - a₂)| = |a₁ - a₂| := by
      rw [show (1 - a₁) - (1 - a₂) = -(a₁ - a₂) by ring, abs_neg]
    rw [habs_a, abs_neg] at hbd
    exact hbd
  exact htri.trans (add_le_add (le_of_eq hp1) hp2)

private lemma tendsto_two_pole_vert_zero (dA A0 t : ℝ) (hdA : 0 ≤ dA) (hA0_ge1 : 1 ≤ A0) :
    Tendsto (fun n : ℕ =>
      (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ =>
      (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ))) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hr).const_mul _
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hlog1 : Real.log (2 + (A0 + ((n : ℝ) + 2))) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + (A0 + ((n : ℝ) + 2)) by positivity)
    have h2 : 2 + (A0 + ((n : ℝ) + 2)) ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog2 : Real.log (2 + ((n : ℝ) + 2) + |t|) ≤ 4 * ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) := by
    have h1 := log_le_rpow_quarter' (show 0 < 2 + ((n : ℝ) + 2) + |t| by positivity)
    have h2 : 2 + ((n : ℝ) + 2) + |t| ≤ (1 + |t| + A0) * ((n : ℝ) + 2) := by
      nlinarith [abs_nonneg t]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by norm_num))
  have hlog3 : Real.log ((n : ℝ) + 2) ≤ 4 * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    log_le_rpow_quarter' (by positivity)
  have hmul_rp : ((1 + |t| + A0) * ((n : ℝ) + 2)) ^ (1 / 4 : ℝ) =
      (1 + |t| + A0) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) :=
    Real.mul_rpow (by linarith [abs_nonneg t]) (by positivity)
  have hge1 : 1 ≤ ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2) (by norm_num)
  have hge1_c : 1 ≤ (1 + |t| + A0) ^ (1 / 4 : ℝ) := by
    simpa using Real.rpow_le_rpow zero_le_one (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 1 + |t| + A0) (by norm_num)
  have hbr_nn : 0 ≤ 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 + (A0 + ((n : ℝ) + 2)))
    have := Real.log_nonneg (by linarith [abs_nonneg t] : (1 : ℝ) ≤ 2 + ((n : ℝ) + 2) + |t|)
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hbr_le : 26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
      (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)) ≤
      (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    rw [hmul_rp] at hlog1 hlog2
    nlinarith
  have hpow_div : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2) = 1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hsplit : (n : ℝ) + 2 = ((n : ℝ) + 2) ^ (1 / 4 : ℝ) * ((n : ℝ) + 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp]; norm_num
    have hne1 : ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    have hne2 : ((n : ℝ) + 2) ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    conv_lhs => rhs; rw [hsplit]
    field_simp [hne1, hne2]
  calc (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n : ℝ) + 2) + |t|) + (5 / 2 : ℝ) * (2 + Real.log ((n : ℝ) + 2)))
      ≤ (dA / Real.pi) * ((Real.pi + 32) / ((n : ℝ) + 2)) *
        ((31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (((n : ℝ) + 2) ^ (1 / 4 : ℝ) / ((n : ℝ) + 2)) := by ring
    _ = (dA / Real.pi) * (Real.pi + 32) *
        (31 + 30 * (1 + |t| + A0) ^ (1 / 4 : ℝ)) * (1 / ((n : ℝ) + 2) ^ (3 / 4 : ℝ)) := by rw [hpow_div]

/-- **Master Two-Pole Partial-Fraction Limit for Primitive `completedLFunction ψ`**:
for any primitive `ψ ≠ 1` modulo `f` under `PrimitiveDirichletLZerosOnLine`, any `a₁ ≠ a₂` off the
critical line (`a₁ ≠ 1/2`, `a₂ ≠ 1/2`), any real `t`, any finite set `S` of critical zeros of
`L(·, ψ)`, and any `ε > 0`, there is a finite superset `S_zeros ⊇ S` of critical zeros of
`L(·, ψ)` such that
`‖(Λ_ψ'/Λ_ψ)(a₁ + t*I) - (Λ_ψ'/Λ_ψ)(a₂ + t*I) - ∑ ρ ∈ S_zeros, m_ρ * (1/(s₁ - ρ) - 1/(s₂ - ρ))‖ ≤ ε`. -/
theorem two_pole_residue_limit_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {a₁ a₂ : ℝ} (ha1 : a₁ ≠ 1 / 2) (ha2 : a₂ ≠ 1 / 2) (ha12 : a₁ ≠ a₂) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S_zeros : Finset ℂ, S ⊆ S_zeros ∧
      (∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖(deriv (DirichletCharacter.completedLFunction ψ) ((a₁ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₁ : ℂ) + (t : ℂ) * I)) -
       (deriv (DirichletCharacter.completedLFunction ψ) ((a₂ : ℂ) + (t : ℂ) * I) /
          DirichletCharacter.completedLFunction ψ ((a₂ : ℂ) + (t : ℂ) * I)) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (((a₁ : ℂ) + (t : ℂ) * I) - ρ) - 1 / (((a₂ : ℂ) + (t : ℂ) * I) - ρ))‖ ≤ ε := by
  classical
  set s₁ : ℂ := (a₁ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := (a₂ : ℂ) + (t : ℂ) * I
  have hs12_ne : s₁ ≠ s₂ := fun h => ha12 (by have := congrArg Complex.re h; simpa [s₁, s₂] using this)
  have hs1_ne0 : DirichletCharacter.completedLFunction ψ s₁ ≠ 0 := fun h0 =>
    ha1 (by simpa [s₁] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₁).mp h0).1)
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 =>
    ha2 (by simpa [s₂] using ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1)
  -- Step 1: pick a large `σ₁ = max |a₁| |a₂| + 1 + R` so that `2 * vert_single(R) ≤ ε / 2`!
  set A0 : ℝ := max |a₁| |a₂| + 1
  have hA0_ge1 : 1 ≤ A0 := by dsimp [A0]; linarith [le_max_left |a₁| |a₂|, abs_nonneg a₁]
  have hvert_tend := tendsto_two_pole_vert_zero |a₁ - a₂| A0 t (abs_nonneg _) hA0_ge1
  obtain ⟨n₀, hn₀⟩ := (hvert_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))).exists
  set R : ℝ := (n₀ : ℝ) + 2
  set σ₁ : ℝ := A0 + R
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hσ1_ge3 : 3 ≤ σ₁ := by dsimp [σ₁]; linarith
  have hR1 : R ≤ σ₁ - a₁ := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, le_abs_self a₁]
  have hR2' : R ≤ σ₁ - a₂ := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, le_abs_self a₂]
  have hL1 : R ≤ σ₁ + a₁ - 1 := by dsimp [σ₁, A0]; linarith [le_max_left |a₁| |a₂|, neg_abs_le a₁]
  have hL2 : R ≤ σ₁ + a₂ - 1 := by dsimp [σ₁, A0]; linarith [le_max_right |a₁| |a₂|, neg_abs_le a₂]
  -- Step 2: pick a large height `M` (and good `T' ∈ [M, M+1]`) so `errLogf M + errHor M ≤ ε / 2` and `S` lies inside `(-T', T')`!
  have hLine : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2 :=
    fun s hs0 hs1 hz => hPrimLine f ψ hprim s hs0 hs1 hz
  have hgood : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 :=
    fun M hM => exists_good_shift_height_LFunction ψ hψ hLine (by exact_mod_cast hM)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hgood M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM; exact (Classical.choose_spec (hgood M hM)).1; exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  let errLogf : ℕ → ℝ := fun M =>
    (Real.log (f : ℝ) / (2 * Real.pi)) *
      ‖∫ y : ℝ in -(Tseq M)..(Tseq M),
        (1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₂)) - 1 / (((σ₁ : ℂ) + (y : ℂ) * I) - (1 - s₁)))‖
  have herrLogf_tend : Tendsto errLogf atTop (𝓝 0) := by
    have h1s1 : (1 - s₁).re < σ₁ := by simp [s₁]; linarith
    have h1s2 : (1 - s₂).re < σ₁ := by simp [s₂]; linarith
    have ht := ((tendsto_vertical_two_pole_zero (1 - s₂) (1 - s₁) h1s2 h1s1).comp hTseq_top).norm
    simpa [errLogf, Function.comp_def] using ht.const_mul (Real.log (f : ℝ) / (2 * Real.pi))
  let C_hor : ℝ := (2 * σ₁ - 1) * |a₁ - a₂| / Real.pi
  let A_hor : ℝ := Real.log (f : ℝ) + Real.log (680 : ℝ) + 30
  let errHor : ℕ → ℝ := fun M =>
    C_hor * 12400 * ((A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 / ((M : ℝ) ^ 2))
  have herrHor_tend : Tendsto errHor atTop (𝓝 0) := by
    have h := tendsto_log_sq_div_sq_zero (A_hor + 2 * Real.log 2) 2
    simpa [errHor] using h.const_mul (C_hor * 12400)
  have herr_sum_tend : Tendsto (fun M => errLogf M + errHor M) atTop (𝓝 0) := by
    simpa [add_zero] using herrLogf_tend.add herrHor_tend
  let M0 : ℕ := max 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
  have hev_M : ∀ᶠ M : ℕ in atTop,
      M0 ≤ M ∧ (∀ ρ ∈ S, |ρ.im| < (M : ℝ)) ∧ errLogf M + errHor M < ε / 2 :=
    (Filter.eventually_ge_atTop M0).and
      ((eventually_abs_im_lt_natCast' S).and
        (herr_sum_tend.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))))
  obtain ⟨M, hM, hS_M, herr_M⟩ := hev_M.exists
  have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 2 ≤ M := by lia
  have hM_ge_t : 2 * |t| + 2 ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hM_ge_s1 : σ₁ ≤ (M : ℝ) := by
    have h1 : (M0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h2 : σ₁ ≤ (Nat.ceil σ₁ : ℝ) := Nat.le_ceil σ₁
    have h3 : 2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3 : ℝ) ≤ (M0 : ℝ) := by
      exact_mod_cast le_max_right 4 (2 * (Nat.ceil |t| + Nat.ceil σ₁ + 3))
    linarith
  have hspec : (M : ℝ) ≤ Tseq M ∧ Tseq M ≤ (M : ℝ) + 1 ∧
      ∀ (xr yr : ℝ), 1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = Tseq M ∨ yr = -Tseq M) →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
              DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
            3000 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    dsimp [Tseq]; simp only [hM2, ↓reduceDIte]; exact Classical.choose_spec (hgood M hM2)
  rcases hspec with ⟨hTM1, hTM2, hTM_hor⟩
  set T' : ℝ := Tseq M
  have hT'_pos : 0 < T' := by linarith [abs_nonneg t]
  have hhor_comp := completedLFunction_horizontal_bound ψ hprim hψ hPrimLine hM4 hM_ge_s1 hTM1 hTM2 hTM_hor
  -- Step 3: build `S_zeros` inside `(1 - σ₁, σ₁) × (-T', T')` and apply rectangle residue theorem!
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := by
    intro n ρ hb hz
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => 1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (1 - σ₁ < ρ.re ∧ ρ.re < σ₁ ∧ -T' < ρ.im ∧ ρ.im < T' ∧
        DirichletCharacter.completedLFunction ψ ρ = 0) := by
    intro ρ
    simp only [S_zeros, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rcases h with ⟨_, _, him1, him2, hc0⟩
    rcases (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp hc0 with ⟨hhalf, hLz⟩
    exact Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, floor_im_mem_Icc_of_bound hTM2 him1 him2,
      hZ_strip_mem (Int.floor ρ.im) ρ (mem_closedBall_strip_of_crit' hhalf) hLz⟩
  have hS_sub : S ⊆ S_zeros := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hhalf, hLz⟩
    have him := abs_lt.mp (lt_of_lt_of_le (hS_M ρ hρ) hTM1)
    have hc0 := (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mpr ⟨hhalf, hLz⟩
    exact (hS_iff ρ).mpr ⟨by linarith, by linarith, him.1, him.2, hc0⟩
  have hS_zeros_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 :=
    fun ρ hρ => (completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp ((hS_iff ρ).mp hρ).2.2.2.2
  refine ⟨S_zeros, hS_sub, hS_zeros_crit, ?_⟩
  have hs1_not_Z : s₁ ∉ S_zeros := fun h => hs1_ne0 ((hS_iff s₁).mp h).2.2.2.2
  have hs2_not_Z : s₂ ∉ S_zeros := fun h => hs2_ne0 ((hS_iff s₂).mp h).2.2.2.2
  let S_all : Finset ℂ := insert s₁ (insert s₂ S_zeros)
  let K : ℂ → ℂ := fun w => 1 / (w - s₁) - 1 / (w - s₂)
  let G : ℂ → ℂ := fun w =>
    (-(deriv (DirichletCharacter.completedLFunction ψ) w /
        DirichletCharacter.completedLFunction ψ w)) * K w
  let res : ℂ → ℂ := fun p =>
    if p = s₁ then -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁)
    else if p = s₂ then deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * K p)
  have hrect_ne : ∀ w ∈ (Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ),
      DirichletCharacter.completedLFunction ψ w ≠ 0 ∧ w ≠ s₁ ∧ w ≠ s₂ := by
    rintro w ⟨hwR, hwS⟩
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hwR
    rcases hwR with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hw1 : w ≠ s₁ := fun h => hwS (by rw [h]; exact Finset.mem_insert_self _ _)
    have hw2 : w ≠ s₂ := fun h => hwS (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    refine ⟨?_, hw1, hw2⟩
    intro h0
    have hcrit := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine w).mp h0).1
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hne := (hhor_comp w.re (-T') hx1 hx2 (Or.inr rfl)).1
      have hw_eq : ((w.re : ℂ) + ((-T' : ℝ) : ℂ) * I) = w := by apply Complex.ext <;> simp [← hyeq1]
      rw [hw_eq] at hne; exact hne h0
    · rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
      · have hne := (hhor_comp w.re T' hx1 hx2 (Or.inl rfl)).1
        have hw_eq : ((w.re : ℂ) + (T' : ℂ) * I) = w := by apply Complex.ext <;> simp [hyeq2]
        rw [hw_eq] at hne; exact hne h0
      · have hmemZ : w ∈ S_zeros := (hS_iff w).mpr ⟨by linarith, by linarith, hylt1, hylt2, h0⟩
        exact hwS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemZ))
  have hG_diff : DifferentiableOn ℂ G
      ((Set.Icc (1 - σ₁) σ₁ ×ℂ Set.Icc (-T') T') \ (S_all : Set ℂ)) := by
    intro w hw
    rcases hrect_ne w hw with ⟨hne0, hw1, hw2⟩
    have hanC : AnalyticAt ℂ (DirichletCharacter.completedLFunction ψ) w :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ w (Set.mem_univ w)
    have hdK : DifferentiableAt ℂ K w :=
      ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₁) (sub_ne_zero.mpr hw1)).sub
        ((differentiableAt_const 1).fun_div (differentiableAt_id.sub_const s₂) (sub_ne_zero.mpr hw2))
    exact (((hanC.deriv.differentiableAt.fun_div hanC.differentiableAt hne0).fun_neg).fun_mul hdK).differentiableWithinAt
  have hpoles : ∀ p ∈ S_all, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ w in 𝓝[≠] p, G w = res p / (w - p) + g w := by
    intro p hp
    have hanC : AnalyticOnNhd ℂ (DirichletCharacter.completedLFunction ψ) Set.univ :=
      (DirichletCharacter.differentiable_completedLFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
    by_cases hp1 : p = s₁
    · subst hp1
      let F : ℂ → ℂ := fun w => -(deriv (DirichletCharacter.completedLFunction ψ) w /
          DirichletCharacter.completedLFunction ψ w)
      have hF : AnalyticAt ℂ F s₁ :=
        ((hanC s₁ (Set.mem_univ _)).deriv.div (hanC s₁ (Set.mem_univ _)) hs1_ne0).neg
      have h2 : AnalyticAt ℂ (fun w => -(1 / (w - s₂))) s₁ :=
        (analyticAt_one_div_sub s₂ s₁ hs12_ne).neg
      refine ⟨fun w => dslope F s₁ w + F w * (-(1 / (w - s₂))),
        (hF.dslope s₁).add (hF.mul h2), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hne : w - s₁ ≠ 0 := sub_ne_zero.mpr hw
      have hds : F w = F s₁ + (w - s₁) * dslope F s₁ w := by
        have := sub_smul_dslope F s₁ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
      have hG_split : G w = F w / (w - s₁) + F w * (-(1 / (w - s₂))) := by
        dsimp [G, K, F]; ring
      rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
      simp only [res, ↓reduceIte, F]; ring
    · by_cases hp2 : p = s₂
      · subst hp2
        let F : ℂ → ℂ := fun w => deriv (DirichletCharacter.completedLFunction ψ) w /
            DirichletCharacter.completedLFunction ψ w
        have hF : AnalyticAt ℂ F s₂ :=
          (hanC s₂ (Set.mem_univ _)).deriv.div (hanC s₂ (Set.mem_univ _)) hs2_ne0
        have h1 : AnalyticAt ℂ (fun w => 1 / (w - s₁)) s₂ :=
          analyticAt_one_div_sub s₁ s₂ hs12_ne.symm
        refine ⟨fun w => dslope F s₂ w + (-F w) * (1 / (w - s₁)),
          (hF.dslope s₂).add (hF.neg.mul h1), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w - s₂ ≠ 0 := sub_ne_zero.mpr hw
        have hds : F w = F s₂ + (w - s₂) * dslope F s₂ w := by
          have := sub_smul_dslope F s₂ w; simpa [smul_eq_mul] using eq_add_of_sub_eq' this.symm
        have hG_split : G w = F w / (w - s₂) + (-F w) * (1 / (w - s₁)) := by
          dsimp [G, K, F]; ring
        rw [hG_split, hds, add_div, mul_div_cancel_left₀ _ hne]
        simp only [res, hp1, ↓reduceIte, F]; ring
      · have hpZ : p ∈ S_zeros := by
          rcases Finset.mem_insert.mp hp with h | h
          · exact (hp1 h).elim
          · rcases Finset.mem_insert.mp h with h | h
            · exact (hp2 h).elim
            · exact h
        have hp_crit := (hS_zeros_crit p hpZ).1
        have hp_re : 0 < p.re := by linarith
        have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 0 < z.re} :=
          (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd hopen
        have hanG : AnalyticOnNhd ℂ (DirichletCharacter.gammaFactor ψ) {z : ℂ | 0 < z.re} :=
          (differentiableOn_gammaFactor_rightHalf' ψ).analyticOnNhd hopen
        have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := by
          intro hev
          have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_halfSpace_re_gt 0).isPreconnected hp_re hev (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
          have hlow := quarter_le_norm_LFunction_two_add_im ψ 0
          simp only [ofReal_zero, zero_mul, add_zero] at hlow
          rw [hzero2, Pi.zero_apply, norm_zero] at hlow; linarith
        obtain ⟨g₀, hg₀, hldL⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p hp_re) hnot_zero
        have hg_an : AnalyticAt ℂ
            (fun z => deriv (DirichletCharacter.gammaFactor ψ) z / DirichletCharacter.gammaFactor ψ z) p :=
          (hanG p hp_re).deriv.div (hanG p hp_re) (gammaFactor_ne_zero_of_re_pos' ψ hp_re)
        have hldC : ∀ᶠ w in 𝓝[≠] p,
            deriv (DirichletCharacter.completedLFunction ψ) w / DirichletCharacter.completedLFunction ψ w =
              ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℕ) : ℂ) / (w - p) +
              (g₀ w + deriv (DirichletCharacter.gammaFactor ψ) w / DirichletCharacter.gammaFactor ψ w) := by
          filter_upwards [hldL, nhdsWithin_le_nhds (hopen.mem_nhds hp_re)] with w hw hw_pos
          rw [completedLFunction_logDeriv_eq_right' ψ hψ hw_pos hw.1, hw.2, add_assoc]
        have hanK : AnalyticAt ℂ K p :=
          (analyticAt_one_div_sub s₁ p hp1).sub (analyticAt_one_div_sub s₂ p hp2)
        obtain ⟨g_p, hg_p, hev_p⟩ := neg_mul_eq_residue_div_add_analytic (hg₀.add hg_an) hanK hldC
        refine ⟨g_p, hg_p, ?_⟩
        filter_upwards [hev_p] with w hw
        simp only [res, hp1, hp2, ↓reduceIte]
        exact hw
  have hres_eq := residue_rectangle_simple_poles G (1 - σ₁) σ₁ (-T') T' S_all res
    (by linarith) (by linarith)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨by simp [s₁]; linarith, by simp [s₁]; linarith,
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')],
          by simp [s₁]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
      · rcases Finset.mem_insert.mp h with rfl | hZ
        · exact ⟨by simp [s₂]; linarith, by simp [s₂]; linarith,
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')],
            by simp [s₂]; linarith [abs_lt.mp (by linarith : |t| < T')]⟩
        · rcases (hS_iff p).mp hZ with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    hG_diff hpoles
  have hshift := contour_vertical_shift_identity (1 - σ₁) σ₁ (-T') T' G (∑ p ∈ S_all, res p) hres_eq
  -- Identify `-(∑ p ∈ S_all, res p)` with the desired difference!
  have hres_ident : -(∑ p ∈ S_all, res p) =
      (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁) -
       (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
          DirichletCharacter.completedLFunction ψ s₂) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
    have hs1_not : s₁ ∉ insert s₂ S_zeros := by simp [hs12_ne, hs1_not_Z]
    rw [show S_all = insert s₁ (insert s₂ S_zeros) from rfl,
      Finset.sum_insert hs1_not, Finset.sum_insert hs2_not_Z]
    have hr1 : res s₁ = -(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by simp [res]
    have hr2 : res s₂ = deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ := by simp [res, hs12_ne.symm]
    have hrZ : ∑ ρ ∈ S_zeros, res ρ =
        ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ)) := by
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne1 : ρ ≠ s₁ := fun h => hs1_not_Z (h ▸ hρ)
      have hne2 : ρ ≠ s₂ := fun h => hs2_not_Z (h ▸ hρ)
      simp only [res, hne1, hne2, ↓reduceIte, K]
      rw [show ρ - s₁ = -(s₁ - ρ) by ring, show ρ - s₂ = -(s₂ - ρ) by ring, div_neg, div_neg]
      ring
    rw [hr1, hr2, hrZ]; ring
  have hV_right := completedLFunction_two_pole_vertical_right ψ hψ (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hR1 hR2' hT'_pos.le
  have hV_left := completedLFunction_two_pole_vertical_left ψ hprim hψ hPrimLine (a₁ := a₁) (a₂ := a₂) (t := t)
    hσ1_ge3 hR2 hL1 hL2 hT'_pos.le
  have hH_bd : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errHor M := by
    have hside' : ∀ yr : ℝ, (yr = T' ∨ yr = -T') →
        ‖∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) := by
      intro yr hyr
      have habs_y : (M : ℝ) / 2 ≤ |yr - t| := by
        have hy_ge : (M : ℝ) ≤ |yr| := by
          rcases hyr with rfl | rfl
          · rw [abs_of_pos hT'_pos]; exact hTM1
          · rw [abs_neg, abs_of_pos hT'_pos]; exact hTM1
        linarith [abs_sub_abs_le_abs_sub yr t]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by lia)
      have hlen : |σ₁ - (1 - σ₁)| = 2 * σ₁ - 1 := by rw [abs_of_nonneg (by linarith)]; ring
      rw [← hlen]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun xr hxr => ?_
      rw [Set.uIoc_of_le (by linarith : 1 - σ₁ ≤ σ₁)] at hxr
      set w : ℂ := (xr : ℂ) + (yr : ℂ) * I
      have hw1 : w - s₁ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₁] at this; rw [this, abs_zero] at habs_y; linarith
      have hw2 : w - s₂ ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp [w, s₂] at this; rw [this, abs_zero] at habs_y; linarith
      have hcomp := (hhor_comp xr yr hxr.1.le hxr.2 hyr).2
      have hK : ‖K w‖ ≤ |a₁ - a₂| / ((M : ℝ) / 2) ^ 2 := by
        have hK_eq : K w = (s₁ - s₂) / ((w - s₁) * (w - s₂)) := by dsimp [K]; field_simp [hw1, hw2]; ring
        rw [hK_eq, norm_div, norm_mul]
        have hnum : ‖s₁ - s₂‖ = |a₁ - a₂| := by
          have heq : s₁ - s₂ = ((a₁ - a₂ : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, s₂]
          rw [heq, Complex.norm_real, Real.norm_eq_abs]
        have hd1 : (M : ℝ) / 2 ≤ ‖w - s₁‖ := by
          have := Complex.abs_im_le_norm (w - s₁); simp [w, s₁] at this; linarith
        have hd2 : (M : ℝ) / 2 ≤ ‖w - s₂‖ := by
          have := Complex.abs_im_le_norm (w - s₂); simp [w, s₂] at this; linarith
        have hprod : ((M : ℝ) / 2) ^ 2 ≤ ‖w - s₁‖ * ‖w - s₂‖ := by
          rw [sq]; exact mul_le_mul hd1 hd2 (by positivity) (by linarith)
        rw [hnum]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
      dsimp [G]
      rw [norm_mul, norm_neg]
      exact mul_le_mul hcomp hK (norm_nonneg _) (by positivity)
    have hnI : ‖I / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [norm_mul, hnI]
    have hsub := (norm_sub_le _ _).trans
      (add_le_add (hside' (-T') (Or.inr rfl)) (hside' T' (Or.inl rfl)))
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    have heq : (1 / (2 * Real.pi)) *
        ((3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1) +
         (3100 * (A_hor + 2 * Real.log 2 + 2 * Real.log ((M : ℝ) + 3)) ^ 2 *
            (|a₁ - a₂| / ((M : ℝ) / 2) ^ 2)) * (2 * σ₁ - 1)) = errHor M := by
      dsimp [errHor, C_hor]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
      field_simp [Real.pi_pos.ne', hM_ne]; ring
    linarith
  rw [← hres_ident, norm_neg]
  have hsolve : ∑ p ∈ S_all, res p =
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I)))) := by
    linear_combination -hshift
  rw [hsolve]
  have ht1 := norm_sub_le
    (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
        (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))
  have ht2 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I))
    ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I))
  have h2vert : 2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
      (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
        (5 / 2 : ℝ) * (2 + Real.log R))) =
      (|a₁ - a₂| / Real.pi) * ((Real.pi + 32) / ((n₀ : ℝ) + 2)) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + (A0 + ((n₀ : ℝ) + 2))) +
          (5 / 2 : ℝ) * Real.log (2 + ((n₀ : ℝ) + 2) + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log ((n₀ : ℝ) + 2))) := by
    dsimp [R, σ₁]; ring
  have htot : ‖((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)) -
      ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)) -
      ((I / (2 * (Real.pi : ℂ))) *
        ((∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
          (∫ xr : ℝ in (1 - σ₁)..σ₁, G ((xr : ℂ) + (T' : ℂ) * I))))‖ ≤
      2 * ((|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
        (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
          (5 / 2 : ℝ) * (2 + Real.log R))) + errLogf M + errHor M := by
    have hV1 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_right
    have hV2 : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', G (((1 - σ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        errLogf M + (|a₁ - a₂| / (2 * Real.pi)) * ((Real.pi + 32) / R) *
          (26 + (5 / 2 : ℝ) * Real.log (2 + σ₁) + (5 / 2 : ℝ) * Real.log (2 + R + |t|) +
            (5 / 2 : ℝ) * (2 + Real.log R)) := hV_left
    have hstep := ht1.trans (add_le_add (ht2.trans (add_le_add hV1 hV2)) hH_bd)
    linarith
  exact htot.trans (by linarith [h2vert, hn₀, herr_M])

/-- **Exact Hadamard–Poisson Inequality for Primitive `completedLFunction ψ`**:
for every primitive `ψ ≠ 1` mod `f`, `σ > 1`, `t : ℝ`, and every finite set `S` of critical zeros
of `L(·, ψ)`:
`∑ ρ ∈ S, m_ρ * 2(σ - 1/2) / ((σ - 1/2)^2 + (t - ρ.im)^2) ≤ log f + 2 * Re(Λ_ψ'/Λ_ψ(σ + it))`. -/
theorem hadamard_poisson_primitive {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ)
    (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) :
    ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) ((σ : ℂ) + (t : ℂ) * I) /
              DirichletCharacter.completedLFunction ψ ((σ : ℂ) + (t : ℂ) * I)).re := by
  have hψinv : ψ⁻¹ ≠ 1 := inv_ne_one.mpr hψ
  set s₁ : ℂ := (σ : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 - σ : ℝ) : ℂ) + (t : ℂ) * I
  have hs2_ne0 : DirichletCharacter.completedLFunction ψ s₂ ≠ 0 := fun h0 => by
    have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine s₂).mp h0).1
    simp [s₂] at this; linarith
  have h1s2 : 1 - s₂ = starRingEnd ℂ s₁ := by apply Complex.ext <;> simp [s₁, s₂]
  have hconj_comp : deriv (DirichletCharacter.completedLFunction ψ⁻¹) (starRingEnd ℂ s₁) /
      DirichletCharacter.completedLFunction ψ⁻¹ (starRingEnd ℂ s₁) =
      starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁) := by
    have hs1_L : DirichletCharacter.LFunction ψ s₁ ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₁]; linarith)
    have hs1_Linv : DirichletCharacter.LFunction ψ⁻¹ (starRingEnd ℂ s₁) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ⁻¹ (Or.inl hψinv) (by simp [s₁]; linarith)
    have hgam := logDeriv_gammaFactor_conj ψ (s := s₁) (by simp [s₁]; linarith)
    have hL := logDeriv_LFunction_inv_eq_conj ψ hψ (starRingEnd ℂ s₁)
    rw [Complex.conj_conj] at hL
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₁]; linarith) hs1_L,
      completedLFunction_logDeriv_eq_right' ψ⁻¹ hψinv (by simp [s₁]; linarith) hs1_Linv,
      hL, ← hgam, ← map_add]
  have hrhs_eq : (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁).re -
      (deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂).re =
      Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁).re := by
    have hfe := completedLFunction_neg_logDeriv_eq_one_sub' ψ hprim hψ hs2_ne0
    rw [h1s2, hconj_comp] at hfe
    have hsub : deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ =
      (Real.log (f : ℝ) : ℂ) +
        (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁ +
          starRingEnd ℂ (deriv (DirichletCharacter.completedLFunction ψ) s₁ /
            DirichletCharacter.completedLFunction ψ s₁)) := by linear_combination hfe
    have hre := congrArg Complex.re hsub
    simp only [sub_re, add_re, ofReal_re, conj_re] at hre
    linarith
  have hK_crit : ∀ ρ : ℂ, ρ.re = 1 / 2 →
      (1 / (s₁ - ρ) - 1 / (s₂ - ρ)).re = 2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2) := by
    intro ρ hρ
    have h1 : s₁ - ρ = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - ρ.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₁, hρ]
    have h2 : ρ - s₂ = ((σ - 1 / 2 : ℝ) : ℂ) + ((ρ.im - t : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [s₂, hρ]; ring
    have hre_inv : ∀ (a b : ℝ), ((1 : ℂ) / ((a : ℂ) + (b : ℂ) * I)).re = a / (a ^ 2 + b ^ 2) := by
      intro a b; rw [one_div, Complex.inv_re]; simp [Complex.normSq_apply, sq]
    rw [show s₂ - ρ = -(ρ - s₂) by ring, div_neg, sub_neg_eq_add, add_re, h1, h2, hre_inv, hre_inv]
    rw [show (ρ.im - t) ^ 2 = (t - ρ.im) ^ 2 by ring]; ring
  have hα_pos : 0 < σ - 1 / 2 := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨S_zeros, hS_sub, hS_crit, hbd⟩ := two_pole_residue_limit_primitive ψ hprim hψ hPrimLine
    (a₁ := σ) (a₂ := 1 - σ) (by linarith) (by linarith) (by linarith) t S hS hε
  have hS_le : ∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) ≤
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun ρ _ _ => by positivity
  have hre_sum : (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ))).re =
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
        (2 * (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [show (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) =
      ((analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) : ℂ) by norm_cast,
      Complex.re_ofReal_mul, hK_crit ρ (hS_crit ρ hρ).1]
  have hneg_re : (-(deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂ -
      ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
        (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))).re ≤ ε := by
    exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  simp only [neg_re, sub_re] at hneg_re
  rw [hrhs_eq, hre_sum] at hneg_re
  linarith

/-- **Sharp Linear-in-`log f` Quarter-Line Bound for Primitive `L'/L(1/4 + it, ψ)`**:
from `two_pole_residue_limit_primitive` at `s₁ = 1/4 + it, s₂ = 2 + it` and `hadamard_poisson_primitive`
at `σ = 3/2`, we get
`‖L'/L(1/4 + it, ψ)‖ ≤ (7 / 2) * log f + 220 + 23 * log (5 + |t|)` (400× sharper than the `3000 * (log f + log |t|)^2`
Landau bound, making the `Re(s) = 1/4` contour integral `< 0.011 ≪ 42.83 / 800` for ALL `log N ≥ 42.83`!). -/
theorem norm_logDeriv_LFunction_quarter_sharp {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : CitedPremises.PrimitiveDirichletLZerosOnLine) (t : ℝ) :
    ‖deriv (DirichletCharacter.LFunction ψ) ((1 / 4 : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((1 / 4 : ℂ) + (t : ℂ) * I)‖ ≤
      (7 / 2 : ℝ) * Real.log (f : ℝ) + 220 + 23 * Real.log (5 + |t|) := by
  set s₁ : ℂ := ((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((2 : ℝ) : ℂ) + (t : ℂ) * I
  set s₃ : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have hs1_eq : (1 / 4 : ℂ) + (t : ℂ) * I = s₁ := by dsimp [s₁]; push_cast; rfl
  rw [hs1_eq]
  have hs1_L_ne : DirichletCharacter.LFunction ψ s₁ ≠ 0 := fun h0 => by
    have := hPrimLine f ψ hprim s₁ (by simp [s₁]) (by simp [s₁]; norm_num) h0
    simp [s₁] at this
  have hs2_L_ne : DirichletCharacter.LFunction ψ s₂ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₂])
  have hs3_L_ne : DirichletCharacter.LFunction ψ s₃ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp [s₃]; norm_num)
  -- Step 1: bound `‖Λ'/Λ(s₁) - Λ'/Λ(s₂)‖ ≤ (7 / 2) * (log f + 2 * Re(Λ'/Λ(s₃)))`!
  have hdiff_le : ‖deriv (DirichletCharacter.completedLFunction ψ) s₁ /
        DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ /
        DirichletCharacter.completedLFunction ψ s₂‖ ≤
      (7 / 2 : ℝ) * (Real.log (f : ℝ) +
        2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
              DirichletCharacter.completedLFunction ψ s₃).re) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S_zeros, _, hS_crit, hbd⟩ := two_pole_residue_limit_primitive ψ hprim hψ hPrimLine
      (a₁ := 1 / 4) (a₂ := 2) (by norm_num) (by norm_num) (by norm_num) t ∅ (by simp) hε
    have hkern : ∀ ρ ∈ S_zeros,
        ‖1 / (s₁ - ρ) - 1 / (s₂ - ρ)‖ ≤ (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
      intro ρ hρ
      have hre := (hS_crit ρ hρ).1
      have hd1 : s₁ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₁, hre] at this; norm_num at this
      have hd2 : s₂ - ρ ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s₂, hre] at this; norm_num at this
      have heq : 1 / (s₁ - ρ) - 1 / (s₂ - ρ) = (s₂ - s₁) / ((s₁ - ρ) * (s₂ - ρ)) := by
        field_simp [hd1, hd2]; ring
      rw [heq, norm_div, norm_mul]
      have hnum : ‖s₂ - s₁‖ = 7 / 4 := by
        have h : s₂ - s₁ = ((7 / 4 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [s₁, s₂]; norm_num
          · simp [s₁, s₂]
        rw [h, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      rw [hnum]
      set u : ℝ := (t - ρ.im) ^ 2
      have hu_nn : 0 ≤ u := sq_nonneg _
      have hn1 : ‖s₁ - ρ‖ ^ 2 = 1 / 16 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₁, hre, u]; ring
      have hn2 : ‖s₂ - ρ‖ ^ 2 = 9 / 4 + u := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s₂, hre, u]; ring
      have hprod_sq : ((1 + u) / 4) ^ 2 ≤ (‖s₁ - ρ‖ * ‖s₂ - ρ‖) ^ 2 := by
        rw [mul_pow, hn1, hn2]; nlinarith
      have hprod : (1 + u) / 4 ≤ ‖s₁ - ρ‖ * ‖s₂ - ρ‖ :=
        le_of_sq_le_sq hprod_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsimp : (7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + u)) =
          (7 / 4 : ℝ) / ((1 + u) / 4) := by field_simp [show (1 : ℝ) + u ≠ 0 by positivity]; ring
      rw [hsimp]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
    have hsum_bd : ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
          (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ ≤
        (7 / 2 : ℝ) * (Real.log (f : ℝ) +
          2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
                DirichletCharacter.completedLFunction ψ s₃).re) := by
      calc ‖∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖
          ≤ ∑ ρ ∈ S_zeros, ‖(analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
            (1 / (s₁ - ρ) - 1 / (s₂ - ρ))‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            ((7 / 2 : ℝ) * (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2))) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (hkern ρ hρ) (Nat.cast_nonneg _)
        _ = (7 / 2 : ℝ) * ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) *
            (2 * (3 / 2 - 1 / 2) / ((3 / 2 - 1 / 2) ^ 2 + (t - ρ.im) ^ 2)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
        _ ≤ (7 / 2 : ℝ) * (Real.log (f : ℝ) +
            2 * (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
                  DirichletCharacter.completedLFunction ψ s₃).re) :=
            mul_le_mul_of_nonneg_left
              (hadamard_poisson_primitive ψ hprim hψ hPrimLine (σ := 3 / 2) (by norm_num) t S_zeros hS_crit)
              (by norm_num)
    have htri := norm_add_le
      ((deriv (DirichletCharacter.completedLFunction ψ) s₁ /
          DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ /
          DirichletCharacter.completedLFunction ψ s₂) -
       ∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
      (∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℂ) *
         (1 / (s₁ - ρ) - 1 / (s₂ - ρ)))
    rw [sub_add_cancel] at htri
    linarith
  -- Step 2: combine with `‖Λ'/Λ(s₂)‖`, `‖Λ'/Λ(s₃)‖`, and `‖γ'/γ(s₁)‖`!
  have hsplit1 : deriv (DirichletCharacter.LFunction ψ) s₁ / DirichletCharacter.LFunction ψ s₁ =
      (deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂) +
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂ -
      deriv (DirichletCharacter.gammaFactor ψ) s₁ / DirichletCharacter.gammaFactor ψ s₁ := by
    have h := completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₁]) hs1_L_ne
    linear_combination -h
  have hL2 : ‖deriv (DirichletCharacter.completedLFunction ψ) s₂ /
      DirichletCharacter.completedLFunction ψ s₂‖ ≤ 26 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₂]) hs2_L_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := s₂) (by simp [s₂]; norm_num)
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := s₂) (by simp [s₂]; norm_num)
    have hns : 2 + ‖s₂‖ ≤ 5 + |t| := by
      have := norm_add_le ((2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₂‖ ≤ 2 + |t| := by simpa [s₂, Complex.norm_real] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s₂ / DirichletCharacter.LFunction ψ s₂)
      (deriv (DirichletCharacter.gammaFactor ψ) s₂ / DirichletCharacter.gammaFactor ψ s₂)
    linarith
  have hL3 : (deriv (DirichletCharacter.completedLFunction ψ) s₃ /
      DirichletCharacter.completedLFunction ψ s₃).re ≤ 26 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [completedLFunction_logDeriv_eq_right' ψ hψ (by simp [s₃]) hs3_L_ne]
    have h1 := norm_logDeriv_LFunction_three_halves_le ψ (s := s₃) (by simp [s₃])
    have h2 := norm_logDeriv_gammaFactor_le_log ψ (s := s₃) (by simp [s₃]; norm_num)
    have hns : 2 + ‖s₃‖ ≤ 5 + |t| := by
      have := norm_add_le ((3 / 2 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₃‖ ≤ 3 / 2 + |t| := by
        simpa [s₃, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    have htri := norm_add_le
      (deriv (DirichletCharacter.LFunction ψ) s₃ / DirichletCharacter.LFunction ψ s₃)
      (deriv (DirichletCharacter.gammaFactor ψ) s₃ / DirichletCharacter.gammaFactor ψ s₃)
    linarith
  have hg1 : ‖deriv (DirichletCharacter.gammaFactor ψ) s₁ /
      DirichletCharacter.gammaFactor ψ s₁‖ ≤ 10 + (5 / 2 : ℝ) * Real.log (5 + |t|) := by
    have h := norm_logDeriv_gammaFactor_le_log_quarter ψ (s := s₁) (by simp [s₁])
    have hns : 3 + ‖s₁‖ ≤ 5 + |t| := by
      have := norm_add_le ((1 / 4 : ℝ) : ℂ) ((t : ℂ) * I)
      have h' : ‖s₁‖ ≤ 1 / 4 + |t| := by
        simpa [s₁, Complex.norm_real, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using this
      linarith
    have hlog := Real.log_le_log (by positivity) hns
    linarith
  rw [hsplit1]
  have ht1 := norm_sub_le
    ((deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
        deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂) +
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
    (deriv (DirichletCharacter.gammaFactor ψ) s₁ / DirichletCharacter.gammaFactor ψ s₁)
  have ht2 := norm_add_le
    (deriv (DirichletCharacter.completedLFunction ψ) s₁ / DirichletCharacter.completedLFunction ψ s₁ -
      deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
    (deriv (DirichletCharacter.completedLFunction ψ) s₂ / DirichletCharacter.completedLFunction ψ s₂)
  have hlog_nn : 0 ≤ Real.log (5 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  linarith

end
end BuchstabSwitchingK2.FiniteSlabs
