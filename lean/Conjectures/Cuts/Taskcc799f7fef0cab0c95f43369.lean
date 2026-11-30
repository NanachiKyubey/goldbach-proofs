import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

/-!
Unconditional explicit Mertens lower bound on log x >= 4500 for
L-goldbach-cut-cc799f7fef0cab0c95f43369.

Architecture:
1. Rational-Stechkin zero-free region for the Riemann zeta function (no finite RH
   verification and no prime tables): using the verified Hadamard product and
   log-derivative identities from RhSchoenfeldPsi and digamma Stirling bounds from
   ZetaZeroCountExplicit, with kappa = 4/9, sigma_1 = (9/4) sigma - 5/8, and the
   nonnegative cosine polynomial (1 + (79/50) cos t + (33/50) cos 2t)^2, we prove:
   - every critical-strip zero has |gamma| >= 4;
   - for 4 <= |gamma| <= 405, 1 - beta >= 1 / 100;
   - for 400 <= |gamma|, 1 - beta >= 1 / ((97/10) * (log |gamma| - 7/5)).
2. Unconditional explicit Chebyshev bound for log x >= 4500 via
   ZetaTruncatedExplicitPsi, ZetaZeroCountExplicit, and ExplicitPsiSubTheta.
3. Explicit Mertens lower bound via MertensAbelBridge, the elementary antiderivative
   G(t) = -(2 C / (c sqrt(log t))) exp(-c sqrt(log t)), and Task5ec7200ff0d3a3308cbcb1f7.
-/

namespace Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369_aux

open Complex Real Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-! ### Section 1: Zero symmetry and rational-Stechkin zero-free region -/

private lemma hasDerivAt_conj_comp {f : ℂ → ℂ} {z f' : ℂ}
    (hf : HasDerivAt f f' (star z)) :
    HasDerivAt (fun w : ℂ => star (f (star w))) (star f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hcont : Continuous (fun w : ℂ => star w) := continuous_star
  have ht : Tendsto (fun w : ℂ => star w) (𝓝[≠] z) (𝓝[≠] (star z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      exact hw (by simpa using congrArg star h)
  have h1 := hcont.continuousAt.tendsto.comp (hf.comp ht)
  refine h1.congr fun w => ?_
  simp only [Function.comp_apply, slope_def_field, star_div₀, star_sub, star_star]

private lemma differentiable_conj_comp {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun w : ℂ => star (f (star w))) :=
  fun z => (hasDerivAt_conj_comp (hf (star z)).hasDerivAt).differentiableAt

private lemma GammaR_conj (s : ℂ) : Complex.Gammaℝ (star s) = star (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.star_def, map_mul]
  congr 1
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne'),
      ← Complex.exp_conj]
    congr 1
    rw [map_mul, map_div₀, map_neg, map_ofNat]
    have hlog : (starRingEnd ℂ) (Complex.log (Real.pi : ℂ)) = Complex.log (Real.pi : ℂ) := by
      rw [← Complex.ofReal_log hpi.le, Complex.conj_ofReal]
    rw [hlog]
  · rw [show (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) by rw [map_div₀, map_ofNat],
      Complex.Gamma_conj]

private lemma riemannXi_conj (s : ℂ) :
    Complex.riemannXi (star s) = star (Complex.riemannXi s) := by
  let g : ℂ → ℂ := fun z => star (Complex.riemannXi (star z))
  have hf : AnalyticOnNhd ℂ Complex.riemannXi Set.univ :=
    (analyticOnNhd_univ_iff_differentiable).mpr Complex.differentiable_riemannXi
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    (analyticOnNhd_univ_iff_differentiable).mpr
      (differentiable_conj_comp Complex.differentiable_riemannXi)
  have heq_on : ∀ z : ℂ, 1 < z.re → Complex.riemannXi z = g z := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hsz0 : star z ≠ 0 := fun h => hz0 (by simpa using congrArg star h)
    have hsz1 : star z ≠ 1 := fun h => hz1 (by simpa using congrArg star h)
    have hgr : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
    have hgrs : Complex.Gammaℝ (star z) ≠ 0 := by
      rw [GammaR_conj]; exact fun h => hgr (by simpa using congrArg star h)
    have hcz : completedRiemannZeta z = riemannZeta z * Complex.Gammaℝ z := by
      rw [riemannZeta_def_of_ne_zero hz0, div_mul_cancel₀ _ hgr]
    have hczs : completedRiemannZeta (star z) = riemannZeta (star z) * Complex.Gammaℝ (star z) := by
      rw [riemannZeta_def_of_ne_zero hsz0, div_mul_cancel₀ _ hgrs]
    have hzc : riemannZeta (star z) = star (riemannZeta z) := by
      simpa only [Complex.star_def] using riemannZeta_conj z
    change Complex.riemannXi z = star (Complex.riemannXi (star z))
    rw [Complex.riemannXi_eq_mul_completedRiemannZeta hz0 hz1,
      Complex.riemannXi_eq_mul_completedRiemannZeta hsz0 hsz1,
      hcz, hczs, hzc, GammaR_conj]
    simp only [Complex.star_def, map_div₀, map_mul, map_sub, map_one, map_ofNat,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Complex.riemannXi z = g z := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), Complex.riemannXi z = g z := by
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
      exact heq_on z hz
    exact hev.frequently
  have hall := hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hfreq
  have hs := hall (Set.mem_univ (star s))
  change Complex.riemannXi (star s) = star (Complex.riemannXi (star (star s))) at hs
  simpa using hs

private lemma analyticOrderAt_ne_top_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ w, f w ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hne
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun u _ => hf.analyticAt u
  have hw_nt : analyticOrderAt f w ≠ ⊤ := by
    have : analyticOrderAt f w = 0 := (hf.analyticAt w).analyticOrderAt_eq_zero.2 hw
    simp [this]
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := Set.univ) (x := w) (y := z) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) hw_nt

private lemma analyticOrderNatAt_star_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ w, f (star w) = star (f w)) (hne : ∃ w, f w ≠ 0) (z : ℂ) :
    analyticOrderNatAt f (star z) = analyticOrderNatAt f z := by
  have han : AnalyticAt ℂ f z := hf.analyticAt z
  have hans : AnalyticAt ℂ f (star z) := hf.analyticAt (star z)
  have hnt : analyticOrderAt f z ≠ ⊤ := analyticOrderAt_ne_top_entire hf hne z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
  obtain ⟨g, hg, hgz, hev⟩ := han.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  let g' : ℂ → ℂ := fun w => star (g (star w))
  have hg' : AnalyticAt ℂ g' (star z) := by
    have hdiff : DifferentiableOn ℂ g' (Metric.ball (star z) r) := by
      intro w hw
      have hsw : star w ∈ Metric.ball z r := by
        simp only [Metric.mem_ball, dist_eq_norm, Complex.star_def] at hw ⊢
        rw [show (starRingEnd ℂ) w - z = (starRingEnd ℂ) (w - (starRingEnd ℂ) z) by simp,
          Complex.norm_conj]
        exact hw
      have hdw : HasDerivAt g (deriv g (star w)) (star w) :=
        ((hball (star w) hsw).differentiableAt).hasDerivAt
      exact (hasDerivAt_conj_comp hdw).differentiableAt.differentiableWithinAt
    exact hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hgz' : g' (star z) ≠ 0 := by
    simp only [g', star_star]
    exact fun h => hgz (by simpa using congrArg star h)
  have hev' : ∀ᶠ w in 𝓝 (star z), f w = (w - star z) ^ n • g' w := by
    have hcont : Continuous (fun w : ℂ => star w) := continuous_star
    have ht : Tendsto (fun w : ℂ => star w) (𝓝 (star z)) (𝓝 z) := by
      simpa using hcont.continuousAt (x := star z) |>.tendsto
    filter_upwards [ht.eventually hev] with w hw
    have h1 : f w = star (f (star w)) := by simpa using hconj (star w)
    rw [h1, hw]
    simp only [smul_eq_mul, Complex.star_def, map_mul, map_pow, map_sub, g']
    simp
  have hord : analyticOrderAt f (star z) = n := hans.analyticOrderAt_eq_natCast.mpr ⟨g', hg', hgz', hev'⟩
  unfold analyticOrderNatAt
  rw [hord, ← hn]

private lemma analyticOrderNatAt_one_sub_eq (z : ℂ) :
    analyticOrderNatAt Complex.riemannXi (1 - z) = analyticOrderNatAt Complex.riemannXi z := by
  have han : AnalyticAt ℂ Complex.riemannXi z := Complex.differentiable_riemannXi.analyticAt z
  have han1 : AnalyticAt ℂ Complex.riemannXi (1 - z) := Complex.differentiable_riemannXi.analyticAt (1 - z)
  have hnt : analyticOrderAt Complex.riemannXi z ≠ ⊤ :=
    analyticOrderAt_ne_top_entire Complex.differentiable_riemannXi
      ⟨1, by rw [SchoenfeldRH.riemannXi_one]; norm_num⟩ z
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
  obtain ⟨g, hg, hgz, hev⟩ := han.analyticOrderAt_eq_natCast.mp hn.symm
  let g' : ℂ → ℂ := fun w => (-1 : ℂ) ^ n * g (1 - w)
  have hsub : AnalyticAt ℂ (fun w : ℂ => 1 - w) (1 - z) :=
    analyticAt_const.sub analyticAt_id
  have hg' : AnalyticAt ℂ g' (1 - z) := by
    refine analyticAt_const.mul ?_
    have hg1 : AnalyticAt ℂ g ((fun w : ℂ => 1 - w) (1 - z)) := by simpa using hg
    exact hg1.comp hsub
  have hgz' : g' (1 - z) ≠ 0 := by
    simp only [g', sub_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hgz
  have hev' : ∀ᶠ w in 𝓝 (1 - z), Complex.riemannXi w = (w - (1 - z)) ^ n • g' w := by
    have hc : Continuous (fun w : ℂ => (1 : ℂ) - w) := continuous_const.sub continuous_id
    have ht : Tendsto (fun w : ℂ => 1 - w) (𝓝 (1 - z)) (𝓝 z) := by
      simpa using hc.continuousAt (x := 1 - z) |>.tendsto
    filter_upwards [ht.eventually hev] with w hw
    rw [← Complex.riemannXi_one_sub w, hw]
    simp only [smul_eq_mul, g']
    rw [show 1 - w - z = (-1 : ℂ) * (w - (1 - z)) by ring, mul_pow]
    ring
  have hord : analyticOrderAt Complex.riemannXi (1 - z) = n :=
    han1.analyticOrderAt_eq_natCast.mpr ⟨g', hg', hgz', hev'⟩
  unfold analyticOrderNatAt
  rw [hord, ← hn]

private lemma analyticOrderNatAt_one_sub_star_eq (z : ℂ) :
    analyticOrderNatAt Complex.riemannXi (1 - star z) = analyticOrderNatAt Complex.riemannXi z := by
  rw [analyticOrderNatAt_one_sub_eq,
    analyticOrderNatAt_star_eq Complex.differentiable_riemannXi riemannXi_conj
      ⟨1, by rw [SchoenfeldRH.riemannXi_one]; norm_num⟩]

private lemma riemannXi_zero_order_pos {ρ : ℂ} (h : Complex.riemannXi ρ = 0) :
    1 ≤ analyticOrderNatAt Complex.riemannXi ρ := by
  have han : AnalyticAt ℂ Complex.riemannXi ρ := Complex.differentiable_riemannXi.analyticAt ρ
  have hnt : analyticOrderAt Complex.riemannXi ρ ≠ ⊤ :=
    analyticOrderAt_ne_top_entire Complex.differentiable_riemannXi
      ⟨1, by rw [SchoenfeldRH.riemannXi_one]; norm_num⟩ ρ
  have hne0 : analyticOrderAt Complex.riemannXi ρ ≠ 0 := by
    rw [han.analyticOrderAt_ne_zero]
    exact h
  unfold analyticOrderNatAt
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
  rw [← hn] at hne0 ⊢
  simp only [ENat.toNat_natCast]
  have : n ≠ 0 := by intro h0; rw [h0] at hne0; exact hne0 rfl
  omega

private lemma zero_im_ge_four {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : (4 : ℝ) ≤ |ρ.im| := by
  have hxi : Complex.riemannXi ρ = 0 :=
    (XiZetaOrder.zero_iff Complex.riemannXi
      (fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1)
      ρ ⟨h0, h1⟩).mp hz
  have hne1 : Complex.riemannXi 1 ≠ 0 := by rw [SchoenfeldRH.riemannXi_one]; norm_num
  have hsum := Complex.hasSum_re (SchoenfeldRH.hasSum_hadamard_riemannXi hne1)
  have hrhs : ((deriv Complex.riemannXi 1 / Complex.riemannXi 1 + (SchoenfeldRH.xiConst : ℂ)).re) =
      2 * SchoenfeldRH.xiConst := by
    rw [SchoenfeldRH.deriv_div_riemannXi_one]
    simp; ring
  rw [hrhs] at hsum
  have hterm_nonneg : ∀ z : {w : ℂ // Complex.riemannXi w = 0},
      0 ≤ ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℂ) *
        (1 / (1 - (z : ℂ)) + 1 / (z : ℂ))).re := by
    intro z
    obtain ⟨hz0, hz1⟩ := SchoenfeldRH.riemannXi_zero_re_mem z.property
    have hz1' : 0 < 1 - (z : ℂ).re := by linarith
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    simp only [Complex.add_re, one_div, Complex.inv_re, Complex.sub_re, Complex.one_re,
      Complex.normSq_apply, Complex.sub_im, Complex.one_im, zero_sub, neg_mul_neg]
    have hns1 : 0 ≤ (1 - (z : ℂ).re) * (1 - (z : ℂ).re) + (z : ℂ).im * (z : ℂ).im := by nlinarith
    have hns2 : 0 ≤ (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im := by nlinarith
    exact add_nonneg (div_nonneg hz1'.le hns1) (div_nonneg hz0.le hns2)
  have hle := hsum.summable.le_tsum (⟨ρ, hxi⟩ : {w : ℂ // Complex.riemannXi w = 0})
    (fun z _ => hterm_nonneg z)
  rw [hsum.tsum_eq] at hle
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt Complex.riemannXi ρ : ℝ) := by
    exact_mod_cast riemannXi_zero_order_pos hxi
  have hker : 1 / (1 + ρ.im ^ 2) ≤ (1 / (1 - ρ) + 1 / ρ).re := by
    have hre1 : 0 < 1 - ρ.re := by linarith
    have H : ∀ a : ℝ, 0 < a → a ≤ 1 → a / (1 + ρ.im ^ 2) ≤ a / (a ^ 2 + ρ.im ^ 2) := by
      intro a ha ha1
      apply div_le_div_of_nonneg_left ha.le (by positivity)
      nlinarith
    have ha := H ρ.re h0 h1.le
    have hb := H (1 - ρ.re) hre1 (by linarith)
    simp only [Complex.add_re, one_div, Complex.inv_re, Complex.sub_re, Complex.one_re,
      Complex.normSq_apply, Complex.sub_im, Complex.one_im, zero_sub, ← pow_two, neg_sq]
    have hsum1 : (1 - ρ.re) / (1 + ρ.im ^ 2) + ρ.re / (1 + ρ.im ^ 2) = (1 + ρ.im ^ 2)⁻¹ := by
      field_simp [(show 1 + ρ.im ^ 2 ≠ 0 by positivity)]; ring
    linarith
  have hker0 : 0 ≤ (1 / (1 - ρ) + 1 / ρ).re := le_trans (by positivity) hker
  have hmul : 1 / (1 + ρ.im ^ 2) ≤ ((analyticOrderNatAt Complex.riemannXi ρ : ℂ) *
      (1 / (1 - ρ) + 1 / ρ)).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact le_trans hker (by nlinarith)
  have hlt : 1 / (1 + ρ.im ^ 2) < 1 / 20 :=
    lt_of_le_of_lt (le_trans hmul hle) SchoenfeldRH.two_mul_xiConst_lt
  have hsq : (16 : ℝ) ≤ ρ.im ^ 2 := by
    have hden : 0 < 1 + ρ.im ^ 2 := by positivity
    have := (div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 20)).mp hlt
    linarith
  nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]

/-- Paired real-part kernel for a zero at `beta + i gamma` evaluated at `sigma + i t`. -/
private def Fpair (σ β u : ℝ) : ℝ :=
  (σ - β) / ((σ - β) ^ 2 + u ^ 2) + (σ - 1 + β) / ((σ - 1 + β) ^ 2 + u ^ 2)

private lemma Fpair_eq_compact {σ β u : ℝ} (hσ : 1 < σ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let x := σ - 1 / 2
    let a := β - 1 / 2
    let A := x ^ 2 - a ^ 2
    let v := u ^ 2
    Fpair σ β u * ((A + v) ^ 2 + 4 * a ^ 2 * v) = 2 * x * (A + v) := by
  intro x a A v
  have hd : ((σ - β) ^ 2 + u ^ 2) * ((σ - 1 + β) ^ 2 + u ^ 2) = (A + v) ^ 2 + 4 * a ^ 2 * v := by
    dsimp [x, a, A, v]; ring
  have h1 : (σ - β) ^ 2 + u ^ 2 ≠ 0 := by nlinarith
  have h2 : (σ - 1 + β) ^ 2 + u ^ 2 ≠ 0 := by nlinarith
  rw [← hd]
  unfold Fpair
  field_simp [h1, h2]
  dsimp [x, a, A, v]
  ring

/-- Rational-Stechkin paired positivity lemma with kappa = 4/9 and sigma1 = (9/4) sigma - 5/8. -/
private lemma stechkin_pair_nonneg {σ β u : ℝ} (hσ : 1 < σ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 ≤ Fpair σ β u - (4 / 9 : ℝ) * Fpair ((9 / 4 : ℝ) * σ - 5 / 8) β u := by
  set σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  set x : ℝ := σ - 1 / 2
  set x₁ : ℝ := σ₁ - 1 / 2
  set a : ℝ := β - 1 / 2
  set A : ℝ := x ^ 2 - a ^ 2
  set A₁ : ℝ := x₁ ^ 2 - a ^ 2
  set v : ℝ := u ^ 2
  have hx : 1 / 2 < x := by dsimp [x]; linarith
  have hx₁ : x₁ = (9 / 4 : ℝ) * x := by dsimp [x₁, σ₁, x]; ring
  have ha2 : a ^ 2 < 1 / 4 := by
    have h1 : -(1 / 2 : ℝ) < a := by dsimp [a]; linarith
    have h2 : a < 1 / 2 := by dsimp [a]; linarith
    nlinarith
  have hv : 0 ≤ v := sq_nonneg u
  have hA : 0 < A := by dsimp [A]; nlinarith
  have hA₁ : 0 < A₁ := by dsimp [A₁]; rw [hx₁]; nlinarith
  have hD : 0 < (A + v) ^ 2 + 4 * a ^ 2 * v := by positivity
  have hD₁ : 0 < (A₁ + v) ^ 2 + 4 * a ^ 2 * v := by positivity
  have hF : Fpair σ β u * ((A + v) ^ 2 + 4 * a ^ 2 * v) = 2 * x * (A + v) :=
    Fpair_eq_compact hσ hβ0 hβ1
  have hF₁ : Fpair σ₁ β u * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) = 2 * x₁ * (A₁ + v) :=
    Fpair_eq_compact hσ₁ hβ0 hβ1
  have hdiff : A₁ - A = (65 / 16 : ℝ) * x ^ 2 := by dsimp [A, A₁]; rw [hx₁]; ring
  have hc1_fac : 0 < A₁ + A - 4 * a ^ 2 := by dsimp [A, A₁]; rw [hx₁]; nlinarith
  have hpoly :
      0 ≤ 2 * x * ((A + v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
        (A₁ + v) * ((A + v) ^ 2 + 4 * a ^ 2 * v)) := by
    have hident :
        (A + v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
          (A₁ + v) * ((A + v) ^ 2 + 4 * a ^ 2 * v) =
        (A₁ - A) * (v ^ 2 + (A₁ + A - 4 * a ^ 2) * v + A * A₁) := by ring
    rw [hident]
    have h1 : 0 < A₁ - A := by rw [hdiff]; positivity
    have h2 : 0 ≤ v ^ 2 + (A₁ + A - 4 * a ^ 2) * v + A * A₁ := by positivity
    positivity
  have hscaled :
      (Fpair σ β u - (4 / 9 : ℝ) * Fpair σ₁ β u) *
        (((A + v) ^ 2 + 4 * a ^ 2 * v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v)) =
      2 * x * ((A + v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
        (A₁ + v) * ((A + v) ^ 2 + 4 * a ^ 2 * v)) := by
    have hkx : (4 / 9 : ℝ) * (2 * x₁) = 2 * x := by rw [hx₁]; ring
    calc
      (Fpair σ β u - (4 / 9 : ℝ) * Fpair σ₁ β u) *
          (((A + v) ^ 2 + 4 * a ^ 2 * v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v))
          = (Fpair σ β u * ((A + v) ^ 2 + 4 * a ^ 2 * v)) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
            (4 / 9 : ℝ) * (Fpair σ₁ β u * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v)) *
              ((A + v) ^ 2 + 4 * a ^ 2 * v) := by ring
      _ = (2 * x * (A + v)) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
            (4 / 9 : ℝ) * (2 * x₁ * (A₁ + v)) * ((A + v) ^ 2 + 4 * a ^ 2 * v) := by rw [hF, hF₁]
      _ = 2 * x * ((A + v) * ((A₁ + v) ^ 2 + 4 * a ^ 2 * v) -
            (A₁ + v) * ((A + v) ^ 2 + 4 * a ^ 2 * v)) := by
          have : (4 / 9 : ℝ) * (2 * x₁ * (A₁ + v)) = 2 * x * (A₁ + v) := by
            rw [← mul_assoc, hkx]
          rw [this]; ring
  exact (mul_nonneg_iff_of_pos_right (mul_pos hD hD₁)).mp (hscaled.symm ▸ hpoly)

private lemma re_inv_add_re_inv_one_sub_star (s z : ℂ) :
    (1 / (s - z)).re + (1 / (s - (1 - star z))).re = Fpair s.re z.re (s.im - z.im) := by
  unfold Fpair
  simp only [one_div, Complex.inv_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    ← pow_two]
  have h1 : s.re - (1 - z.re) = s.re - 1 + z.re := by ring
  have h2 : s.im - (0 - -z.im) = s.im - z.im := by ring
  rw [h1, h2]

private lemma hasSum_re_logDeriv_riemannXi_paired {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
      ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
        Fpair s.re (z : ℂ).re (s.im - (z : ℂ).im))
      (deriv Complex.riemannXi s / Complex.riemannXi s).re := by
  have hnes : Complex.riemannXi s ≠ 0 := by
    intro h0
    have := SchoenfeldRH.riemannXi_zero_re_mem h0
    linarith
  have hne1 : Complex.riemannXi 1 ≠ 0 := by rw [SchoenfeldRH.riemannXi_one]; norm_num
  have hS := Complex.hasSum_re (SchoenfeldRH.hasSum_hadamard_riemannXi hnes)
  have h1 := Complex.hasSum_re (SchoenfeldRH.hasSum_hadamard_riemannXi hne1)
  have h1rhs : (deriv Complex.riemannXi 1 / Complex.riemannXi 1 + (SchoenfeldRH.xiConst : ℂ)).re =
      2 * SchoenfeldRH.xiConst := by
    rw [SchoenfeldRH.deriv_div_riemannXi_one]; simp; ring
  rw [h1rhs] at h1
  let e : {ρ : ℂ // Complex.riemannXi ρ = 0} ≃ {ρ : ℂ // Complex.riemannXi ρ = 0} := {
    toFun := fun z => ⟨1 - star (z : ℂ), by rw [Complex.riemannXi_one_sub, riemannXi_conj, z.2, star_zero]⟩
    invFun := fun z => ⟨1 - star (z : ℂ), by rw [Complex.riemannXi_one_sub, riemannXi_conj, z.2, star_zero]⟩
    left_inv := fun z => Subtype.ext (by simp)
    right_inv := fun z => Subtype.ext (by simp)
  }
  have hSe := (Equiv.hasSum_iff e).mpr hS
  have hadd := (hS.add hSe).mul_left (1 / 2 : ℝ)
  have h1half := h1.mul_left (1 / 2 : ℝ)
  have hsub := hadd.sub h1half
  have hrhs_eq :
      (1 / 2 : ℝ) * ((deriv Complex.riemannXi s / Complex.riemannXi s + (SchoenfeldRH.xiConst : ℂ)).re +
        (deriv Complex.riemannXi s / Complex.riemannXi s + (SchoenfeldRH.xiConst : ℂ)).re) -
      (1 / 2 : ℝ) * (2 * SchoenfeldRH.xiConst) =
      (deriv Complex.riemannXi s / Complex.riemannXi s).re := by
    simp; ring
  rw [hrhs_eq] at hsub
  refine hsub.congr_fun fun z => ?_
  have hord : analyticOrderNatAt Complex.riemannXi (1 - star (z : ℂ)) =
      analyticOrderNatAt Complex.riemannXi (z : ℂ) := analyticOrderNatAt_one_sub_star_eq z
  have hre_inv : (1 / (1 - star (z : ℂ))).re = (1 / (1 - (z : ℂ))).re := by
    rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
    have h1 : (1 - star (z : ℂ)) = (starRingEnd ℂ) (1 - (z : ℂ)) := by simp
    rw [h1, Complex.conj_re, Complex.normSq_conj]
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, hord, Complex.add_re, hre_inv]
  rw [← re_inv_add_re_inv_one_sub_star s z]
  ring

/-- Negative real part of zeta'/zeta. -/
private def negLogDerivZetaRe (s : ℂ) : ℝ := -(deriv riemannZeta s / riemannZeta s).re

private lemma negLogDerivZetaRe_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : {ρ : ℂ // Complex.riemannXi ρ = 0} =>
      ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
        Fpair s.re (z : ℂ).re (s.im - (z : ℂ).im))
      ((1 / (s - 1)).re + (1 / s).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2)).re / 2 - negLogDerivZetaRe s) := by
  have h := hasSum_re_logDeriv_riemannXi_paired hs
  have hlog := congrArg Complex.re (SchoenfeldRH.logDeriv_riemannZeta_eq hs)
  simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at hlog
  have heq : (deriv Complex.riemannXi s / Complex.riemannXi s).re =
      (1 / (s - 1)).re + (1 / s).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2)).re / 2 - negLogDerivZetaRe s := by
    unfold negLogDerivZetaRe
    linarith
  rwa [heq] at h

/-- Nonnegative cosine polynomial P(theta) = (1 + (79/50) cos theta + (33/50) cos 2theta)^2. -/
private def stechkinCoeff : ℕ → ℝ
  | 0 => 1233 / 500
  | 1 => 10507 / 2500
  | 2 => 12841 / 5000
  | 3 => 2607 / 2500
  | 4 => 1089 / 5000
  | _ => 0

private lemma stechkin_poly_nonneg (θ : ℝ) :
    0 ≤ ∑ k ∈ Finset.range 5, stechkinCoeff k * Real.cos ((k : ℝ) * θ) := by
  have hsq : 0 ≤ (1 + (79 / 50 : ℝ) * Real.cos θ + (33 / 50 : ℝ) * Real.cos (2 * θ)) ^ 2 :=
    sq_nonneg _
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
  have heq : ∑ k ∈ Finset.range 5, stechkinCoeff k * Real.cos ((k : ℝ) * θ) =
      (1 + (79 / 50 : ℝ) * Real.cos θ + (33 / 50 : ℝ) * Real.cos (2 * θ)) ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, Real.cos_zero, one_mul,
      stechkinCoeff]
    rw [hc4, hc3, hc2]
    ring
  rw [heq]
  exact hsq

private lemma negLogDerivZetaRe_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) *
      Real.cos (s.im * Real.log (n : ℝ))) (negLogDerivZetaRe s) := by
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hsumm : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hhs : HasSum (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s)
      (-(deriv riemannZeta s / riemannZeta s)) := by
    have := hsumm.hasSum
    rw [LSeries] at hL
    rw [neg_div] at hL
    rwa [hL] at this
  have hre := Complex.hasSum_re hhs
  change HasSum _ (negLogDerivZetaRe s) at hre
  refine hre.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
    have hlog_eq : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hnpos.le]
    rw [hlog_eq]
    have hexp : -(s * (Real.log (n : ℝ) : ℂ)) =
        ((-s.re * Real.log (n : ℝ) : ℝ) : ℂ) + ((-s.im * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp <;> ring
    rw [show (Real.log (n : ℝ) : ℂ) * -s = -(s * (Real.log (n : ℝ) : ℂ)) by ring, hexp,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im, add_zero, Complex.sin_ofReal_re]
    rw [show -s.im * Real.log (n : ℝ) = -(s.im * Real.log (n : ℝ)) by ring,
      Real.cos_neg, Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) (-s.re)]
    ring

private lemma stechkin_combination_nonneg {σ t : ℝ} (hσ : 1 < σ) :
    0 ≤ ∑ k ∈ Finset.range 5, stechkinCoeff k *
      (negLogDerivZetaRe ((σ : ℂ) + ((k : ℝ) * t : ℝ) * Complex.I) -
        (4 / 9 : ℝ) * negLogDerivZetaRe ((((9 / 4 : ℝ) * σ - 5 / 8 : ℝ) : ℂ) +
          ((k : ℝ) * t : ℝ) * Complex.I)) := by
  set σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have hσle : σ ≤ σ₁ := by dsimp [σ₁]; linarith
  have hterm : ∀ k ∈ Finset.range 5,
      HasSum (fun n : ℕ => stechkinCoeff k *
        (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - (4 / 9 : ℝ) * (n : ℝ) ^ (-σ₁)) *
          Real.cos (((k : ℝ) * t) * Real.log (n : ℝ))))
        (stechkinCoeff k * (negLogDerivZetaRe ((σ : ℂ) + ((k : ℝ) * t : ℝ) * Complex.I) -
          (4 / 9 : ℝ) * negLogDerivZetaRe ((σ₁ : ℂ) + ((k : ℝ) * t : ℝ) * Complex.I))) := by
    intro k _
    have h1 := negLogDerivZetaRe_eq_tsum (s := (σ : ℂ) + ((k : ℝ) * t : ℝ) * Complex.I) (by simpa using hσ)
    have h2 := negLogDerivZetaRe_eq_tsum (s := (σ₁ : ℂ) + ((k : ℝ) * t : ℝ) * Complex.I) (by simpa using hσ₁)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at h1 h2
    refine ((h1.sub (h2.mul_left (4 / 9 : ℝ))).mul_left (stechkinCoeff k)).congr_fun fun n => ?_
    ring
  have hsum := hasSum_sum hterm
  have hnn : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range 5, stechkinCoeff k *
      (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - (4 / 9 : ℝ) * (n : ℝ) ^ (-σ₁)) *
        Real.cos (((k : ℝ) * t) * Real.log (n : ℝ))) := by
    intro n
    have hfact : ∑ k ∈ Finset.range 5, stechkinCoeff k *
        (ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - (4 / 9 : ℝ) * (n : ℝ) ^ (-σ₁)) *
          Real.cos (((k : ℝ) * t) * Real.log (n : ℝ))) =
        ArithmeticFunction.vonMangoldt n * ((n : ℝ) ^ (-σ) - (4 / 9 : ℝ) * (n : ℝ) ^ (-σ₁)) *
          ∑ k ∈ Finset.range 5, stechkinCoeff k * Real.cos ((k : ℝ) * (t * Real.log (n : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc (k : ℝ)]
      ring
    rw [hfact]
    apply mul_nonneg
    · apply mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      by_cases hn0 : n = 0
      · simp [hn0, Real.zero_rpow (by linarith : -σ ≠ 0), Real.zero_rpow (by linarith : -σ₁ ≠ 0)]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hpow : (n : ℝ) ^ (-σ₁) ≤ (n : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have hpos : 0 ≤ (n : ℝ) ^ (-σ₁) := Real.rpow_nonneg (by linarith) _
        linarith
    · exact stechkin_poly_nonneg (t * Real.log (n : ℝ))
  exact hsum.nonneg hnn

/-! #### Elementary numerical constants for Section 1 -/

private lemma eulerMascheroni_gt_half : (27 / 50 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq : (27 / 50 : ℝ) < Real.eulerMascheroniSeq 20 := by
    have hval : Real.eulerMascheroniSeq 20 = (55835135 / 15519504 : ℝ) - Real.log 21 := by
      rw [Real.eulerMascheroniSeq]
      norm_num
    rw [hval, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
      Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 21)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hseq.trans (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 20)

private lemma exp_bound_small {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    Real.exp x ≤ (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := by
  have hb := Real.exp_bound hx hn
  linarith [(abs_le.mp hb).2]

private lemma log_pi_gt : (114 / 100 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 : Real.exp (57 / 100 : ℝ) ≤ 177 / 100 := by
    have hb := exp_bound_small (x := (57 / 100 : ℝ)) (by norm_num) 8 (by norm_num)
    refine hb.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 : Real.exp (114 / 100 : ℝ) = Real.exp (57 / 100 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have h3 : Real.exp (114 / 100 : ℝ) ≤ (177 / 100 : ℝ) ^ 2 := by
    rw [h2]; nlinarith [Real.exp_pos (57 / 100 : ℝ)]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  linarith [show ((177 / 100 : ℝ) ^ 2) < 3.1415 by norm_num]

private lemma log_two_lt : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_four_lt : Real.log 4 < 14 / 10 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [log_two_lt]

private lemma log_two_pi_gt : (183 / 100 : ℝ) < Real.log (2 * Real.pi) := by
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
  have h2 : (69 / 100 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hb := exp_bound_small (x := (69 / 100 : ℝ)) (by norm_num) 8 (by norm_num)
    refine hb.trans_lt ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [log_pi_gt]

/-! #### Digamma bounds for k = 0 and k >= 1 -/

private lemma digamma_real_upper {x : ℝ} (hx0 : 0 < x) (_hx1 : x ≤ 1) :
    (Complex.digamma (x : ℂ)).re ≤ -Real.eulerMascheroniConstant - 1 / x + (1 - 1 / (x + 1)) + x := by
  have hs := Complex.hasSum_re
    (Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries.hasSum_digamma_series
      (z := (x : ℂ)) (by simpa using hx0))
  simp only [Complex.add_re, Complex.ofReal_re, one_div, Complex.inv_re, Complex.ofReal_im,
    Complex.normSq_apply, mul_zero, add_zero] at hs
  have hre_inv : x / (x * x) = 1 / x := by field_simp [hx0.ne']
  rw [hre_inv] at hs
  have hterm : ∀ n : ℕ,
      (((n : ℂ) + 1)⁻¹ - ((x : ℂ) + (n : ℂ) + 1)⁻¹).re =
        1 / ((n : ℝ) + 1) - 1 / (x + (n : ℝ) + 1) := by
    intro n
    have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((x : ℂ) + (n : ℂ) + 1) = ((x + (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.sub_re, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      Complex.ofReal_re, Complex.ofReal_re, one_div, one_div]
  have hs' : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (x + (n : ℝ) + 1))
      ((Complex.digamma (x : ℂ)).re + Real.eulerMascheroniConstant + 1 / x) :=
    hs.congr_fun fun n => (hterm n).symm
  have htele : HasSum (fun m : ℕ => x * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2))) x := by
    have ht1 : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring
        simp_rw [hpart]
        have hlim : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub hlim
      · intro m
        have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have h2 : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    simpa using ht1.mul_left x
  have hshift := (hasSum_nat_add_iff' 1).mpr hs'
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, add_zero, div_one] at hshift
  have hle_term : ∀ m : ℕ,
      1 / (((m + 1 : ℕ) : ℝ) + 1) - 1 / (x + ((m + 1 : ℕ) : ℝ) + 1) ≤
        x * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) := by
    intro m
    push_cast
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hmx : (0 : ℝ) < x + (m : ℝ) + 2 := by positivity
    have heq1 : 1 / ((m : ℝ) + 1 + 1) - 1 / (x + ((m : ℝ) + 1) + 1) =
        x / (((m : ℝ) + 2) * (x + (m : ℝ) + 2)) := by
      field_simp [hm2.ne', hmx.ne']; ring
    have heq2 : x * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
        x / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      field_simp [hm1.ne', hm2.ne']; ring
    rw [heq1, heq2]
    apply div_le_div_of_nonneg_left hx0.le (by positivity)
    nlinarith
  have hsum_le := hasSum_le hle_term hshift htele
  linarith

private lemma digamma_real_lower {x : ℝ} (hx0 : 0 < x) :
    -Real.eulerMascheroniConstant - 1 / x ≤ (Complex.digamma (x : ℂ)).re := by
  have hs := Complex.hasSum_re
    (Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.DigammaSeries.hasSum_digamma_series
      (z := (x : ℂ)) (by simpa using hx0))
  simp only [Complex.add_re, Complex.ofReal_re, one_div, Complex.inv_re, Complex.ofReal_im,
    Complex.normSq_apply, mul_zero, add_zero] at hs
  have hre_inv : x / (x * x) = 1 / x := by field_simp [hx0.ne']
  rw [hre_inv] at hs
  have hnn : ∀ n : ℕ, 0 ≤ (((n : ℂ) + 1)⁻¹ - ((x : ℂ) + (n : ℂ) + 1)⁻¹).re := by
    intro n
    have h1 : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((x : ℂ) + (n : ℂ) + 1) = ((x + (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.sub_re, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      Complex.ofReal_re, Complex.ofReal_re]
    exact sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  have h0 := hs.nonneg hnn
  linarith

private lemma stechkin_k0_upper {σ : ℝ} (hσ : 1 < σ) (hσu : σ ≤ 11 / 10) :
    negLogDerivZetaRe (σ : ℂ) - (4 / 9 : ℝ) * negLogDerivZetaRe ((((9 / 4 : ℝ) * σ - 5 / 8 : ℝ) : ℂ)) ≤
      1 / (σ - 1) - 2 / 5 := by
  set σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have h1 := negLogDerivZetaRe_hasSum (s := (σ : ℂ)) (by simpa using hσ)
  have h2 := negLogDerivZetaRe_hasSum (s := (σ₁ : ℂ)) (by simpa using hσ₁)
  have hsub := h1.sub (h2.mul_left (4 / 9 : ℝ))
  have hnn : ∀ z : {ρ : ℂ // Complex.riemannXi ρ = 0},
      0 ≤ ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair (σ : ℂ).re (z : ℂ).re ((σ : ℂ).im - (z : ℂ).im) -
        (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair (σ₁ : ℂ).re (z : ℂ).re ((σ₁ : ℂ).im - (z : ℂ).im)) := by
    intro z
    obtain ⟨hz0, hz1⟩ := SchoenfeldRH.riemannXi_zero_re_mem z.property
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have hsp := stechkin_pair_nonneg hσ hz0 hz1 (u := 0 - (z : ℂ).im)
    have hord : 0 ≤ (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2 := by positivity
    have : ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ (z : ℂ).re (0 - (z : ℂ).im) -
        (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ₁ (z : ℂ).re (0 - (z : ℂ).im)) =
        ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          (Fpair σ (z : ℂ).re (0 - (z : ℂ).im) - (4 / 9 : ℝ) * Fpair σ₁ (z : ℂ).re (0 - (z : ℂ).im)) := by
      ring
    rw [this]
    exact mul_nonneg hord hsp
  have hsum_nn := hsub.nonneg hnn
  have hre_div : ∀ r : ℝ, r ≠ 0 → (1 / (r : ℂ)).re = 1 / r := by
    intro r hr; rw [one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hre_s1 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring]
    exact hre_div _ (by linarith)
  have hre_s : (1 / (σ : ℂ)).re = 1 / σ := hre_div _ (by linarith)
  have hre_s1' : (1 / ((σ₁ : ℂ) - 1)).re = 1 / (σ₁ - 1) := by
    rw [show (σ₁ : ℂ) - 1 = ((σ₁ - 1 : ℝ) : ℂ) by push_cast; ring]
    exact hre_div _ (by linarith)
  have hre_s' : (1 / (σ₁ : ℂ)).re = 1 / σ₁ := hre_div _ (by linarith)
  have hd1 := digamma_real_upper (x := σ / 2) (by linarith) (by linarith)
  have hd2 := digamma_real_lower (x := σ₁ / 2) (by linarith)
  have hc1 : ((σ : ℂ) / 2) = (((σ / 2 : ℝ) : ℂ)) := by push_cast; ring
  have hc2 : ((σ₁ : ℂ) / 2) = (((σ₁ / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hre_s1, hre_s, hre_s1', hre_s', hc1, hc2] at hsum_nn
  have hσ_lo : 1 / σ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hσ₁_hi : σ₁ ≤ 37 / 20 := by dsimp [σ₁]; linarith
  have hσ₁_lo : 13 / 8 < σ₁ := by dsimp [σ₁]; linarith
  have h1_s1m1 : 20 / 17 ≤ 1 / (σ₁ - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h1_s1 : 20 / 37 ≤ 1 / σ₁ := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h_invx : 20 / 11 ≤ 1 / (σ / 2) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h_invx1 : 20 / 31 ≤ 1 / (σ / 2 + 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have h_invx2 : 1 / (σ₁ / 2) ≤ 16 / 13 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hpi := log_pi_gt
  have hγ := eulerMascheroni_gt_half
  linarith

private lemma stechkin_nonzero_part_complex {σ y : ℝ} (hσ : 1 < σ) (hσu : σ ≤ 11 / 10) (hy : 4 ≤ y) :
    let σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
    let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    let s₁ : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
    ((1 / (s - 1)).re + (1 / s).re - Real.log Real.pi / 2 + (Complex.digamma (s / 2)).re / 2) -
      (4 / 9 : ℝ) * ((1 / (s₁ - 1)).re + (1 / s₁).re - Real.log Real.pi / 2 +
        (Complex.digamma (s₁ / 2)).re / 2) ≤
      (5 / 18 : ℝ) * Real.log (y / (2 * Real.pi)) + 12 / y ^ 2 := by
  intro σ₁ s s₁
  have hy0 : 0 < y := by linarith
  have hσ₁_lo : 13 / 8 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_hi : σ₁ ≤ 37 / 20 := by dsimp [σ₁]; linarith
  -- Bound digamma(s/2) and digamma(s1/2) via digamma_stirling
  have hs_re : 0 < (s / 2).re := by simp [s]; linarith
  have hs_im : (s / 2).im = y / 2 := by simp [s]
  have hs_abs : 1 / 2 ≤ |(s / 2).im| := by rw [hs_im, abs_of_pos (by linarith)]; linarith
  have hst := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hs_re hs_abs
  have hs₁_re : 0 < (s₁ / 2).re := by simp [s₁]; linarith
  have hs₁_im : (s₁ / 2).im = y / 2 := by simp [s₁]
  have hs₁_abs : 1 / 2 ≤ |(s₁ / 2).im| := by rw [hs₁_im, abs_of_pos (by linarith)]; linarith
  have hst₁ := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundZeta23.StirlingVert.digamma_stirling hs₁_re hs₁_abs
  have hre_st : |(Complex.digamma (s / 2)).re - Real.log ‖s / 2‖ + ((1 / 2 : ℂ) / (s / 2)).re| ≤
      12 / y ^ 2 := by
    have h1 := Complex.abs_re_le_norm (Complex.digamma (s / 2) - Complex.log (s / 2) + (1 / 2 : ℂ) / (s / 2))
    have h2 : (Complex.digamma (s / 2) - Complex.log (s / 2) + (1 / 2 : ℂ) / (s / 2)).re =
        (Complex.digamma (s / 2)).re - Real.log ‖s / 2‖ + ((1 / 2 : ℂ) / (s / 2)).re := by
      simp [Complex.log_re]
    rw [← h2]
    refine h1.trans (hst.trans_eq ?_)
    rw [hs_im]; ring
  have hre_st₁ : |(Complex.digamma (s₁ / 2)).re - Real.log ‖s₁ / 2‖ + ((1 / 2 : ℂ) / (s₁ / 2)).re| ≤
      12 / y ^ 2 := by
    have h1 := Complex.abs_re_le_norm (Complex.digamma (s₁ / 2) - Complex.log (s₁ / 2) + (1 / 2 : ℂ) / (s₁ / 2))
    have h2 : (Complex.digamma (s₁ / 2) - Complex.log (s₁ / 2) + (1 / 2 : ℂ) / (s₁ / 2)).re =
        (Complex.digamma (s₁ / 2)).re - Real.log ‖s₁ / 2‖ + ((1 / 2 : ℂ) / (s₁ / 2)).re := by
      simp [Complex.log_re]
    rw [← h2]
    refine h1.trans (hst₁.trans_eq ?_)
    rw [hs₁_im]; ring
  have hnorm_s : ‖s / 2‖ ^ 2 = (σ ^ 2 + y ^ 2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
  have hlog_s : Real.log ‖s / 2‖ ≤ Real.log (y / 2) + 1 / y ^ 2 := by
    have hnpos : 0 < ‖s / 2‖ := by
      rw [norm_pos_iff]; intro h; rw [h] at hs_re; simp at hs_re
    have h1 : Real.log ‖s / 2‖ = (1 / 2 : ℝ) * Real.log (‖s / 2‖ ^ 2) := by
      rw [Real.log_pow]; ring
    rw [h1, hnorm_s]
    have h2 : (σ ^ 2 + y ^ 2) / 4 = (y / 2) ^ 2 * (1 + σ ^ 2 / y ^ 2) := by
      field_simp [hy0.ne']; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have h3 : Real.log (1 + σ ^ 2 / y ^ 2) ≤ σ ^ 2 / y ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + σ ^ 2 / y ^ 2 by positivity)]
    have h4 : σ ^ 2 / y ^ 2 ≤ 2 / y ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    have h4' : (1 / 2 : ℝ) * (2 / y ^ 2) = 1 / y ^ 2 := by ring
    linarith
  have hlog_s₁ : Real.log (y / 2) ≤ Real.log ‖s₁ / 2‖ := by
    apply Real.log_le_log (by positivity)
    have h1 := Complex.abs_im_le_norm (s₁ / 2)
    rw [hs₁_im, abs_of_pos (by linarith)] at h1
    exact h1
  have hhalf_s : 0 ≤ ((1 / 2 : ℂ) / (s / 2)).re := by
    rw [show (1 / 2 : ℂ) / (s / 2) = 1 / s by ring, one_div, Complex.inv_re]
    have hre : s.re = σ := by simp [s]
    rw [hre]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg s)
  have hhalf_s₁ : ((1 / 2 : ℂ) / (s₁ / 2)).re ≤ 2 / y ^ 2 := by
    rw [show (1 / 2 : ℂ) / (s₁ / 2) = 1 / s₁ by ring, one_div, Complex.inv_re]
    have hns : y ^ 2 ≤ Complex.normSq s₁ := by
      rw [Complex.normSq_apply]; simp [s₁]; nlinarith
    have hre1 : s₁.re = σ₁ := by simp [s₁]
    rw [hre1]
    calc σ₁ / Complex.normSq s₁ ≤ σ₁ / y ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hns
      _ ≤ 2 / y ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hd_hi : (Complex.digamma (s / 2)).re ≤ Real.log (y / 2) + 13 / y ^ 2 := by
    have h1 := (abs_le.mp hre_st).2
    have heq : 12 / y ^ 2 + 1 / y ^ 2 = 13 / y ^ 2 := by ring
    linarith [hlog_s, hhalf_s, heq]
  have hd_lo : Real.log (y / 2) - 14 / y ^ 2 ≤ (Complex.digamma (s₁ / 2)).re := by
    have h1 := (abs_le.mp hre_st₁).1
    have heq : 12 / y ^ 2 + 2 / y ^ 2 = 14 / y ^ 2 := by ring
    linarith [hlog_s₁, hhalf_s₁, heq]
  have hinv_s1 : (1 / (s - 1)).re ≤ 1 / (5 * y ^ 2) := by
    rw [one_div, Complex.inv_re]
    have hre : (s - 1).re = σ - 1 := by simp [s]
    have hns : y ^ 2 ≤ Complex.normSq (s - 1) := by
      rw [Complex.normSq_apply]; simp [s]; nlinarith
    rw [hre]
    calc (σ - 1) / Complex.normSq (s - 1) ≤ (σ - 1) / y ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hns
      _ ≤ (1 / 5 : ℝ) / y ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (5 * y ^ 2) := by ring
  have hinv_s : (1 / s).re ≤ 11 / (10 * y ^ 2) := by
    rw [one_div, Complex.inv_re]
    have hre : s.re = σ := by simp [s]
    have hns : y ^ 2 ≤ Complex.normSq s := by
      rw [Complex.normSq_apply]; simp [s]; nlinarith
    rw [hre]
    calc σ / Complex.normSq s ≤ σ / y ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hns
      _ ≤ (11 / 10 : ℝ) / y ^ 2 := div_le_div_of_nonneg_right hσu (by positivity)
      _ = 11 / (10 * y ^ 2) := by ring
  have hinv_s1'_nn : 0 ≤ (1 / (s₁ - 1)).re := by
    rw [one_div, Complex.inv_re]
    have hre : (s₁ - 1).re = σ₁ - 1 := by simp [s₁]
    rw [hre]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hinv_s'_nn : 0 ≤ (1 / s₁).re := by
    rw [one_div, Complex.inv_re]
    have hre : s₁.re = σ₁ := by simp [s₁]
    rw [hre]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  have hlog_eq : Real.log (y / (2 * Real.pi)) = Real.log (y / 2) - Real.log Real.pi := by
    rw [show y / (2 * Real.pi) = (y / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
  rw [hlog_eq]
  have hy2 : 0 < 1 / y ^ 2 := by positivity
  linarith [show 1 / (5 * y ^ 2) = (1 / 5 : ℝ) * (1 / y ^ 2) by ring,
    show 11 / (10 * y ^ 2) = (11 / 10 : ℝ) * (1 / y ^ 2) by ring,
    show 13 / y ^ 2 = 13 * (1 / y ^ 2) by ring,
    show 14 / y ^ 2 = 14 * (1 / y ^ 2) by ring,
    show 12 / y ^ 2 = 12 * (1 / y ^ 2) by ring]

private lemma stechkin_kge2_upper {σ y : ℝ} (hσ : 1 < σ) (hσu : σ ≤ 11 / 10) (hy : 4 ≤ y) :
    let σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
    negLogDerivZetaRe ((σ : ℂ) + (y : ℂ) * Complex.I) -
      (4 / 9 : ℝ) * negLogDerivZetaRe ((σ₁ : ℂ) + (y : ℂ) * Complex.I) ≤
      (5 / 18 : ℝ) * Real.log (y / (2 * Real.pi)) + 12 / y ^ 2 := by
  intro σ₁
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set s₁ : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have h1 := negLogDerivZetaRe_hasSum (s := s) (by simp [s]; linarith)
  have h2 := negLogDerivZetaRe_hasSum (s := s₁) (by simp [s₁]; linarith)
  have hsub := h1.sub (h2.mul_left (4 / 9 : ℝ))
  have hnn : 0 ≤ (((1 / (s - 1)).re + (1 / s).re - Real.log Real.pi / 2 +
        (Complex.digamma (s / 2)).re / 2 - negLogDerivZetaRe s) -
      (4 / 9 : ℝ) * ((1 / (s₁ - 1)).re + (1 / s₁).re - Real.log Real.pi / 2 +
        (Complex.digamma (s₁ / 2)).re / 2 - negLogDerivZetaRe s₁)) := by
    apply hsub.nonneg
    intro z
    obtain ⟨hz0, hz1⟩ := SchoenfeldRH.riemannXi_zero_re_mem z.property
    have hsre : s.re = σ := by simp [s]
    have hs₁re : s₁.re = σ₁ := by simp [s₁]
    have hsim : s.im = y := by simp [s]
    have hs₁im : s₁.im = y := by simp [s₁]
    rw [hsre, hs₁re, hsim, hs₁im]
    have hsp := stechkin_pair_nonneg hσ hz0 hz1 (u := y - (z : ℂ).im)
    have hord : 0 ≤ (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2 := by positivity
    have : ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ (z : ℂ).re (y - (z : ℂ).im) -
        (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ₁ (z : ℂ).re (y - (z : ℂ).im)) =
        ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          (Fpair σ (z : ℂ).re (y - (z : ℂ).im) - (4 / 9 : ℝ) * Fpair σ₁ (z : ℂ).re (y - (z : ℂ).im)) := by
      ring
    rw [this]
    exact mul_nonneg hord hsp
  have hnz := stechkin_nonzero_part_complex hσ hσu hy
  linarith

private lemma stechkin_k1_upper {σ : ℝ} {ρ : ℂ} (hσ : 1 < σ) (hσu : σ ≤ 11 / 10)
    (hβ0 : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) (hy : 4 ≤ ρ.im) (hxi : Complex.riemannXi ρ = 0) :
    let σ₁ : ℝ := (9 / 4 : ℝ) * σ - 5 / 8
    negLogDerivZetaRe ((σ : ℂ) + (ρ.im : ℂ) * Complex.I) -
      (4 / 9 : ℝ) * negLogDerivZetaRe ((σ₁ : ℂ) + (ρ.im : ℂ) * Complex.I) ≤
      (5 / 18 : ℝ) * Real.log (ρ.im / (2 * Real.pi)) + 12 / ρ.im ^ 2 -
        1 / (σ - ρ.re) + 1 / 5 := by
  intro σ₁
  set y : ℝ := ρ.im
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set s₁ : ℂ := (σ₁ : ℂ) + (y : ℂ) * Complex.I
  have hσ₁ : 1 < σ₁ := by dsimp [σ₁]; linarith
  have h1 := negLogDerivZetaRe_hasSum (s := s) (by simp [s]; linarith)
  have h2 := negLogDerivZetaRe_hasSum (s := s₁) (by simp [s₁]; linarith)
  have hsub := h1.sub (h2.mul_left (4 / 9 : ℝ))
  let z1 : {w : ℂ // Complex.riemannXi w = 0} := ⟨ρ, hxi⟩
  let z2 : {w : ℂ // Complex.riemannXi w = 0} :=
    ⟨1 - star ρ, by rw [Complex.riemannXi_one_sub, riemannXi_conj, hxi, star_zero]⟩
  have hne : z1 ≠ z2 := by
    intro h
    have hre := congrArg (fun w : {w : ℂ // Complex.riemannXi w = 0} => (w : ℂ).re) h
    simp only [z1, z2, Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  have hterm_nn : ∀ z : {w : ℂ // Complex.riemannXi w = 0},
      0 ≤ ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair s.re (z : ℂ).re (s.im - (z : ℂ).im) -
        (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair s₁.re (z : ℂ).re (s₁.im - (z : ℂ).im)) := by
    intro z
    obtain ⟨hz0, hz1⟩ := SchoenfeldRH.riemannXi_zero_re_mem z.property
    have hsre : s.re = σ := by simp [s]
    have hs₁re : s₁.re = σ₁ := by simp [s₁]
    have hsim : s.im = y := by simp [s]
    have hs₁im : s₁.im = y := by simp [s₁]
    rw [hsre, hs₁re, hsim, hs₁im]
    have hsp := stechkin_pair_nonneg hσ hz0 hz1 (u := y - (z : ℂ).im)
    have hord : 0 ≤ (analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2 := by positivity
    have : ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ (z : ℂ).re (y - (z : ℂ).im) -
        (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          Fpair σ₁ (z : ℂ).re (y - (z : ℂ).im)) =
        ((analyticOrderNatAt Complex.riemannXi (z : ℂ) : ℝ) / 2) *
          (Fpair σ (z : ℂ).re (y - (z : ℂ).im) - (4 / 9 : ℝ) * Fpair σ₁ (z : ℂ).re (y - (z : ℂ).im)) := by
      ring
    rw [this]
    exact mul_nonneg hord hsp
  have hfin := hsub.summable.sum_le_tsum ({z1, z2} : Finset _) (fun z _ => hterm_nn z)
  rw [hsub.tsum_eq, Finset.sum_pair hne] at hfin
  have hval1 : ((analyticOrderNatAt Complex.riemannXi (z1 : ℂ) : ℝ) / 2) *
        Fpair s.re (z1 : ℂ).re (s.im - (z1 : ℂ).im) -
      (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z1 : ℂ) : ℝ) / 2) *
        Fpair s₁.re (z1 : ℂ).re (s₁.im - (z1 : ℂ).im)) =
      ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) / 2) *
        (Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0) := by
    have : s.re = σ ∧ s₁.re = σ₁ ∧ s.im = y ∧ s₁.im = y := by simp [s, s₁]
    rcases this with ⟨r1, r2, r3, r4⟩
    simp only [z1, r1, r2, r3, r4, sub_self, y]; ring
  have hval2 : ((analyticOrderNatAt Complex.riemannXi (z2 : ℂ) : ℝ) / 2) *
        Fpair s.re (z2 : ℂ).re (s.im - (z2 : ℂ).im) -
      (4 / 9 : ℝ) * (((analyticOrderNatAt Complex.riemannXi (z2 : ℂ) : ℝ) / 2) *
        Fpair s₁.re (z2 : ℂ).re (s₁.im - (z2 : ℂ).im)) =
      ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) / 2) *
        (Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0) := by
    have : s.re = σ ∧ s₁.re = σ₁ ∧ s.im = y ∧ s₁.im = y := by simp [s, s₁]
    rcases this with ⟨r1, r2, r3, r4⟩
    have hord2 : analyticOrderNatAt Complex.riemannXi (1 - star ρ) =
        analyticOrderNatAt Complex.riemannXi ρ := analyticOrderNatAt_one_sub_star_eq ρ
    have hre2 : (1 - star ρ).re = 1 - ρ.re := by simp
    have him2 : (1 - star ρ).im = ρ.im := by simp
    have hfp2 : ∀ τ : ℝ, Fpair τ (1 - ρ.re) 0 = Fpair τ ρ.re 0 := by
      intro τ; unfold Fpair; ring_nf
    simp only [z2, r1, r2, r3, r4, hord2, hre2, him2, sub_self, y, hfp2]; ring
  rw [hval1, hval2] at hfin
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt Complex.riemannXi ρ : ℝ) := by
    exact_mod_cast riemannXi_zero_order_pos hxi
  have hsp0 := stechkin_pair_nonneg hσ (by linarith : 0 < ρ.re) hβ1 (u := 0)
  have hlower_pair : Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0 ≤
      ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) / 2) *
        (Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0) +
      ((analyticOrderNatAt Complex.riemannXi ρ : ℝ) / 2) *
        (Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0) := by
    nlinarith
  have hfp_expand : Fpair σ ρ.re 0 - (4 / 9 : ℝ) * Fpair σ₁ ρ.re 0 ≥
      1 / (σ - ρ.re) - 1 / 5 := by
    unfold Fpair
    have hd1 : (σ - ρ.re) / ((σ - ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ - ρ.re) := by
      have : σ - ρ.re ≠ 0 := by linarith
      rw [zero_pow (by norm_num), add_zero]; field_simp [this]
    have hd2 : (σ - 1 + ρ.re) / ((σ - 1 + ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ - 1 + ρ.re) := by
      have : σ - 1 + ρ.re ≠ 0 := by linarith
      rw [zero_pow (by norm_num), add_zero]; field_simp [this]
    have hd3 : (σ₁ - ρ.re) / ((σ₁ - ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ₁ - ρ.re) := by
      have : σ₁ - ρ.re ≠ 0 := by dsimp [σ₁]; linarith
      rw [zero_pow (by norm_num), add_zero]; field_simp [this]
    have hd4 : (σ₁ - 1 + ρ.re) / ((σ₁ - 1 + ρ.re) ^ 2 + 0 ^ 2) = 1 / (σ₁ - 1 + ρ.re) := by
      have : σ₁ - 1 + ρ.re ≠ 0 := by dsimp [σ₁]; linarith
      rw [zero_pow (by norm_num), add_zero]; field_simp [this]
    rw [hd1, hd2, hd3, hd4]
    have hσ₁_lo : 13 / 8 < σ₁ := by dsimp [σ₁]; linarith
    have hb1 : 10 / 11 ≤ 1 / (σ - 1 + ρ.re) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hb2 : 1 / (σ₁ - ρ.re) ≤ 8 / 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hb3 : 1 / (σ₁ - 1 + ρ.re) ≤ 8 / 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hnz := stechkin_nonzero_part_complex hσ hσu hy
  linarith

/-- Master Stechkin inequality for any critical-strip zero with Im(rho) >= 4. -/
private lemma stechkin_master_ineq {σ : ℝ} {ρ : ℂ} (hσ : 1 < σ) (hσu : σ ≤ 11 / 10)
    (hβ0 : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) (hy : 4 ≤ ρ.im) (hxi : Complex.riemannXi ρ = 0) :
    (10507 / 2500 : ℝ) / (σ - ρ.re) ≤
      (1233 / 500 : ℝ) / (σ - 1) + (2231 / 1000 : ℝ) * Real.log ρ.im - 332 / 100 +
        97 / ρ.im ^ 2 := by
  have hcomb := stechkin_combination_nonneg hσ (t := ρ.im)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hcomb
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    Complex.ofReal_zero, zero_mul, add_zero, stechkinCoeff] at hcomb
  have hk0 := stechkin_k0_upper hσ hσu
  have hk1 := stechkin_k1_upper hσ hσu hβ0 hβ1 hy hxi
  have hk2 := stechkin_kge2_upper hσ hσu (y := 2 * ρ.im) (by linarith)
  have hk3 := stechkin_kge2_upper hσ hσu (y := 3 * ρ.im) (by linarith)
  have hk4 := stechkin_kge2_upper hσ hσu (y := 4 * ρ.im) (by linarith)
  have hcast : ∀ c : ℝ, ((c * ρ.im : ℝ) : ℂ) = (c : ℂ) * (ρ.im : ℂ) := by
    intro c; push_cast; ring
  have hy0 : 0 < ρ.im := by linarith
  have hpi0 : 0 < 2 * Real.pi := by positivity
  have hl1 : Real.log (ρ.im / (2 * Real.pi)) = Real.log ρ.im - Real.log (2 * Real.pi) :=
    Real.log_div hy0.ne' hpi0.ne'
  have hl2 : Real.log (2 * ρ.im / (2 * Real.pi)) = Real.log 2 + Real.log ρ.im - Real.log (2 * Real.pi) := by
    rw [Real.log_div (by positivity) hpi0.ne', Real.log_mul (by norm_num) hy0.ne']
  have hl3 : Real.log (3 * ρ.im / (2 * Real.pi)) = Real.log 3 + Real.log ρ.im - Real.log (2 * Real.pi) := by
    rw [Real.log_div (by positivity) hpi0.ne', Real.log_mul (by norm_num) hy0.ne']
  have hl4 : Real.log (4 * ρ.im / (2 * Real.pi)) = Real.log 4 + Real.log ρ.im - Real.log (2 * Real.pi) := by
    rw [Real.log_div (by positivity) hpi0.ne', Real.log_mul (by norm_num) hy0.ne']
  rw [hl1] at hk1
  rw [hl2] at hk2
  rw [hl3] at hk3
  rw [hl4] at hk4
  have h2p := log_two_pi_gt
  have h2 := log_two_lt
  have h3 := log_three_lt
  have h4 := log_four_lt
  have herr_inv : 0 < 1 / ρ.im ^ 2 := by positivity
  have he2 : 12 / (2 * ρ.im) ^ 2 = 3 * (1 / ρ.im ^ 2) := by ring
  have he3 : 12 / (3 * ρ.im) ^ 2 = (4 / 3 : ℝ) * (1 / ρ.im ^ 2) := by ring
  have he4 : 12 / (4 * ρ.im) ^ 2 = (3 / 4 : ℝ) * (1 / ρ.im ^ 2) := by ring
  have he1 : 12 / ρ.im ^ 2 = 12 * (1 / ρ.im ^ 2) := by ring
  have h97 : 97 / ρ.im ^ 2 = 97 * (1 / ρ.im ^ 2) := by ring
  rw [he1] at hk1
  rw [he2] at hk2
  rw [he3] at hk3
  rw [he4] at hk4
  rw [h97]
  dsimp only at hk1 hk2 hk3 hk4
  have hdiv1 : (10507 / 2500 : ℝ) / (σ - ρ.re) = (10507 / 2500 : ℝ) * (1 / (σ - ρ.re)) := by ring
  have hdiv2 : (1233 / 500 : ℝ) / (σ - 1) = (1233 / 500 : ℝ) * (1 / (σ - 1)) := by ring
  rw [hdiv1, hdiv2]
  linarith [hk0, hk1, hk2, hk3, hk4, hcomb]

/-- Algebraic optimization step for the zero-free region. -/
private lemma stechkin_optimize {β d M : ℝ} (hd0 : 0 < d) (hM0 : 0 < M) (hβ1 : β < 1)
    (hr : M * d = 3 / 4)
    (hineq : (10507 / 2500 : ℝ) / (d + (1 - β)) ≤ (1233 / 500 : ℝ) / d + M) :
    (2301 / 10000 : ℝ) / M ≤ 1 - β := by
  have hden1 : 0 < d + (1 - β) := by linarith
  have hrhs : (1233 / 500 : ℝ) / d + M = (1233 / 500 + 3 / 4) / d := by
    field_simp [hd0.ne']; linarith
  rw [hrhs] at hineq
  have h1 : (10507 / 2500 : ℝ) * d ≤ (1233 / 500 + 3 / 4) * (d + (1 - β)) := by
    have := (div_le_div_iff₀ hden1 hd0).mp hineq
    linarith
  have hd_eq : d = (3 / 4 : ℝ) / M := by
    rw [eq_div_iff hM0.ne']; linarith
  rw [hd_eq] at h1
  have h2 : ((10507 / 2500 : ℝ) - (1233 / 500 + 3 / 4)) * ((3 / 4 : ℝ) / M) ≤
      (1233 / 500 + 3 / 4) * (1 - β) := by linarith
  have hnum : (2301 / 10000 : ℝ) * (1233 / 500 + 3 / 4) ≤
      ((10507 / 2500 : ℝ) - (1233 / 500 + 3 / 4)) * (3 / 4 : ℝ) := by norm_num
  have hpos : (0 : ℝ) < 1233 / 500 + 3 / 4 := by norm_num
  have h3 : (2301 / 10000 : ℝ) / M * (1233 / 500 + 3 / 4) ≤
      (1233 / 500 + 3 / 4) * (1 - β) := by
    have : ((10507 / 2500 : ℝ) - (1233 / 500 + 3 / 4)) * ((3 / 4 : ℝ) / M) =
        (((10507 / 2500 : ℝ) - (1233 / 500 + 3 / 4)) * (3 / 4 : ℝ)) / M := by ring
    rw [this] at h2
    have h4 : (2301 / 10000 : ℝ) * (1233 / 500 + 3 / 4) / M ≤
        (((10507 / 2500 : ℝ) - (1233 / 500 + 3 / 4)) * (3 / 4 : ℝ)) / M :=
      div_le_div_of_nonneg_right hnum hM0.le
    linarith [show (2301 / 10000 : ℝ) / M * (1233 / 500 + 3 / 4) =
      (2301 / 10000 : ℝ) * (1233 / 500 + 3 / 4) / M by ring]
  nlinarith

/-- Zero-free region for large height: for all critical-strip zeros with |gamma| >= 400,
    1 - beta >= 1 / ((97/10) * (log |gamma| - 7/5)). -/
private lemma zero_free_region_high {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) (hy : 400 ≤ |ρ.im|) :
    1 / ((97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5)) ≤ 1 - ρ.re := by
  by_cases hhalf : ρ.re ≤ 1 / 2
  · have hlog : 5 < Real.log |ρ.im| := by
      have h5 : Real.exp 5 < 400 := by
        have h1e : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h5e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h5e]
        have : (3 : ℝ) ^ 5 = 243 := by norm_num
        nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le h1e 5]
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have hden : 2 ≤ (97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5) := by linarith
    have hdiv : 1 / ((97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  push Not at hhalf
  -- Reduce to Im(rho) >= 400 by conjugation symmetry
  wlog hpos : 0 ≤ ρ.im generalizing ρ
  · have hρ' : riemannZeta (star ρ) = 0 := by
      rw [Complex.star_def, riemannZeta_conj, hz, map_zero]
    have hre' : (star ρ).re = ρ.re := by simp
    have him' : (star ρ).im = -ρ.im := by simp
    have habs' : |(star ρ).im| = |ρ.im| := by rw [him', abs_neg]
    have hres := this (by rwa [hre']) (by rwa [hre']) hρ' (by rwa [habs']) (by rwa [hre'])
      (by rw [him']; linarith)
    rwa [hre', habs'] at hres
  have hy' : 400 ≤ ρ.im := by rwa [abs_of_nonneg hpos] at hy
  have hxi : Complex.riemannXi ρ = 0 :=
    (XiZetaOrder.zero_iff Complex.riemannXi
      (fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1)
      ρ ⟨h0, h1⟩).mp hz
  have hlog : 5 < Real.log ρ.im := by
    have h5 : Real.exp 5 < 400 := by
      have h1e : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h5e : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h5e]
      nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le h1e 5]
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith
  set M : ℝ := (2231 / 1000 : ℝ) * (Real.log ρ.im - 7 / 5)
  have hM : 8 < M := by dsimp [M]; linarith
  set d : ℝ := (3 / 4 : ℝ) / M
  have hd0 : 0 < d := by positivity
  have hdu : d ≤ 1 / 10 := by
    dsimp [d]; rw [div_le_iff₀ (by linarith)]; linarith
  set σ : ℝ := 1 + d
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hσu : σ ≤ 11 / 10 := by dsimp [σ]; linarith
  have hmast := stechkin_master_ineq hσ hσu hhalf h1 (by linarith) hxi
  have h97 : 97 / ρ.im ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hineq : (10507 / 2500 : ℝ) / (d + (1 - ρ.re)) ≤ (1233 / 500 : ℝ) / d + M := by
    have hsub1 : σ - ρ.re = d + (1 - ρ.re) := by dsimp [σ]; ring
    have hsub2 : σ - 1 = d := by dsimp [σ]; ring
    rw [hsub1, hsub2] at hmast
    dsimp [M] at *
    linarith
  have hopt := stechkin_optimize hd0 (by linarith) h1 (by dsimp [d]; field_simp [(by linarith : M ≠ 0)]) hineq
  rw [abs_of_nonneg hpos]
  refine le_trans ?_ hopt
  dsimp [M]
  have hpos_l : 0 < Real.log ρ.im - 7 / 5 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Zero-free region for moderate height: for all critical-strip zeros with |gamma| <= 405,
    1 - beta >= 1 / 100. -/
private lemma zero_free_region_low {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) (hy_hi : |ρ.im| ≤ 405) :
    (1 / 100 : ℝ) ≤ 1 - ρ.re := by
  by_cases hhalf : ρ.re ≤ 1 / 2
  · linarith
  push Not at hhalf
  have hy_lo : 4 ≤ |ρ.im| := zero_im_ge_four h0 h1 hz
  wlog hpos : 0 ≤ ρ.im generalizing ρ
  · have hρ' : riemannZeta (star ρ) = 0 := by
      rw [Complex.star_def, riemannZeta_conj, hz, map_zero]
    have hre' : (star ρ).re = ρ.re := by simp
    have him' : (star ρ).im = -ρ.im := by simp
    have habs' : |(star ρ).im| = |ρ.im| := by rw [him', abs_neg]
    have hres := this (by rwa [hre']) (by rwa [hre']) hρ' (by rwa [habs']) (by rwa [hre'])
      (by rwa [habs']) (by rw [him']; linarith)
    rwa [hre'] at hres
  have hy4 : 4 ≤ ρ.im := by rwa [abs_of_nonneg hpos] at hy_lo
  have hy405 : ρ.im ≤ 405 := by rwa [abs_of_nonneg hpos] at hy_hi
  have hxi : Complex.riemannXi ρ = 0 :=
    (XiZetaOrder.zero_iff Complex.riemannXi
      (fun _ hs0 hs1 => Complex.riemannXi_eq_mul_completedRiemannZeta hs0 hs1)
      ρ ⟨h0, h1⟩).mp hz
  have hlog : Real.log ρ.im ≤ 7 := by
    have h7 : (405 : ℝ) ≤ Real.exp 7 := by
      have h1e : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h7e : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h7e]
      have hp : (2.71 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h1e 7
      have hnum : (405 : ℝ) ≤ (2.71 : ℝ) ^ 7 := by norm_num
      linarith
    rw [Real.log_le_iff_le_exp (by linarith)]
    linarith
  set M : ℝ := 20
  set d : ℝ := (3 / 4 : ℝ) / M
  set σ : ℝ := 1 + d
  have hmast := stechkin_master_ineq (σ := σ) (by dsimp [σ, d, M]; norm_num)
    (by dsimp [σ, d, M]; norm_num) hhalf h1 hy4 hxi
  have h97 : 97 / ρ.im ^ 2 ≤ 97 / 16 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hineq : (10507 / 2500 : ℝ) / (d + (1 - ρ.re)) ≤ (1233 / 500 : ℝ) / d + M := by
    have hsub1 : σ - ρ.re = d + (1 - ρ.re) := by dsimp [σ]; ring
    have hsub2 : σ - 1 = d := by dsimp [σ]; ring
    rw [hsub1, hsub2] at hmast
    dsimp [M] at *
    linarith
  have hopt := stechkin_optimize (d := d) (M := M) (by dsimp [d, M]; norm_num)
    (by dsimp [M]; norm_num) h1 (by dsimp [d, M]; norm_num) hineq
  dsimp [M] at hopt
  linarith

/-! ### Section 2: Unconditional explicit Chebyshev bound for log x >= 4500 -/

private def psiSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

private def psi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

private lemma psi_upper_from_psi1 {x h : ℝ} (hx : 1 ≤ x) (hh : 0 < h) :
    h * psiSum x ≤ psi1 (x + h) - psi1 x := by
  have hfl : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + h⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hdiff : psi1 (x + h) - psi1 x =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊,
        ((x + h - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) := by
    unfold psi1
    rw [← Finset.sum_sdiff hsub]
    have hsub1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x + h - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h * ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    linarith
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x + h⌋₊ \ Finset.Icc 1 ⌊x⌋₊,
      ((x + h - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) := by
    apply Finset.sum_nonneg
    intro n hn
    have hmem := (Finset.mem_sdiff.mp hn).1
    have hle : (n : ℝ) ≤ x + h :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hmem).2) (Nat.floor_le (by linarith))
    exact mul_nonneg (by linarith) ArithmeticFunction.vonMangoldt_nonneg
  rw [hdiff]
  unfold psiSum
  rw [Finset.mul_sum]
  linarith

private lemma psi_lower_from_psi1 {x h : ℝ} (hxh : 1 ≤ x - h) (hh : 0 < h) :
    psi1 x - psi1 (x - h) ≤ h * psiSum x := by
  have hfl : ⌊x - h⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hsub : Finset.Icc 1 ⌊x - h⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.Icc_subset_Icc_right hfl
  have hdiff : psi1 x - psi1 (x - h) =
      (∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, h * ArithmeticFunction.vonMangoldt n) +
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊x - h⌋₊,
        ((x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) := by
    unfold psi1
    rw [← Finset.sum_sdiff hsub]
    have hsub1 : (∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, (x - h - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, h * ArithmeticFunction.vonMangoldt n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    linarith
  have hle_tail : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊x - h⌋₊,
      ((x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊x - h⌋₊,
        h * ArithmeticFunction.vonMangoldt n := by
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hmem).1
    have hgt : ⌊x - h⌋₊ < n := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hn1, Nat.le_of_not_lt hle⟩)
    have hlt : x - h < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
    exact mul_le_mul_of_nonneg_right (by linarith) ArithmeticFunction.vonMangoldt_nonneg
  have hsum_split : (∑ n ∈ Finset.Icc 1 ⌊x - h⌋₊, h * ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ \ Finset.Icc 1 ⌊x - h⌋₊, h * ArithmeticFunction.vonMangoldt n) =
      h * psiSum x := by
    unfold psiSum
    rw [Finset.mul_sum, add_comm, Finset.sum_sdiff hsub]
  linarith

private lemma zero_diff_bound_mvt {a b : ℝ} {ρ : ℂ} (ha : 0 < a) (hab : a < b)
    (hρ0 : 0 < ρ.re) (hρim : 4 ≤ |ρ.im|) :
    ‖((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1))‖ ≤
      b ^ ρ.re / |ρ.im| := by
  have hh : 0 < b - a := by linarith
  have hρ_ne : ρ ≠ 0 := by intro h; rw [h] at hρ0; simp at hρ0
  have hρ1_ne : ρ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (ρ + 1) / (ρ + 1)) ((t : ℂ) ^ ρ) t := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (ρ + 1)) ((ρ + 1) * (t : ℂ) ^ ρ) t := by
      have hev : (fun u : ℝ => (u : ℂ) ^ (ρ + 1)) =ᶠ[nhds t]
          (fun u : ℝ => Complex.exp (((Real.log u : ℝ) : ℂ) * (ρ + 1))) := by
        filter_upwards [lt_mem_nhds ht0] with u hu
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
          Complex.ofReal_log hu.le]
      have hd_log : HasDerivAt (fun u : ℝ => ((Real.log u : ℝ) : ℂ)) (((t⁻¹ : ℝ) : ℂ)) t :=
        (Real.hasDerivAt_log ht0.ne').ofReal_comp
      have hd_exp : HasDerivAt (fun u : ℝ => Complex.exp (((Real.log u : ℝ) : ℂ) * (ρ + 1)))
          (Complex.exp (((Real.log t : ℝ) : ℂ) * (ρ + 1)) * ((((t⁻¹ : ℝ) : ℂ)) * (ρ + 1))) t :=
        (hd_log.mul_const (ρ + 1)).cexp
      refine (hd_exp.congr_of_eventuallyEq hev).congr_deriv ?_
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      rw [Complex.ofReal_log ht0.le, ← Complex.cpow_def_of_ne_zero htne,
        Complex.cpow_add _ _ htne, Complex.cpow_one, Complex.ofReal_inv]
      field_simp [htne]
    have h2 := h1.div_const (ρ + 1)
    rwa [mul_div_cancel_left₀ _ hρ1_ne] at h2
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ρ) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab.le]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((Complex.continuousAt_ofReal_cpow_const t ρ (Or.inr ht0.ne')).continuousWithinAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnorm_int : ‖((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1)‖ ≤ (b - a) * b ^ ρ.re := by
    rw [sub_div, ← hftc]
    have hbnd : ∀ t ∈ Set.uIoc a b, ‖(t : ℂ) ^ ρ‖ ≤ b ^ ρ.re := by
      intro t ht
      rw [Set.uIoc_of_le hab.le] at ht
      have ht0 : 0 < t := lt_trans ha ht.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      exact Real.rpow_le_rpow ht0.le ht.2 hρ0.le
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hbnd
    simpa [abs_of_pos hh, mul_comm] using hni
  have hrew : ((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1)) =
      (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ) := by
    field_simp [Complex.ofReal_ne_zero.mpr hh.ne', hρ_ne, hρ1_ne]
  rw [hrew, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have him_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have him_pos : 0 < |ρ.im| := by linarith
  calc ‖((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / (ρ + 1)‖ / ((b - a) * ‖ρ‖)
      ≤ ((b - a) * b ^ ρ.re) / ((b - a) * ‖ρ‖) :=
        div_le_div_of_nonneg_right hnorm_int (by positivity)
    _ = b ^ ρ.re / ‖ρ‖ := by rw [mul_div_mul_left _ _ hh.ne']
    _ ≤ b ^ ρ.re / |ρ.im| :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) him_pos him_le

private lemma zero_diff_bound_tri {a b : ℝ} {ρ : ℂ} (ha : 0 < a) (hab : a < b)
    (hρ0 : 0 < ρ.re) (hρim : 4 ≤ |ρ.im|) :
    ‖((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1))‖ ≤
      2 * b ^ (ρ.re + 1) / ((b - a) * |ρ.im| ^ 2) := by
  have hh : 0 < b - a := by linarith
  have hb0 : 0 < b := lt_trans ha hab
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hnum : ‖(b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)‖ ≤ 2 * b ^ (ρ.re + 1) := by
    calc ‖(b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)‖
        ≤ ‖(b : ℂ) ^ (ρ + 1)‖ + ‖(a : ℂ) ^ (ρ + 1)‖ := norm_sub_le _ _
      _ = b ^ (ρ.re + 1) + a ^ (ρ.re + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hb0, Complex.norm_cpow_eq_rpow_re_of_pos ha]
          simp
      _ ≤ b ^ (ρ.re + 1) + b ^ (ρ.re + 1) := by
          gcongr
      _ = 2 * b ^ (ρ.re + 1) := by ring
  have h1 : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
  have h2 : |ρ.im| ≤ ‖ρ + 1‖ := by
    have := Complex.abs_im_le_norm (ρ + 1)
    simpa using this
  have hden : (b - a) * |ρ.im| ^ 2 ≤ (b - a) * ‖ρ‖ * ‖ρ + 1‖ := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by linarith) (norm_nonneg _)) hh.le
  calc ‖(b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)‖ / ((b - a) * ‖ρ‖ * ‖ρ + 1‖)
      ≤ (2 * b ^ (ρ.re + 1)) / ((b - a) * ‖ρ‖ * ‖ρ + 1‖) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * b ^ (ρ.re + 1)) / ((b - a) * |ρ.im| ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma analyticOrderNatAt_zeta_star_eq {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt riemannZeta (star ρ) = analyticOrderNatAt riemannZeta ρ := by
  have hs0 : 0 < (star ρ).re := by simpa [Complex.star_def] using h0
  have hs1 : (star ρ).re < 1 := by simpa [Complex.star_def] using h1
  rw [XiZetaOrder.order_eq Complex.riemannXi
      (fun _ a b => Complex.riemannXi_eq_mul_completedRiemannZeta a b)
      Complex.differentiable_riemannXi (star ρ) ⟨hs0, hs1⟩,
    XiZetaOrder.order_eq Complex.riemannXi
      (fun _ a b => Complex.riemannXi_eq_mul_completedRiemannZeta a b)
      Complex.differentiable_riemannXi ρ ⟨h0, h1⟩]
  exact analyticOrderNatAt_star_eq Complex.differentiable_riemannXi riemannXi_conj
    ⟨1, by rw [SchoenfeldRH.riemannXi_one]; norm_num⟩ ρ

private lemma zero_sum_symm_both_signs {Z : Finset ℂ} {T A B : ℝ}
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0)
    (hA : 0 ≤ A) :
    (∑ ρ ∈ Z.filter (fun ρ => A < |ρ.im| ∧ |ρ.im| ≤ B),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) =
    2 * ∑ ρ ∈ Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B),
      (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  let S := Z.filter (fun ρ => A < |ρ.im| ∧ |ρ.im| ≤ B)
  let Spos := Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B)
  let Sneg := Z.filter (fun ρ => A < -ρ.im ∧ -ρ.im ≤ B)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have p1 := (Finset.mem_filter.mp h1).2.1
    have p2 := (Finset.mem_filter.mp h2).2.1
    linarith
  have hunion : S = Spos ∪ Sneg := by
    ext ρ
    simp only [S, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hmem, h1, h2⟩
      rcases le_or_gt 0 ρ.im with h | h
      · left; exact ⟨hmem, by rwa [abs_of_nonneg h] at h1, by rwa [abs_of_nonneg h] at h2⟩
      · right; exact ⟨hmem, by rwa [abs_of_neg h] at h1, by rwa [abs_of_neg h] at h2⟩
    · rintro (⟨hmem, h1, h2⟩ | ⟨hmem, h1, h2⟩)
      · have hp : 0 < ρ.im := by linarith
        exact ⟨hmem, by rwa [abs_of_pos hp], by rwa [abs_of_pos hp]⟩
      · have hn : ρ.im < 0 := by linarith
        exact ⟨hmem, by rwa [abs_of_neg hn], by rwa [abs_of_neg hn]⟩
  have hneg_eq : ∑ ρ ∈ Sneg, (analyticOrderNatAt riemannZeta ρ : ℝ) =
      ∑ ρ ∈ Spos, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    refine Finset.sum_bij (fun ρ _ => star ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hr0, hr1, him, hrz⟩ := (hZ ρ).mp hmem
      refine Finset.mem_filter.mpr ⟨(hZ (star ρ)).mpr ?_, ?_, ?_⟩
      · refine ⟨by simpa using hr0, by simpa using hr1, ?_, ?_⟩
        · simpa [Complex.star_def] using him
        · rw [Complex.star_def, riemannZeta_conj, hrz, map_zero]
      · simpa [Complex.star_def] using h1
      · simpa [Complex.star_def] using h2
    · intro a _ b _ hab
      simpa using congrArg star hab
    · intro ρ hρ
      obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hr0, hr1, him, hrz⟩ := (hZ ρ).mp hmem
      refine ⟨star ρ, Finset.mem_filter.mpr ⟨(hZ (star ρ)).mpr ?_, ?_, ?_⟩, by simp⟩
      · refine ⟨by simpa using hr0, by simpa using hr1, ?_, ?_⟩
        · simpa [Complex.star_def] using him
        · rw [Complex.star_def, riemannZeta_conj, hrz, map_zero]
      · simpa [Complex.star_def] using h1
      · simpa [Complex.star_def] using h2
    · intro ρ hρ
      obtain ⟨hr0, hr1, _, _⟩ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      exact_mod_cast (analyticOrderNatAt_zeta_star_eq hr0 hr1).symm
  change ∑ ρ ∈ S, _ = 2 * ∑ ρ ∈ Spos, _
  rw [hunion, Finset.sum_union hdisj, hneg_eq]
  ring

private lemma positive_zero_count_diff {Z : Finset ℂ} {T A B : ℝ}
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0)
    (hA3 : 3 ≤ A) (hAB : A < B) :
    (∑ ρ ∈ Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (B / (2 * Real.pi)) * Real.log (B / (2 * Real.pi * Real.exp 1)) -
      (A / (2 * Real.pi)) * Real.log (A / (2 * Real.pi * Real.exp 1)) +
      (2 / 10 : ℝ) * (Real.log B + Real.log A) + 10 := by
  obtain ⟨ZA, hZA, hbA⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit A hA3
  obtain ⟨ZB, hZB, hbB⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit B (by linarith)
  have hsubAB : ZA ⊆ ZB := by
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := (hZA s).mp hs
    exact (hZB s).mpr ⟨h1, h2, h3, by linarith, h5⟩
  have hsub_diff : Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B) ⊆ ZB \ ZA := by
    intro s hs
    obtain ⟨hm, ha, hb⟩ := Finset.mem_filter.mp hs
    obtain ⟨h1, h2, _, h5⟩ := (hZ s).mp hm
    refine Finset.mem_sdiff.mpr ⟨(hZB s).mpr ⟨h1, h2, by linarith, hb, h5⟩, ?_⟩
    intro hA_mem
    have := ((hZA s).mp hA_mem).2.2.2.1
    linarith
  have hsum_le : (∑ ρ ∈ Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (∑ ρ ∈ ZB, (analyticOrderNatAt riemannZeta ρ : ℝ)) -
      (∑ ρ ∈ ZA, (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
    have h1 : (∑ ρ ∈ Z.filter (fun ρ => A < ρ.im ∧ ρ.im ≤ B),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        ∑ ρ ∈ ZB \ ZA, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_diff (fun _ _ _ => Nat.cast_nonneg _)
    have h2 : (∑ ρ ∈ ZB \ ZA, (analyticOrderNatAt riemannZeta ρ : ℝ)) +
        (∑ ρ ∈ ZA, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ ρ ∈ ZB, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
      Finset.sum_sdiff hsubAB
    linarith
  have hB_hi : (∑ ρ ∈ ZB, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (B / (2 * Real.pi)) * Real.log (B / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
        (2 / 10 : ℝ) * Real.log B + 5 := by
    have := (abs_le.mp hbB).2
    push_cast at this
    linarith
  have hA_lo : (A / (2 * Real.pi)) * Real.log (A / (2 * Real.pi * Real.exp 1)) + 7 / 8 -
        ((2 / 10 : ℝ) * Real.log A + 5) ≤
      (∑ ρ ∈ ZA, (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
    have := (abs_le.mp hbA).1
    push_cast at this
    linarith
  linarith

/-! #### Numerical helpers for Section 2 and Section 3 -/

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 12841 / 10000 := by
  have hb := exp_bound_small (x := (1 / 4 : ℝ)) (by norm_num) 7 (by norm_num)
  refine hb.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_six_ge : (400 : ℝ) ≤ Real.exp 6 := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.718) h1 6
  have hnum : (400 : ℝ) ≤ (2.718 : ℝ) ^ 6 := by norm_num
  linarith

private lemma exp_six_le : Real.exp 6 ≤ 405 := by
  have h1 : Real.exp 1 ≤ 2.7183 := by linarith [Real.exp_one_lt_d9]
  have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h6]
  have hp := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
  have hnum : (2.7183 : ℝ) ^ 6 ≤ 405 := by norm_num
  linarith

private lemma low_zero_count {Z : Finset ℂ} {T : ℝ}
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0) :
    (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ 440 := by
  have hsymm : (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      (∑ ρ ∈ Z.filter (fun ρ => 0 < |ρ.im| ∧ |ρ.im| ≤ Real.exp 6),
        (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ρ
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hle⟩
      obtain ⟨h0, h1, _, hrz⟩ := (hZ ρ).mp hm
      have h4 := zero_im_ge_four h0 h1 hrz
      exact ⟨hm, by linarith, hle⟩
    · rintro ⟨hm, _, hle⟩; exact ⟨hm, hle⟩
  rw [hsymm, zero_sum_symm_both_signs hZ le_rfl]
  have he6_3 : 3 ≤ Real.exp 6 := by linarith [exp_six_ge]
  obtain ⟨Z6, hZ6, hb6⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (Real.exp 6) he6_3
  have hsub : Z.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ Real.exp 6) ⊆ Z6 := by
    intro s hs
    obtain ⟨hm, hp, hle⟩ := Finset.mem_filter.mp hs
    obtain ⟨h0, h1, _, hrz⟩ := (hZ s).mp hm
    exact (hZ6 s).mpr ⟨h0, h1, hp, hle, hrz⟩
  have hsum_le : (∑ ρ ∈ Z.filter (fun ρ => 0 < ρ.im ∧ ρ.im ≤ Real.exp 6),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      ∑ ρ ∈ Z6, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have hhi := (abs_le.mp hb6).2
  push_cast at hhi
  have hlog_eq : Real.log (Real.exp 6 / (2 * Real.pi * Real.exp 1)) = 6 - (Real.log (2 * Real.pi) + 1) := by
    rw [Real.log_div (Real.exp_pos 6).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog_eq, Real.log_exp] at hhi
  have h2p := log_two_pi_gt
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he6 := exp_six_le
  have hfrac : Real.exp 6 / (2 * Real.pi) ≤ 405 / (2 * 3.1415) := by
    apply div_le_div₀ (by norm_num) he6 (by norm_num) (by linarith)
  have hmain : (Real.exp 6 / (2 * Real.pi)) * (6 - (Real.log (2 * Real.pi) + 1)) ≤
      (405 / (2 * 3.1415)) * (6 - (183 / 100 + 1)) := by
    have hfac1 : 0 ≤ Real.exp 6 / (2 * Real.pi) := by positivity
    have hfac2 : 6 - (Real.log (2 * Real.pi) + 1) ≤ 6 - (183 / 100 + 1) := by linarith
    have hfac3 : (0 : ℝ) ≤ 6 - (183 / 100 + 1) := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_left hfac2 hfac1) (mul_le_mul_of_nonneg_right hfrac hfac3)
  linarith

private lemma shell_zero_count_quarter {Z : Finset ℂ} {T : ℝ}
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ riemannZeta s = 0)
    {k : ℕ} (hk : 24 ≤ k) :
    let uA : ℝ := (k : ℝ) / 4
    let uB : ℝ := ((k : ℝ) + 1) / 4
    (∑ ρ ∈ Z.filter (fun ρ => Real.exp uA < |ρ.im| ∧ |ρ.im| ≤ Real.exp uB),
      (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (91 / 1000 : ℝ) * uB * Real.exp uA := by
  intro uA uB
  have huA6 : 6 ≤ uA := by
    dsimp [uA]
    have : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have huB_eq : uB = uA + 1 / 4 := by dsimp [uA, uB]; ring
  have hA_ge : 400 ≤ Real.exp uA := le_trans exp_six_ge (Real.exp_le_exp.mpr huA6)
  have hA3 : 3 ≤ Real.exp uA := by linarith
  have hAB : Real.exp uA < Real.exp uB := Real.exp_lt_exp.mpr (by linarith)
  rw [zero_sum_symm_both_signs hZ (Real.exp_pos uA).le]
  have hdiff := positive_zero_count_diff hZ hA3 hAB
  have hB_eq : Real.exp uB = Real.exp uA * Real.exp (1 / 4 : ℝ) := by
    rw [huB_eq, Real.exp_add]
  have hlogA : Real.log (Real.exp uA / (2 * Real.pi * Real.exp 1)) = uA - (Real.log (2 * Real.pi) + 1) := by
    rw [Real.log_div (Real.exp_pos uA).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have hlogB : Real.log (Real.exp uB / (2 * Real.pi * Real.exp 1)) = uB - (Real.log (2 * Real.pi) + 1) := by
    rw [Real.log_div (Real.exp_pos uB).ne' (by positivity), Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlogA, hlogB, Real.log_exp, Real.log_exp, hB_eq] at hdiff
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hinv_pi : 1 / Real.pi ≤ 10000 / 31415 := by
    rw [div_le_div_iff₀ Real.pi_pos (by norm_num)]; linarith
  have h2p := log_two_pi_gt
  have heq := exp_quarter_le
  have huB_sub : 0 ≤ uB - (Real.log (2 * Real.pi) + 1) := by
    have hlog2p_lt : Real.log (2 * Real.pi) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]
      have h2e : (7.3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2' : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2']; nlinarith
      linarith [Real.pi_lt_d4]
    linarith
  have hmain_id :
      2 * ((Real.exp uA * Real.exp (1 / 4 : ℝ) / (2 * Real.pi)) * (uB - (Real.log (2 * Real.pi) + 1)) -
        (Real.exp uA / (2 * Real.pi)) * (uA - (Real.log (2 * Real.pi) + 1))) =
      Real.exp uA * (1 / Real.pi) *
        ((Real.exp (1 / 4 : ℝ) - 1) * (uB - (Real.log (2 * Real.pi) + 1)) + 1 / 4) := by
    rw [huB_eq]; ring
  have hmain_ub :
      Real.exp uA * (1 / Real.pi) *
        ((Real.exp (1 / 4 : ℝ) - 1) * (uB - (Real.log (2 * Real.pi) + 1)) + 1 / 4) ≤
      Real.exp uA * (10000 / 31415 : ℝ) *
        ((2841 / 10000 : ℝ) * (uB - 283 / 100) + 1 / 4) := by
    have heA0 : 0 ≤ Real.exp uA := (Real.exp_pos uA).le
    have hbr1 : (Real.exp (1 / 4 : ℝ) - 1) * (uB - (Real.log (2 * Real.pi) + 1)) ≤
        (2841 / 10000 : ℝ) * (uB - 283 / 100) := by
      have h1 : Real.exp (1 / 4 : ℝ) - 1 ≤ 2841 / 10000 := by linarith
      have h2 : 0 ≤ Real.exp (1 / 4 : ℝ) - 1 := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have h3 : uB - (Real.log (2 * Real.pi) + 1) ≤ uB - 283 / 100 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left h3 h2) (mul_le_mul_of_nonneg_right h1 (by linarith))
    have hbr2 : (Real.exp (1 / 4 : ℝ) - 1) * (uB - (Real.log (2 * Real.pi) + 1)) + 1 / 4 ≤
        (2841 / 10000 : ℝ) * (uB - 283 / 100) + 1 / 4 := by linarith
    have hbr_nn : 0 ≤ (2841 / 10000 : ℝ) * (uB - 283 / 100) + 1 / 4 := by linarith
    have hstep1 := mul_le_mul_of_nonneg_left hbr2 (mul_nonneg heA0 (by positivity : (0 : ℝ) ≤ 1 / Real.pi))
    have hstep2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_pi heA0) hbr_nn
    exact hstep1.trans hstep2
  -- Tail error 2 * (0.2 * (uB + uA) + 10) <= (25 / 400) * Real.exp uA
  have herr_ub : 2 * ((2 / 10 : ℝ) * (uB + uA) + 10) ≤ (25 / 400 : ℝ) * Real.exp uA := by
    have hexp_lin : 1 + (uA - 6) ≤ Real.exp (uA - 6) := by linarith [Real.add_one_le_exp (uA - 6)]
    have hexp_split : Real.exp uA = Real.exp 6 * Real.exp (uA - 6) := by
      rw [← Real.exp_add]; congr 1; ring
    have heA_lin : 400 * (uA - 5) ≤ Real.exp uA := by
      rw [hexp_split]
      have h1 : 400 * (1 + (uA - 6)) ≤ Real.exp 6 * Real.exp (uA - 6) :=
        mul_le_mul exp_six_ge hexp_lin (by linarith) (Real.exp_pos 6).le
      linarith
    linarith
  have hcomb : Real.exp uA * (10000 / 31415 : ℝ) * ((2841 / 10000 : ℝ) * (uB - 283 / 100) + 1 / 4) +
      (25 / 400 : ℝ) * Real.exp uA ≤ (91 / 1000 : ℝ) * uB * Real.exp uA := by
    have heA_pos : 0 < Real.exp uA := Real.exp_pos uA
    have hcoeff : (10000 / 31415 : ℝ) * ((2841 / 10000 : ℝ) * (uB - 283 / 100) + 1 / 4) + 25 / 400 ≤
        (91 / 1000 : ℝ) * uB := by linarith
    nlinarith
  rw [hB_eq]
  linarith

private lemma sq_exp_mono {s0 s a : ℝ} (hs0 : 0 < s0) (hs : s0 ≤ s) (ha : 2 / s0 ≤ a) :
    s ^ 2 * Real.exp (-a * s) ≤ s0 ^ 2 * Real.exp (-a * s0) := by
  set t : ℝ := s - s0
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have h1 : 1 + t / s0 ≤ Real.exp (t / s0) := by linarith [Real.add_one_le_exp (t / s0)]
  have h2 : (1 + t / s0) ^ 2 ≤ Real.exp (2 * t / s0) := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t / s0) h1 2
    rw [← Real.exp_nat_mul] at hsq
    simpa [show (2 : ℝ) * (t / s0) = 2 * t / s0 by ring] using hsq
  have h3 : Real.exp (2 * t / s0) ≤ Real.exp (a * t) := by
    apply Real.exp_le_exp.mpr
    have : 2 * t / s0 = (2 / s0) * t := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right ha ht
  have hs_eq : s = s0 * (1 + t / s0) := by dsimp [t]; field_simp [hs0.ne']; ring
  have hexp_eq : Real.exp (-a * s) = Real.exp (-a * s0) * Real.exp (-(a * t)) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  rw [hexp_eq, hs_eq, mul_pow]
  have hprod : (1 + t / s0) ^ 2 * Real.exp (-(a * t)) ≤ 1 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (a * t) := Real.exp_pos _
    rw [mul_inv_le_iff₀ hpos, one_mul]
    exact h2.trans h3
  have hpos2 : 0 ≤ s0 ^ 2 * Real.exp (-a * s0) := by positivity
  calc s0 ^ 2 * (1 + t / s0) ^ 2 * (Real.exp (-a * s0) * Real.exp (-(a * t)))
      = (s0 ^ 2 * Real.exp (-a * s0)) * ((1 + t / s0) ^ 2 * Real.exp (-(a * t))) := by ring
    _ ≤ (s0 ^ 2 * Real.exp (-a * s0)) * 1 := mul_le_mul_of_nonneg_left hprod hpos2
    _ = s0 ^ 2 * Real.exp (-a * s0) := mul_one _

private lemma lin_exp_mono {s0 s a : ℝ} (hs0 : 0 < s0) (hs : s0 ≤ s) (ha : 1 / s0 ≤ a) :
    s * Real.exp (-a * s) ≤ s0 * Real.exp (-a * s0) := by
  set t : ℝ := s - s0
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have h1 : 1 + t / s0 ≤ Real.exp (a * t) := by
    refine le_trans (by linarith [Real.add_one_le_exp (t / s0)]) (Real.exp_le_exp.mpr ?_)
    have : t / s0 = (1 / s0) * t := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right ha ht
  have hs_eq : s = s0 * (1 + t / s0) := by dsimp [t]; field_simp [hs0.ne']; ring
  have hexp_eq : Real.exp (-a * s) = Real.exp (-a * s0) * Real.exp (-(a * t)) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  rw [hexp_eq, hs_eq]
  have hprod : (1 + t / s0) * Real.exp (-(a * t)) ≤ 1 := by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1
  have hpos2 : 0 ≤ s0 * Real.exp (-a * s0) := by positivity
  calc s0 * (1 + t / s0) * (Real.exp (-a * s0) * Real.exp (-(a * t)))
      = (s0 * Real.exp (-a * s0)) * ((1 + t / s0) * Real.exp (-(a * t))) := by ring
    _ ≤ (s0 * Real.exp (-a * s0)) * 1 := mul_le_mul_of_nonneg_left hprod hpos2
    _ = s0 * Real.exp (-a * s0) := mul_one _

private lemma exp_lower_pow8 {u c B : ℝ} (_hu : 0 ≤ u) (hc0 : 0 ≤ c) (huc : c ≤ Real.exp u)
    (hB : B ≤ c ^ 8) : B ≤ Real.exp (8 * u) := by
  rw [show (8 : ℝ) * u = ((8 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul]
  exact hB.trans (pow_le_pow_left₀ hc0 huc 8)

private lemma exp_neg_zA_le :
    Real.exp (-(717 / 10000 : ℝ) * (6708 / 100) - 1776 / 1000) ≤ 14 / 10000 := by
  have hval : (717 / 10000 : ℝ) * (6708 / 100) + 1776 / 1000 = 8 * (6585636 / 8000000 : ℝ) := by norm_num
  have h1 : (2277 / 1000 : ℝ) ≤ Real.exp (6585636 / 8000000 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h8 : (715 : ℝ) ≤ Real.exp (8 * (6585636 / 8000000 : ℝ)) :=
    exp_lower_pow8 (by norm_num) (by norm_num) h1 (by norm_num)
  rw [show -(717 / 10000 : ℝ) * (6708 / 100) - 1776 / 1000 = -(8 * (6585636 / 8000000 : ℝ)) by norm_num,
    Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private lemma exp_neg_zB1_le :
    Real.exp (-(62 / 1000 : ℝ) * (6708 / 100) - 7 / 5) ≤ 39 / 10000 := by
  have h1 : (2003 / 1000 : ℝ) ≤ Real.exp (555896 / 800000 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h8 : (257 : ℝ) ≤ Real.exp (8 * (555896 / 800000 : ℝ)) :=
    exp_lower_pow8 (by norm_num) (by norm_num) h1 (by norm_num)
  rw [show -(62 / 1000 : ℝ) * (6708 / 100) - 7 / 5 = -(8 * (555896 / 800000 : ℝ)) by norm_num,
    Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private lemma exp_neg_zB2_le :
    Real.exp (-(76 / 1000 : ℝ) * (6708 / 100) - 105 / 100) ≤ 215 / 100000 := by
  have h1 : (2156 / 1000 : ℝ) ≤ Real.exp (614808 / 800000 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h8 : (466 : ℝ) ≤ Real.exp (8 * (614808 / 800000 : ℝ)) :=
    exp_lower_pow8 (by norm_num) (by norm_num) h1 (by norm_num)
  rw [show -(76 / 1000 : ℝ) * (6708 / 100) - 105 / 100 = -(8 * (614808 / 800000 : ℝ)) by norm_num,
    Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

private lemma exp_19453_ge : (280000000 : ℝ) ≤ Real.exp (19453 / 1000 : ℝ) := by
  have h1 : (18365 / 10000 : ℝ) ≤ Real.exp (19453 / 32000 : ℝ) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h32 : Real.exp (19453 / 1000 : ℝ) = Real.exp (19453 / 32000 : ℝ) ^ 32 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h32]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 18365 / 10000) h1 32
  have hnum : (280000000 : ℝ) ≤ (18365 / 10000 : ℝ) ^ 32 := by norm_num
  linarith

private lemma sum_nat_succ_le (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma sum_Icc_arith (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc a b, ((k : ℝ) + 1)) =
      (((b - a : ℕ) : ℝ) + 1) * ((a : ℝ) + (b : ℝ) + 2) / 2 := by
  have hsub : Finset.range a ⊆ Finset.range (b + 1) := Finset.range_mono (by omega)
  have hsdiff : Finset.Icc a b = Finset.range (b + 1) \ Finset.range a := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]; omega
  rw [hsdiff]
  have h1 : (∑ k ∈ Finset.range (b + 1) \ Finset.range a, ((k : ℝ) + 1)) +
      (∑ k ∈ Finset.range a, ((k : ℝ) + 1)) =
      ∑ k ∈ Finset.range (b + 1), ((k : ℝ) + 1) := Finset.sum_sdiff hsub
  rw [sum_nat_succ_le, sum_nat_succ_le] at h1
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hba]
  push_cast at h1 ⊢
  linarith

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1 : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg hr0 N]
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    field_simp [(show r - 1 ≠ 0 by linarith), (show 1 - r ≠ 0 by linarith)]; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right h1 (by linarith)

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * r ^ m ≤ 1 / (1 - r) ^ 2 := by
  have hmul : (1 - r) * (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * r ^ m) ≤
      ∑ m ∈ Finset.range N, r ^ m := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      have htele : (1 - r) * (((n : ℝ) + 1) * r ^ n) =
          r ^ n + (n : ℝ) * r ^ n - ((n : ℝ) + 1) * r ^ (n + 1) := by
        rw [pow_succ]; ring
      -- Prove the exact identity: (1 - r) * S_N = (sum r^m) - N * r^N
      have hexact : ∀ M : ℕ, (1 - r) * (∑ m ∈ Finset.range M, ((m : ℝ) + 1) * r ^ m) =
          (∑ m ∈ Finset.range M, r ^ m) - (M : ℝ) * r ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ihk, pow_succ]
          push_cast; ring
      have h := hexact (n + 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
      have hnn : 0 ≤ (((n + 1 : ℕ) : ℝ)) * r ^ (n + 1) := by positivity
      linarith
  have h1 := geom_sum_le_inv hr0 hr1 N
  have h2 : (1 - r) * (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * r ^ m) ≤ 1 / (1 - r) :=
    hmul.trans h1
  have hpos : 0 < 1 - r := by linarith
  calc ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * r ^ m
      ≤ (1 / (1 - r)) / (1 - r) := (le_div_iff₀' hpos).mpr h2
    _ = 1 / (1 - r) ^ 2 := by field_simp [hpos.ne']

private lemma two_div_sqrt_97_10 : (642 / 1000 : ℝ) ≤ 2 / Real.sqrt (97 / 10 : ℝ) := by
  have hsq : 0 < Real.sqrt (97 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hsq]
  have h1 : ((642 / 1000 : ℝ) * Real.sqrt (97 / 10 : ℝ)) ^ 2 ≤ 2 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 642 / 1000) hsq.le]

private lemma two_sqrt_3_4_div_97_10 :
    (556 / 1000 : ℝ) ≤ 2 * Real.sqrt ((3 / 4 : ℝ) / (97 / 10 : ℝ)) := by
  have hsq : 0 ≤ Real.sqrt ((3 / 4 : ℝ) / (97 / 10 : ℝ)) := Real.sqrt_nonneg _
  have h1 : (556 / 1000 : ℝ) ^ 2 ≤ (2 * Real.sqrt ((3 / 4 : ℝ) / (97 / 10 : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith

private lemma finset_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le hf).trans (by gcongr)

private def zeroSumTerm (a b : ℝ) (ρ : ℂ) : ℝ :=
  (analyticOrderNatAt riemannZeta ρ : ℝ) *
    ‖((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1))‖

private lemma b_rpow_le {x b δ β : ℝ} (hx_pos : 0 < x) (hb_pos : 0 < b) (hδ_pos : 0 < δ)
    (hb_hi : b ≤ (1 + δ) * x) (hβ0 : 0 < β) (hβ1 : β < 1) :
    b ^ β ≤ (1 + δ) * x * Real.exp (-(1 - β) * Real.log x) := by
  have h1 : b ^ β ≤ ((1 + δ) * x) ^ β := Real.rpow_le_rpow hb_pos.le hb_hi hβ0.le
  rw [Real.mul_rpow (by linarith) hx_pos.le] at h1
  have h2 : (1 + δ) ^ β ≤ 1 + δ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + δ) hβ1.le
    simpa using this
  have h3 : x ^ β = x * Real.exp (-(1 - β) * Real.log x) := by
    rw [Real.rpow_def_of_pos hx_pos]
    nth_rw 2 [← Real.exp_log hx_pos]
    rw [← Real.exp_add]
    congr 1; ring
  rw [h3] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans_eq (by ring)

private lemma b_rpow_add_one_le {x b δ β : ℝ} (hx_pos : 0 < x) (hb_pos : 0 < b) (hδ_pos : 0 < δ)
    (hb_hi : b ≤ (1 + δ) * x) (hβ0 : 0 < β) (hβ1 : β < 1) :
    b ^ (β + 1) ≤ (1 + δ) ^ 2 * x ^ 2 * Real.exp (-(1 - β) * Real.log x) := by
  rw [Real.rpow_add hb_pos, Real.rpow_one]
  have h1 := b_rpow_le hx_pos hb_pos hδ_pos hb_hi hβ0 hβ1
  calc b ^ β * b ≤ ((1 + δ) * x * Real.exp (-(1 - β) * Real.log x)) * ((1 + δ) * x) :=
        mul_le_mul h1 hb_hi hb_pos.le (by positivity)
    _ = (1 + δ) ^ 2 * x ^ 2 * Real.exp (-(1 - β) * Real.log x) := by ring

private lemma zero_sum_low_bound {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x) (hx : 4500 ≤ Real.log x)
    (ha_pos : 0 < a) (hab : a < b)
    (hb_hi : b ≤ (1 + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x)))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0) :
    ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6), zeroSumTerm a b ρ ≤
      (1 / 1000 : ℝ) * x * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) := by
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hsqL_sq : sqL ^ 2 = L := Real.sq_sqrt (by linarith)
  have hlam_lo : 19453 / 1000 ≤ lam := by dsimp [lam]; linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 280000000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [le_trans exp_19453_ge (Real.exp_le_exp.mpr hlam_lo)]
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hpt : ∀ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6), zeroSumTerm a b ρ ≤
      (analyticOrderNatAt riemannZeta ρ : ℝ) * (((1 + δ) * x * Real.exp (-L / 100)) / 4) := by
    intro ρ hρ
    obtain ⟨hm, hle6⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h0, h1, _, hrz⟩ := (hZ ρ).mp hm
    have h4 := zero_im_ge_four h0 h1 hrz
    have hzf := zero_free_region_low h0 h1 hrz (hle6.trans exp_six_le)
    have hmvt := zero_diff_bound_mvt ha_pos hab h0 h4
    have hbr := b_rpow_le hx_pos hb_pos hδ_pos hb_hi h0 h1
    have hexp_le : Real.exp (-(1 - ρ.re) * L) ≤ Real.exp (-L / 100) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hbd : b ^ ρ.re / |ρ.im| ≤ ((1 + δ) * x * Real.exp (-L / 100)) / 4 := by
      calc b ^ ρ.re / |ρ.im| ≤ ((1 + δ) * x * Real.exp (-(1 - ρ.re) * L)) / 4 :=
            div_le_div₀ (by positivity) hbr (by norm_num) h4
        _ ≤ ((1 + δ) * x * Real.exp (-L / 100)) / 4 := by gcongr
    exact mul_le_mul_of_nonneg_left (hmvt.trans hbd) (Nat.cast_nonneg _)
  have hsum1 := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
  have hcnt := low_zero_count hZ
  have hsum2 : ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6), zeroSumTerm a b ρ ≤
      440 * (((1 + δ) * x * Real.exp (-L / 100)) / 4) :=
    hsum1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
  have hexp_low : Real.exp (-L / 100) ≤ (1 / 120000 : ℝ) * δ := by
    dsimp [δ]
    have hex : -L / 100 ≤ -lam - 20 := by
      have : L = sqL * sqL := by rw [← sq, hsqL_sq]
      dsimp [lam]; nlinarith
    have h20 : (120000 : ℝ) ≤ Real.exp 20 := by
      have h1 : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h20e : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h20e]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) h1 20
      have hnum : (120000 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
      linarith
    calc Real.exp (-L / 100) ≤ Real.exp (-lam - 20) := Real.exp_le_exp.mpr hex
      _ = Real.exp (-lam) * (Real.exp 20)⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add]; nth_rw 2 [Real.exp_neg]
      _ ≤ Real.exp (-lam) * (1 / 120000 : ℝ) := by
          gcongr; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
      _ = (1 / 120000 : ℝ) * Real.exp (-lam) := by ring
  have h1d : 1 + δ ≤ 1001 / 1000 := by linarith
  have hcalc : 440 * (((1 + δ) * x * Real.exp (-L / 100)) / 4) ≤ (1 / 1000 : ℝ) * x * δ := by
    have h1 : 440 * (((1 + δ) * x * Real.exp (-L / 100)) / 4) ≤
        440 * (((1001 / 1000 : ℝ) * x * ((1 / 120000 : ℝ) * δ)) / 4) := by gcongr
    nlinarith [mul_pos hx_pos hδ_pos]
  exact hsum2.trans hcalc

private lemma zero_sum_regionA_bound {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x) (hx : 4500 ≤ Real.log x)
    (ha_pos : 0 < a) (hab : a < b)
    (hb_hi : b ≤ (1 + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x)))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0) :
    let u₁ : ℝ := (285 / 1000 : ℝ) * Real.sqrt (Real.log x)
    let k₁ : ℕ := ⌊4 * u₁⌋₊ - 1
    ∑ k ∈ Finset.Icc 24 k₁,
      ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
      (11 / 100 : ℝ) * x * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) := by
  intro u₁ k₁
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hsqL_sq : sqL ^ 2 = L := Real.sq_sqrt (by linarith)
  have hlam_lo : 19453 / 1000 ≤ lam := by dsimp [lam]; linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 280000000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [le_trans exp_19453_ge (Real.exp_le_exp.mpr hlam_lo)]
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hu₁_pos : 0 < u₁ - 7 / 5 := by dsimp [u₁]; linarith
  have hk₁_ub : (((k₁ : ℝ) + 1) / 4) ≤ u₁ := by
    have h76 : (76 : ℝ) ≤ 4 * u₁ := by dsimp [u₁]; linarith
    have hfl : 76 ≤ ⌊4 * u₁⌋₊ := Nat.le_floor h76
    have hcast : ((k₁ : ℝ) + 1) = (⌊4 * u₁⌋₊ : ℝ) := by
      dsimp [k₁]; rw [Nat.cast_sub (by omega : 1 ≤ ⌊4 * u₁⌋₊)]; push_cast; ring
    rw [hcast]
    have hle := Nat.floor_le (by dsimp [u₁]; linarith : 0 ≤ 4 * u₁)
    linarith
  have hexp_A : ∀ k ∈ Finset.Icc 24 k₁,
      ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
        (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) *
          ((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) := by
    intro k hk
    have hk24 : 24 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkk1 : k ≤ k₁ := (Finset.mem_Icc.mp hk).2
    have hk6 : 6 ≤ (k : ℝ) / 4 := by
      have : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk24
      linarith
    have huB_le : ((k : ℝ) + 1) / 4 ≤ u₁ := by
      have : (k : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hkk1
      linarith
    have hpt : ∀ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
          (analyticOrderNatAt riemannZeta ρ : ℝ) *
            (((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) / Real.exp ((k : ℝ) / 4)) := by
      intro ρ hρ
      obtain ⟨hm, hlo, hhi⟩ := Finset.mem_filter.mp hρ
      obtain ⟨h0, h1, _, hrz⟩ := (hZ ρ).mp hm
      have h400 : 400 ≤ |ρ.im| := by
        have := le_trans exp_six_ge (Real.exp_le_exp.mpr hk6)
        linarith
      have hzf := zero_free_region_high h0 h1 hrz h400
      have hlog_ub : Real.log |ρ.im| ≤ u₁ := by
        have h1' : Real.log |ρ.im| ≤ ((k : ℝ) + 1) / 4 := by
          rw [Real.log_le_iff_le_exp (by linarith)]; exact hhi
        linarith
      have hlog_gt : 7 / 5 < Real.log |ρ.im| := by
        have h6lt : 6 < Real.log |ρ.im| := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr hk6) hlo
        linarith
      have hbeta_lb : 1 / ((97 / 10 : ℝ) * (u₁ - 7 / 5)) ≤ 1 - ρ.re := by
        refine le_trans ?_ hzf
        have hd1 : 0 < (97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5) :=
          mul_pos (by norm_num) (by linarith)
        have hd2 : (97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5) ≤ (97 / 10 : ℝ) * (u₁ - 7 / 5) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        exact div_le_div_of_nonneg_left zero_le_one hd1 hd2
      have hmvt := zero_diff_bound_mvt ha_pos hab h0 (by linarith)
      have hbr := b_rpow_le hx_pos hb_pos hδ_pos hb_hi h0 h1
      have hexp_le : Real.exp (-(1 - ρ.re) * L) ≤ Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        have hmul := mul_le_mul_of_nonneg_right hbeta_lb (by linarith : 0 ≤ L)
        have : 1 / ((97 / 10 : ℝ) * (u₁ - 7 / 5)) * L = L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)) := by ring
        linarith
      have hbd : b ^ ρ.re / |ρ.im| ≤
          ((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) / Real.exp ((k : ℝ) / 4) := by
        calc b ^ ρ.re / |ρ.im|
            ≤ ((1 + δ) * x * Real.exp (-(1 - ρ.re) * L)) / Real.exp ((k : ℝ) / 4) :=
              div_le_div₀ (by positivity) hbr (Real.exp_pos _) hlo.le
          _ ≤ ((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) / Real.exp ((k : ℝ) / 4) := by
              gcongr
      exact mul_le_mul_of_nonneg_left (hmvt.trans hbd) (Nat.cast_nonneg _)
    have h1 := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
    have hcnt := shell_zero_count_quarter hZ hk24
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
    refine h2.trans_eq ?_
    have hepos : Real.exp ((k : ℝ) / 4) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hepos]
  have hsumA := (Finset.sum_le_sum hexp_A).trans_eq (Finset.sum_mul _ _ _).symm
  have hsum_kA : ∑ k ∈ Finset.Icc 24 k₁, (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) ≤
      (91 / 500 : ℝ) * (u₁ + 1 / 4) ^ 2 := by
    have hrew : ∑ k ∈ Finset.Icc 24 k₁, (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) =
        (91 / 4000 : ℝ) * ∑ k ∈ Finset.Icc 24 k₁, ((k : ℝ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have hsub : Finset.Icc 24 k₁ ⊆ Finset.range (k₁ + 1) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ => ((k : ℝ) + 1)) (fun _ _ _ => by positivity)
    rw [sum_nat_succ_le] at hle
    have hk1_c : (((k₁ + 1 : ℕ) : ℝ)) ≤ 4 * u₁ := by push_cast; linarith
    have hsq : (((k₁ + 1 : ℕ) : ℝ)) * ((((k₁ + 1 : ℕ) : ℝ)) + 1) / 2 ≤ 8 * (u₁ + 1 / 4) ^ 2 := by
      have hnn : 0 ≤ (((k₁ + 1 : ℕ) : ℝ)) := by positivity
      nlinarith
    nlinarith
  have hexp_ident : (3617 / 10000 : ℝ) * sqL + 1776 / 1000 ≤ L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)) := by
    have h1 : 0 < u₁ := by dsimp [u₁]; linarith
    have hd1 : (97 / 10 : ℝ) * (u₁ - 7 / 5) ≠ 0 := by positivity
    have hd2 : (97 / 10 : ℝ) * u₁ ≠ 0 := by positivity
    have h2 : L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)) - L / ((97 / 10 : ℝ) * u₁) =
        (7 / 5 : ℝ) * L / ((97 / 10 : ℝ) * u₁ * (u₁ - 7 / 5)) := by
      have hu5 : u₁ * 5 - 7 ≠ 0 := by linarith
      field_simp [h1.ne', hu₁_pos.ne', hu5]; ring
    have h3 : (7 / 5 : ℝ) * L / ((97 / 10 : ℝ) * u₁ ^ 2) ≤
        (7 / 5 : ℝ) * L / ((97 / 10 : ℝ) * u₁ * (u₁ - 7 / 5)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have hu1_eq : u₁ = (285 / 1000 : ℝ) * sqL := rfl
    have h4 : L / ((97 / 10 : ℝ) * u₁) = (10000 / 27645 : ℝ) * sqL := by
      rw [← hsqL_sq, hu1_eq]; field_simp [(by linarith : sqL ≠ 0)]; ring
    have h5 : (7 / 5 : ℝ) * L / ((97 / 10 : ℝ) * u₁ ^ 2) = 14000000 / 7878825 := by
      rw [← hsqL_sq, hu1_eq]; field_simp [(by linarith : sqL ≠ 0)]; ring
    linarith [show (3617 / 10000 : ℝ) ≤ 10000 / 27645 by norm_num,
      show (1776 / 1000 : ℝ) ≤ 14000000 / 7878825 by norm_num]
  have hprod_A : (91 / 500 : ℝ) * (u₁ + 1 / 4) ^ 2 *
      Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5))) ≤ (105 / 1000 : ℝ) * δ := by
    have hle1 : Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5))) ≤
        δ * Real.exp (-(717 / 10000 : ℝ) * sqL - 1776 / 1000) := by
      dsimp [δ, lam]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith
    have hu1_sq : (u₁ + 1 / 4) ^ 2 ≤ (29 / 100 : ℝ) ^ 2 * sqL ^ 2 := by
      dsimp [u₁]; nlinarith
    have hmono := sq_exp_mono (s0 := 6708 / 100) (s := sqL) (a := 717 / 10000)
      (by norm_num) hsqL_lo (by norm_num)
    have he_split : Real.exp (-(717 / 10000 : ℝ) * sqL - 1776 / 1000) =
        Real.exp (-(717 / 10000 : ℝ) * sqL) * Real.exp (-(1776 / 1000 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have he0_split : Real.exp (-(717 / 10000 : ℝ) * (6708 / 100) - 1776 / 1000) =
        Real.exp (-(717 / 10000 : ℝ) * (6708 / 100)) * Real.exp (-(1776 / 1000 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hsq_bd : sqL ^ 2 * Real.exp (-(717 / 10000 : ℝ) * sqL - 1776 / 1000) ≤
        (6708 / 100 : ℝ) ^ 2 * (14 / 10000 : ℝ) := by
      rw [he_split]
      calc sqL ^ 2 * (Real.exp (-(717 / 10000 : ℝ) * sqL) * Real.exp (-(1776 / 1000 : ℝ)))
          = (sqL ^ 2 * Real.exp (-(717 / 10000 : ℝ) * sqL)) * Real.exp (-(1776 / 1000 : ℝ)) := by ring
        _ ≤ ((6708 / 100 : ℝ) ^ 2 * Real.exp (-(717 / 10000 : ℝ) * (6708 / 100))) *
              Real.exp (-(1776 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
        _ = (6708 / 100 : ℝ) ^ 2 * Real.exp (-(717 / 10000 : ℝ) * (6708 / 100) - 1776 / 1000) := by
            rw [he0_split]; ring
        _ ≤ (6708 / 100 : ℝ) ^ 2 * (14 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left exp_neg_zA_le (by norm_num)
    calc (91 / 500 : ℝ) * (u₁ + 1 / 4) ^ 2 * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))
        ≤ (91 / 500 : ℝ) * ((29 / 100 : ℝ) ^ 2 * sqL ^ 2) *
            (δ * Real.exp (-(717 / 10000 : ℝ) * sqL - 1776 / 1000)) := by gcongr
      _ = (91 / 500 : ℝ) * (29 / 100 : ℝ) ^ 2 *
            (sqL ^ 2 * Real.exp (-(717 / 10000 : ℝ) * sqL - 1776 / 1000)) * δ := by ring
      _ ≤ (91 / 500 : ℝ) * (29 / 100 : ℝ) ^ 2 * ((6708 / 100 : ℝ) ^ 2 * (14 / 10000 : ℝ)) * δ := by gcongr
      _ ≤ (105 / 1000 : ℝ) * δ := by
          have hnum : (91 / 500 : ℝ) * (29 / 100 : ℝ) ^ 2 * ((6708 / 100 : ℝ) ^ 2 * (14 / 10000 : ℝ)) ≤
              105 / 1000 := by norm_num
          nlinarith
  calc ∑ k ∈ Finset.Icc 24 k₁,
          ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
            zeroSumTerm a b ρ
      ≤ (∑ k ∈ Finset.Icc 24 k₁, (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4)) *
          ((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) := hsumA
    _ ≤ ((91 / 500 : ℝ) * (u₁ + 1 / 4) ^ 2) *
          ((1 + δ) * x * Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) := by gcongr
    _ = (1 + δ) * x * ((91 / 500 : ℝ) * (u₁ + 1 / 4) ^ 2 *
          Real.exp (-L / ((97 / 10 : ℝ) * (u₁ - 7 / 5)))) := by ring
    _ ≤ (1001 / 1000 : ℝ) * x * ((105 / 1000 : ℝ) * δ) := by gcongr; linarith
    _ ≤ (11 / 100 : ℝ) * x * δ := by nlinarith [mul_pos hx_pos hδ_pos]

private lemma zero_sum_shell_tri {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x) (hx : 4500 ≤ Real.log x)
    (ha_pos : 0 < a) (hab : a < b)
    (hb_hi : b ≤ (1 + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x)))) * x)
    (hba : b - a = Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0)
    {k : ℕ} (hk24 : 24 ≤ k) :
    let L : ℝ := Real.log x
    let lam : ℝ := (29 / 100 : ℝ) * Real.sqrt L
    let uB : ℝ := ((k : ℝ) + 1) / 4
    ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
      zeroSumTerm a b ρ ≤
      (258 / 100 : ℝ) * (91 / 1000 : ℝ) * uB * x *
        Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := by
  intro L lam uB
  set sqL : ℝ := Real.sqrt L
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hlam_lo : 19453 / 1000 ≤ lam := by dsimp [lam]; linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 280000000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [le_trans exp_19453_ge (Real.exp_le_exp.mpr hlam_lo)]
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hk6 : 6 ≤ (k : ℝ) / 4 := by
    have : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk24
    linarith
  have huB_gt : 7 / 5 < uB := by dsimp [uB]; linarith
  have hpt : ∀ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
      zeroSumTerm a b ρ ≤
        (analyticOrderNatAt riemannZeta ρ : ℝ) *
          (2 * (1 + δ) ^ 2 * x * Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) /
            Real.exp ((k : ℝ) / 4)) := by
    intro ρ hρ
    obtain ⟨hm, hlo, hhi⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h0, h1, _, hrz⟩ := (hZ ρ).mp hm
    have h400 : 400 ≤ |ρ.im| := by
      have := le_trans exp_six_ge (Real.exp_le_exp.mpr hk6)
      linarith
    have hzf := zero_free_region_high h0 h1 hrz h400
    have hlog_ub : Real.log |ρ.im| ≤ uB := by
      rw [Real.log_le_iff_le_exp (by linarith)]; exact hhi
    have hbeta_lb : 1 / ((97 / 10 : ℝ) * (uB - 7 / 5)) ≤ 1 - ρ.re := by
      refine le_trans ?_ hzf
      have h6lt : 6 < Real.log |ρ.im| := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]
        exact lt_of_le_of_lt (Real.exp_le_exp.mpr hk6) hlo
      have hd1 : 0 < (97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5) :=
        mul_pos (by norm_num) (by linarith)
      have hd2 : (97 / 10 : ℝ) * (Real.log |ρ.im| - 7 / 5) ≤ (97 / 10 : ℝ) * (uB - 7 / 5) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      exact div_le_div_of_nonneg_left zero_le_one hd1 hd2
    have htri := zero_diff_bound_tri ha_pos hab h0 (by linarith)
    have hbr1 := b_rpow_add_one_le hx_pos hb_pos hδ_pos hb_hi h0 h1
    have hexp_le : Real.exp (-(1 - ρ.re) * L) ≤ Real.exp (-L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      have := mul_le_mul_of_nonneg_right hbeta_lb (by linarith : 0 ≤ L)
      have heq : 1 / ((97 / 10 : ℝ) * (uB - 7 / 5)) * L = L / ((97 / 10 : ℝ) * (uB - 7 / 5)) := by ring
      linarith
    have hbd : 2 * b ^ (ρ.re + 1) / ((b - a) * |ρ.im| ^ 2) ≤
        2 * (1 + δ) ^ 2 * x * Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) /
          Real.exp ((k : ℝ) / 4) := by
      rw [hba]
      have hsq_le : Real.exp ((k : ℝ) / 4) ^ 2 ≤ |ρ.im| ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hlo.le 2
      calc 2 * b ^ (ρ.re + 1) / (δ * x * |ρ.im| ^ 2)
          ≤ 2 * ((1 + δ) ^ 2 * x ^ 2 * Real.exp (-(1 - ρ.re) * L)) /
              (δ * x * Real.exp ((k : ℝ) / 4) ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbr1 (by norm_num))
              (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by positivity))
        _ ≤ 2 * ((1 + δ) ^ 2 * x ^ 2 * Real.exp (-L / ((97 / 10 : ℝ) * (uB - 7 / 5)))) /
              (δ * x * Real.exp ((k : ℝ) / 4) ^ 2) := by gcongr
        _ = 2 * (1 + δ) ^ 2 * x * Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) /
              Real.exp ((k : ℝ) / 4) := by
            dsimp [δ]
            rw [show Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) =
              Real.exp lam * (Real.exp ((k : ℝ) / 4))⁻¹ * Real.exp (-L / ((97 / 10 : ℝ) * (uB - 7 / 5))) by
                rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, ← neg_div],
              Real.exp_neg]
            have hxne : x ≠ 0 := hx_pos.ne'
            have hene : Real.exp ((k : ℝ) / 4) ≠ 0 := (Real.exp_pos _).ne'
            have hlne : Real.exp lam ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hxne, hene, hlne]
    exact mul_le_mul_of_nonneg_left (htri.trans hbd) (Nat.cast_nonneg _)
  have h1 := (Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm
  have hcnt := shell_zero_count_quarter hZ hk24
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hcnt (by positivity))
  have hrew : (91 / 1000 : ℝ) * uB * Real.exp ((k : ℝ) / 4) *
      (2 * (1 + δ) ^ 2 * x * Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) /
        Real.exp ((k : ℝ) / 4)) =
      (2 * (1 + δ) ^ 2 * Real.exp (1 / 4 : ℝ)) * (91 / 1000 : ℝ) * uB * x *
        Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := by
    have hene : Real.exp ((k : ℝ) / 4) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_sh : Real.exp (lam - (k : ℝ) / 4 - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) =
        Real.exp (1 / 4 : ℝ) * Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := by
      rw [← Real.exp_add]; congr 1; dsimp [uB]; ring
    rw [hexp_sh]; field_simp [hene]
  rw [hrew] at h2
  have hcoeff : 2 * (1 + δ) ^ 2 * Real.exp (1 / 4 : ℝ) ≤ 258 / 100 := by
    have h1d : (1 + δ) ^ 2 ≤ 1001 / 1000 := by nlinarith
    have hq := exp_quarter_le
    nlinarith
  exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by norm_num)) (by linarith))
    hx_pos.le) (Real.exp_pos _).le)

private lemma zero_sum_regionB1_bound {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x) (hx : 4500 ≤ Real.log x)
    (ha_pos : 0 < a) (hab : a < b)
    (hb_hi : b ≤ (1 + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x)))) * x)
    (hba : b - a = Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0) :
    let u₁ : ℝ := (285 / 1000 : ℝ) * Real.sqrt (Real.log x)
    let u₂ : ℝ := (40 / 100 : ℝ) * Real.sqrt (Real.log x)
    let k₁ : ℕ := ⌊4 * u₁⌋₊ - 1
    let k₂ : ℕ := ⌊4 * u₂⌋₊
    ∑ k ∈ Finset.Icc (k₁ + 1) k₂,
      ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
      (701 / 1000 : ℝ) * x * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) := by
  intro u₁ u₂ k₁ k₂
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hk₁_ge : 24 ≤ k₁ := by
    have h76 : (76 : ℝ) ≤ 4 * u₁ := by dsimp [u₁]; linarith
    have hfl : 76 ≤ ⌊4 * u₁⌋₊ := Nat.le_floor h76
    dsimp [k₁]; omega
  have hk₁_ub : (((k₁ : ℝ) + 1) / 4) ≤ u₁ := by
    have hpos : 1 ≤ ⌊4 * u₁⌋₊ := by dsimp [k₁] at hk₁_ge; omega
    have hcast : ((k₁ : ℝ) + 1) = (⌊4 * u₁⌋₊ : ℝ) := by
      dsimp [k₁]; rw [Nat.cast_sub hpos]; push_cast; ring
    rw [hcast]
    have hle := Nat.floor_le (by dsimp [u₁]; linarith : 0 ≤ 4 * u₁)
    linarith
  have hk₁_lb : u₁ - 1 / 4 < ((k₁ : ℝ) + 1) / 4 := by
    have hpos : 1 ≤ ⌊4 * u₁⌋₊ := by dsimp [k₁] at hk₁_ge; omega
    have hcast : ((k₁ : ℝ) + 1) = (⌊4 * u₁⌋₊ : ℝ) := by
      dsimp [k₁]; rw [Nat.cast_sub hpos]; push_cast; ring
    rw [hcast]
    have hlt := Nat.lt_floor_add_one (4 * u₁)
    linarith
  have hk₂_ge : k₁ + 1 ≤ k₂ := by
    have h1 : 4 * u₁ + 2 ≤ 4 * u₂ := by dsimp [u₁, u₂]; linarith
    have hfl1 : (⌊4 * u₁⌋₊ : ℝ) ≤ 4 * u₁ := Nat.floor_le (by dsimp [u₁]; linarith)
    have hfl2 : 4 * u₂ < (⌊4 * u₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (4 * u₂)
    have hnat : (⌊4 * u₁⌋₊ : ℝ) < (⌊4 * u₂⌋₊ : ℝ) := by linarith
    have : ⌊4 * u₁⌋₊ < ⌊4 * u₂⌋₊ := by exact_mod_cast hnat
    dsimp [k₁, k₂]; omega
  have hk₂_ub : ((k₂ : ℝ)) / 4 ≤ u₂ := by
    have hle := Nat.floor_le (by dsimp [u₂]; linarith : 0 ≤ 4 * u₂)
    dsimp [k₂]; linarith
  have hterm_B1 : ∀ k ∈ Finset.Icc (k₁ + 1) k₂,
      ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
        (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) *
          (x * δ * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5)) := by
    intro k hk
    have hk24 : 24 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hst := zero_sum_shell_tri hx_pos hx ha_pos hab hb_hi hba hZ hk24
    dsimp only at hst
    set uB : ℝ := ((k : ℝ) + 1) / 4
    have huB_gt : 0 < uB - 7 / 5 := by
      have : (24 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk24
      dsimp [uB]; linarith
    have hamgm : (642 / 1000 : ℝ) * sqL ≤ L / ((97 / 10 : ℝ) * (uB - 7 / 5)) + (uB - 7 / 5) := by
      have hsq_nn : 0 ≤ (Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) - Real.sqrt (uB - 7 / 5)) ^ 2 :=
        sq_nonneg _
      have hprod : Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) * Real.sqrt (uB - 7 / 5) =
          sqL / Real.sqrt (97 / 10 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcancel : L / ((97 / 10 : ℝ) * (uB - 7 / 5)) * (uB - 7 / 5) = L / (97 / 10 : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ huB_gt.ne']
        rw [hcancel, Real.sqrt_div (by linarith)]
      have hsq1 : Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) ^ 2 =
          L / ((97 / 10 : ℝ) * (uB - 7 / 5)) := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (uB - 7 / 5) ^ 2 = uB - 7 / 5 := Real.sq_sqrt huB_gt.le
      have h2 := two_div_sqrt_97_10
      have hmul := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ sqL)
      have hrew : (2 / Real.sqrt (97 / 10 : ℝ)) * sqL = 2 * (sqL / Real.sqrt (97 / 10 : ℝ)) := by ring
      nlinarith [hsq_nn, hprod, hsq1, hsq2, hmul, hrew]
    have hexp_le : Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) ≤
        δ * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5) := by
      dsimp [δ, lam]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    calc ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
            zeroSumTerm a b ρ
        ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * uB * x *
            Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := hst
      _ ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * uB * x *
            (δ * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5)) := by gcongr
      _ = (258 / 100 : ℝ) * (91 / 1000 : ℝ) * uB *
            (x * δ * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5)) := by ring
  have hsumB1 := (Finset.sum_le_sum hterm_B1).trans_eq (Finset.sum_mul _ _ _).symm
  have harith : ∑ k ∈ Finset.Icc (k₁ + 1) k₂, (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) ≤
      (258 / 100 : ℝ) * (91 / 1000 : ℝ) * ((17 / 100 : ℝ) * sqL ^ 2) := by
    have hrew : ∑ k ∈ Finset.Icc (k₁ + 1) k₂, (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (((k : ℝ) + 1) / 4) =
        (258 / 100 : ℝ) * (91 / 1000 : ℝ) * ((1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (k₁ + 1) k₂, ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew, sum_Icc_arith (k₁ + 1) k₂ hk₂_ge]
    have hsub : ((k₂ - (k₁ + 1) : ℕ) : ℝ) = (k₂ : ℝ) - ((k₁ : ℝ) + 1) := by
      rw [Nat.cast_sub hk₂_ge]; push_cast; ring
    rw [hsub]
    push_cast
    have h1 : (k₂ : ℝ) - ((k₁ : ℝ) + 1) + 1 ≤ (46 / 100 : ℝ) * sqL + 2 := by
      dsimp [u₁, u₂] at hk₁_lb hk₂_ub; linarith
    have h2 : ((k₁ : ℝ) + 1) + (k₂ : ℝ) + 2 ≤ (274 / 100 : ℝ) * sqL + 2 := by
      dsimp [u₁, u₂] at hk₁_ub hk₂_ub; linarith
    have hnn1 : 0 ≤ (k₂ : ℝ) - ((k₁ : ℝ) + 1) + 1 := by
      have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hk₂_ge
      linarith
    have hnn2 : 0 ≤ ((k₁ : ℝ) + 1) + (k₂ : ℝ) + 2 := by positivity
    have hprod : ((k₂ : ℝ) - ((k₁ : ℝ) + 1) + 1) * (((k₁ : ℝ) + 1) + (k₂ : ℝ) + 2) ≤
        ((46 / 100 : ℝ) * sqL + 2) * ((274 / 100 : ℝ) * sqL + 2) :=
      mul_le_mul h1 h2 hnn2 (by linarith)
    have hquad : ((46 / 100 : ℝ) * sqL + 2) * ((274 / 100 : ℝ) * sqL + 2) / 8 ≤
        (17 / 100 : ℝ) * sqL ^ 2 := by nlinarith
    have hdiv : (1 / 4 : ℝ) * (((k₂ : ℝ) - ((k₁ : ℝ) + 1) + 1) * (((k₁ : ℝ) + 1) + (k₂ : ℝ) + 2) / 2) ≤
        (17 / 100 : ℝ) * sqL ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hmono := sq_exp_mono (s0 := 6708 / 100) (s := sqL) (a := 62 / 1000)
    (by norm_num) hsqL_lo (by norm_num)
  have hsq_bd : sqL ^ 2 * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5) ≤
      (6708 / 100 : ℝ) ^ 2 * (39 / 10000 : ℝ) := by
    rw [sub_eq_add_neg, Real.exp_add]
    calc sqL ^ 2 * (Real.exp (-(62 / 1000 : ℝ) * sqL) * Real.exp (-(7 / 5 : ℝ)))
        = (sqL ^ 2 * Real.exp (-(62 / 1000 : ℝ) * sqL)) * Real.exp (-(7 / 5 : ℝ)) := by ring
      _ ≤ ((6708 / 100 : ℝ) ^ 2 * Real.exp (-(62 / 1000 : ℝ) * (6708 / 100))) * Real.exp (-(7 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
      _ = (6708 / 100 : ℝ) ^ 2 * Real.exp (-(62 / 1000 : ℝ) * (6708 / 100) - 7 / 5) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ (6708 / 100 : ℝ) ^ 2 * (39 / 10000 : ℝ) :=
          mul_le_mul_of_nonneg_left exp_neg_zB1_le (by norm_num)
  calc ∑ k ∈ Finset.Icc (k₁ + 1) k₂,
          ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
            zeroSumTerm a b ρ
      ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * ((17 / 100 : ℝ) * sqL ^ 2) *
          (x * δ * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5)) :=
        hsumB1.trans (mul_le_mul_of_nonneg_right harith (by positivity))
    _ = (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (17 / 100 : ℝ) *
          (sqL ^ 2 * Real.exp (-(62 / 1000 : ℝ) * sqL - 7 / 5)) * (x * δ) := by ring
    _ ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (17 / 100 : ℝ) *
          ((6708 / 100 : ℝ) ^ 2 * (39 / 10000 : ℝ)) * (x * δ) := by gcongr
    _ ≤ (701 / 1000 : ℝ) * x * δ := by
        have hnum : (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (17 / 100 : ℝ) *
            ((6708 / 100 : ℝ) ^ 2 * (39 / 10000 : ℝ)) ≤ 701 / 1000 := by norm_num
        nlinarith [mul_pos hx_pos hδ_pos]

private lemma zero_sum_regionB2_bound {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x) (hx : 4500 ≤ Real.log x)
    (ha_pos : 0 < a) (hab : a < b)
    (hb_hi : b ≤ (1 + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x)))) * x)
    (hba : b - a = Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0) :
    let u₂ : ℝ := (40 / 100 : ℝ) * Real.sqrt (Real.log x)
    let k₂ : ℕ := ⌊4 * u₂⌋₊
    let kT : ℕ := ⌈12 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))⌉₊
    ∑ k ∈ Finset.Icc (k₂ + 1) kT,
      ∑ ρ ∈ Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4)),
        zeroSumTerm a b ρ ≤
      (27 / 100 : ℝ) * x * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) := by
  intro u₂ k₂ kT
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hk₂_ge24 : 24 ≤ k₂ := by
    have h1 : (100 : ℝ) ≤ 4 * u₂ := by dsimp [u₂]; linarith
    have hfl : 100 ≤ ⌊4 * u₂⌋₊ := Nat.le_floor h1
    dsimp [k₂]; omega
  have hk₂_lb : u₂ - 1 / 4 < ((k₂ : ℝ)) / 4 := by
    have hlt := Nat.lt_floor_add_one (4 * u₂)
    dsimp [k₂]; linarith
  have hk₂_ub : ((k₂ : ℝ)) / 4 ≤ u₂ := by
    have hle := Nat.floor_le (by dsimp [u₂]; linarith : 0 ≤ 4 * u₂)
    dsimp [k₂]; linarith
  have hkT_ge : k₂ ≤ kT := by
    have h : 4 * u₂ ≤ 12 * lam := by dsimp [u₂, lam]; linarith
    have h1 : (⌊4 * u₂⌋₊ : ℝ) ≤ 4 * u₂ := Nat.floor_le (by dsimp [u₂]; linarith)
    have h2 : 12 * lam ≤ (⌈12 * lam⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (⌊4 * u₂⌋₊ : ℝ) ≤ (⌈12 * lam⌉₊ : ℝ) := by linarith
    exact_mod_cast hnat
  set r : ℝ := Real.exp (-(1 / 16 : ℝ))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 16 / 17 := by
    dsimp [r]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
  have hr1 : r < 1 := by linarith
  let shell (k : ℕ) :=
    Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4))
  have hreidx : ∑ k ∈ Finset.Icc (k₂ + 1) kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ =
      ∑ m ∈ Finset.range (kT - k₂), ∑ ρ ∈ shell (k₂ + 1 + m), zeroSumTerm a b ρ := by
    refine Finset.sum_bij (fun k _ => k - (k₂ + 1)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      refine ⟨k₂ + 1 + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk
      congr 2; omega
  change ∑ k ∈ Finset.Icc (k₂ + 1) kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ ≤ _
  rw [hreidx]
  have hterm_B2 : ∀ m ∈ Finset.range (kT - k₂),
      ∑ ρ ∈ shell (k₂ + 1 + m), zeroSumTerm a b ρ ≤
        (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (x * δ * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100)) *
          ((u₂ + 1 / 4) * r ^ m + (1 / 4 : ℝ) * (((m : ℝ) + 1) * r ^ m)) := by
    intro m _
    have hk24 : 24 ≤ k₂ + 1 + m := by omega
    have hst := zero_sum_shell_tri hx_pos hx ha_pos hab hb_hi hba hZ hk24
    dsimp only at hst
    set uB : ℝ := (((k₂ + 1 + m : ℕ) : ℝ) + 1) / 4
    have huB_gt : 0 < uB - 7 / 5 := by
      have : (24 : ℝ) ≤ ((k₂ + 1 + m : ℕ) : ℝ) := by exact_mod_cast hk24
      dsimp [uB]; linarith
    have huB_lo : u₂ + (m : ℝ) / 4 ≤ uB := by dsimp [uB]; push_cast; linarith
    have huB_hi : uB ≤ (u₂ + 1 / 4) + ((m : ℝ) + 1) / 4 := by dsimp [uB]; push_cast; linarith
    have hamgm : (556 / 1000 : ℝ) * sqL ≤
        L / ((97 / 10 : ℝ) * (uB - 7 / 5)) + (3 / 4 : ℝ) * (uB - 7 / 5) := by
      have hsq_nn : 0 ≤ (Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) -
          Real.sqrt ((3 / 4 : ℝ) * (uB - 7 / 5))) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) *
          Real.sqrt ((3 / 4 : ℝ) * (uB - 7 / 5)) =
          sqL * Real.sqrt ((3 / 4 : ℝ) / (97 / 10 : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcancel : L / ((97 / 10 : ℝ) * (uB - 7 / 5)) * ((3 / 4 : ℝ) * (uB - 7 / 5)) =
            L * ((3 / 4 : ℝ) / (97 / 10 : ℝ)) := by
          have hu5 : uB * 5 - 7 ≠ 0 := by linarith
          field_simp [huB_gt.ne', hu5]
        rw [hcancel, Real.sqrt_mul (by linarith)]
      have hsq1 : Real.sqrt (L / ((97 / 10 : ℝ) * (uB - 7 / 5))) ^ 2 =
          L / ((97 / 10 : ℝ) * (uB - 7 / 5)) := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt ((3 / 4 : ℝ) * (uB - 7 / 5)) ^ 2 = (3 / 4 : ℝ) * (uB - 7 / 5) :=
        Real.sq_sqrt (by positivity)
      have h2 := two_sqrt_3_4_div_97_10
      have hmul := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ sqL)
      nlinarith [hsq_nn, hprod, hsq1, hsq2, hmul]
    have hexp_le : Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) ≤
        δ * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) * r ^ m := by
      have hrm : r ^ m = Real.exp (-(m : ℝ) / 16) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hrm]
      dsimp [δ, lam]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [u₂] at huB_lo
      linarith
    calc ∑ ρ ∈ shell (k₂ + 1 + m), zeroSumTerm a b ρ
        ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * uB * x *
            Real.exp (lam - uB - L / ((97 / 10 : ℝ) * (uB - 7 / 5))) := hst
      _ ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * ((u₂ + 1 / 4) + ((m : ℝ) + 1) / 4) * x *
            (δ * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) * r ^ m) := by gcongr
      _ = (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (x * δ * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100)) *
            ((u₂ + 1 / 4) * r ^ m + (1 / 4 : ℝ) * (((m : ℝ) + 1) * r ^ m)) := by ring
  have hsumB2 := (Finset.sum_le_sum hterm_B2).trans_eq (Finset.mul_sum _ _ _).symm
  have hgeo_tot : ∑ m ∈ Finset.range (kT - k₂), ((u₂ + 1 / 4) * r ^ m + (1 / 4 : ℝ) * (((m : ℝ) + 1) * r ^ m)) ≤
      17 * (u₂ + 1 / 4) + 289 / 4 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hg1 := geom_sum_le_inv hr0 hr1 (kT - k₂)
    have hg2 := weighted_geom_sum_le hr0 hr1 (kT - k₂)
    have hinv1 : 1 / (1 - r) ≤ 17 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hinv2 : 1 / (1 - r) ^ 2 ≤ 289 := by
      have : 1 / (1 - r) ^ 2 = (1 / (1 - r)) ^ 2 := by rw [one_div, one_div, inv_pow]
      rw [this]; nlinarith [show 0 ≤ 1 / (1 - r) by positivity]
    have hu2_nn : 0 ≤ u₂ + 1 / 4 := by dsimp [u₂]; linarith
    nlinarith
  have hlin_bd : (17 * (u₂ + 1 / 4) + 289 / 4) * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) ≤
      (17 * ((40 / 100 : ℝ) * (6708 / 100) + 1 / 4) + 289 / 4) * (215 / 100000 : ℝ) := by
    have hmono := lin_exp_mono (s0 := 6708 / 100) (s := sqL) (a := 76 / 1000)
      (by norm_num) hsqL_lo (by norm_num)
    have he_s : Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) =
        Real.exp (-(76 / 1000 : ℝ) * sqL) * Real.exp (-(105 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have he0_s : Real.exp (-(76 / 1000 : ℝ) * (6708 / 100) - 105 / 100) =
        Real.exp (-(76 / 1000 : ℝ) * (6708 / 100)) * Real.exp (-(105 / 100 : ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have hle_exp : Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) ≤ 215 / 100000 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_zB2_le
    have hlin_part : sqL * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100) ≤
        (6708 / 100 : ℝ) * (215 / 100000 : ℝ) := by
      rw [he_s]
      calc sqL * (Real.exp (-(76 / 1000 : ℝ) * sqL) * Real.exp (-(105 / 100 : ℝ)))
          = (sqL * Real.exp (-(76 / 1000 : ℝ) * sqL)) * Real.exp (-(105 / 100 : ℝ)) := by ring
        _ ≤ ((6708 / 100 : ℝ) * Real.exp (-(76 / 1000 : ℝ) * (6708 / 100))) * Real.exp (-(105 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le
        _ = (6708 / 100 : ℝ) * Real.exp (-(76 / 1000 : ℝ) * (6708 / 100) - 105 / 100) := by
            rw [he0_s]; ring
        _ ≤ (6708 / 100 : ℝ) * (215 / 100000 : ℝ) :=
            mul_le_mul_of_nonneg_left exp_neg_zB2_le (by norm_num)
    dsimp [u₂]
    linarith [mul_le_mul_of_nonneg_left hlin_part (by norm_num : (0 : ℝ) ≤ 17 * (40 / 100 : ℝ)),
      mul_le_mul_of_nonneg_left hle_exp (by norm_num : (0 : ℝ) ≤ 17 / 4 + 289 / 4)]
  calc ∑ m ∈ Finset.range (kT - k₂), ∑ ρ ∈ shell (k₂ + 1 + m), zeroSumTerm a b ρ
      ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) * (x * δ * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100)) *
          (17 * (u₂ + 1 / 4) + 289 / 4) := hsumB2.trans (mul_le_mul_of_nonneg_left hgeo_tot (by positivity))
    _ = (258 / 100 : ℝ) * (91 / 1000 : ℝ) *
          ((17 * (u₂ + 1 / 4) + 289 / 4) * Real.exp (-(76 / 1000 : ℝ) * sqL - 105 / 100)) * (x * δ) := by ring
    _ ≤ (258 / 100 : ℝ) * (91 / 1000 : ℝ) *
          ((17 * ((40 / 100 : ℝ) * (6708 / 100) + 1 / 4) + 289 / 4) * (215 / 100000 : ℝ)) * (x * δ) := by gcongr
    _ ≤ (27 / 100 : ℝ) * x * δ := by
        have hnum : (258 / 100 : ℝ) * (91 / 1000 : ℝ) *
            ((17 * ((40 / 100 : ℝ) * (6708 / 100) + 1 / 4) + 289 / 4) * (215 / 100000 : ℝ)) ≤ 27 / 100 := by
          norm_num
        nlinarith [mul_pos hx_pos hδ_pos]

private lemma zero_sum_bound_interval {x a b : ℝ} {Z : Finset ℂ}
    (hx_pos : 0 < x)
    (hx : 4500 ≤ Real.log x)
    (ha_lo : x - Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x ≤ a)
    (hb_hi : b ≤ x + Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x)
    (hba : b - a = Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) * x)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧
      |s.im| ≤ Real.exp (3 * ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) ∧ riemannZeta s = 0) :
    ∑ ρ ∈ Z, zeroSumTerm a b ρ ≤
      (109 / 100 : ℝ) * x * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log x))) := by
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  set T : ℝ := Real.exp (3 * lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hlam_lo : 19453 / 1000 ≤ lam := by dsimp [lam]; linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 280000000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [le_trans exp_19453_ge (Real.exp_le_exp.mpr hlam_lo)]
  have ha_pos : 0 < a := by nlinarith
  have hab : a < b := by nlinarith
  have hb_hi' : b ≤ (1 + δ) * x := by linarith
  set u₁ : ℝ := (285 / 1000 : ℝ) * sqL
  set u₂ : ℝ := (40 / 100 : ℝ) * sqL
  set k₁ : ℕ := ⌊4 * u₁⌋₊ - 1
  set k₂ : ℕ := ⌊4 * u₂⌋₊
  set kT : ℕ := ⌈12 * lam⌉₊
  have hk₁_ge : 24 ≤ k₁ := by
    have h76 : (76 : ℝ) ≤ 4 * u₁ := by dsimp [u₁]; linarith
    have hfl : 76 ≤ ⌊4 * u₁⌋₊ := Nat.le_floor h76
    dsimp [k₁]; omega
  have hk₂_ge : k₁ + 1 ≤ k₂ := by
    have h1 : 4 * u₁ + 2 ≤ 4 * u₂ := by dsimp [u₁, u₂]; linarith
    have hfl1 : (⌊4 * u₁⌋₊ : ℝ) ≤ 4 * u₁ := Nat.floor_le (by dsimp [u₁]; linarith)
    have hfl2 : 4 * u₂ < (⌊4 * u₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (4 * u₂)
    have hnat : (⌊4 * u₁⌋₊ : ℝ) < (⌊4 * u₂⌋₊ : ℝ) := by linarith
    have : ⌊4 * u₁⌋₊ < ⌊4 * u₂⌋₊ := by exact_mod_cast hnat
    dsimp [k₁, k₂]; omega
  have hkT_ge : k₂ ≤ kT := by
    have h : 4 * u₂ ≤ 12 * lam := by dsimp [u₂, lam]; linarith
    have h1 : (⌊4 * u₂⌋₊ : ℝ) ≤ 4 * u₂ := Nat.floor_le (by dsimp [u₂]; linarith)
    have h2 : 12 * lam ≤ (⌈12 * lam⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (⌊4 * u₂⌋₊ : ℝ) ≤ (⌈12 * lam⌉₊ : ℝ) := by linarith
    exact_mod_cast hnat
  have hterm_nn : ∀ ρ, 0 ≤ zeroSumTerm a b ρ := fun ρ =>
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  let Zlow := Z.filter (fun ρ => |ρ.im| ≤ Real.exp 6)
  let shell (k : ℕ) :=
    Z.filter (fun ρ => Real.exp ((k : ℝ) / 4) < |ρ.im| ∧ |ρ.im| ≤ Real.exp (((k : ℝ) + 1) / 4))
  have hcover : Z ⊆ Zlow ∪ (Finset.Icc 24 kT).biUnion shell := by
    intro ρ hρ
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases h6 : |ρ.im| ≤ Real.exp 6
    · left; exact Finset.mem_filter.mpr ⟨hρ, h6⟩
    · right
      push Not at h6
      have him_pos : 0 < |ρ.im| := lt_trans (Real.exp_pos 6) h6
      have hlog_gt : 6 < Real.log |ρ.im| := by rwa [Real.lt_log_iff_exp_lt him_pos]
      have him_leT : |ρ.im| ≤ T := ((hZ ρ).mp hρ).2.2.1
      have hlog_le : Real.log |ρ.im| ≤ 3 * lam := by
        rw [Real.log_le_iff_le_exp him_pos]; exact him_leT
      let k : ℕ := ⌈4 * Real.log |ρ.im|⌉₊ - 1
      have hceil_ge : 25 ≤ ⌈4 * Real.log |ρ.im|⌉₊ := by
        have hlt : (24 : ℝ) < 4 * Real.log |ρ.im| := by linarith
        have hle : (24 : ℝ) < (⌈4 * Real.log |ρ.im|⌉₊ : ℝ) := lt_of_lt_of_le hlt (Nat.le_ceil _)
        have : 24 < ⌈4 * Real.log |ρ.im|⌉₊ := by exact_mod_cast hle
        omega
      have hk_ge24 : 24 ≤ k := by dsimp [k]; omega
      have hk_le : k ≤ kT := by
        have h1 : 4 * Real.log |ρ.im| ≤ 12 * lam := by linarith
        have h2 : ⌈4 * Real.log |ρ.im|⌉₊ ≤ ⌈12 * lam⌉₊ := Nat.ceil_mono h1
        dsimp [k, kT]; omega
      have hcast1 : ((k : ℝ) + 1) = (⌈4 * Real.log |ρ.im|⌉₊ : ℝ) := by
        dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ ⌈4 * Real.log |ρ.im|⌉₊)]; push_cast; ring
      have hlo_k : (k : ℝ) / 4 < Real.log |ρ.im| := by
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log |ρ.im| by linarith)
        rw [← hcast1] at hlt; linarith
      have hhi_k : Real.log |ρ.im| ≤ ((k : ℝ) + 1) / 4 := by
        have hle := Nat.le_ceil (4 * Real.log |ρ.im|)
        rw [← hcast1] at hle; linarith
      refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge24, hk_le⟩, Finset.mem_filter.mpr ⟨hρ, ?_, ?_⟩⟩
      · rwa [← Real.lt_log_iff_exp_lt him_pos]
      · rwa [← Real.log_le_iff_le_exp him_pos]
  have hsum_cover : ∑ ρ ∈ Z, zeroSumTerm a b ρ ≤
      (∑ ρ ∈ Zlow, zeroSumTerm a b ρ) + ∑ k ∈ Finset.Icc 24 kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ := by
    calc ∑ ρ ∈ Z, zeroSumTerm a b ρ
        ≤ ∑ ρ ∈ Zlow ∪ (Finset.Icc 24 kT).biUnion shell, zeroSumTerm a b ρ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => hterm_nn _)
      _ ≤ (∑ ρ ∈ Zlow, zeroSumTerm a b ρ) + ∑ ρ ∈ (Finset.Icc 24 kT).biUnion shell, zeroSumTerm a b ρ :=
          finset_sum_union_le hterm_nn
      _ ≤ (∑ ρ ∈ Zlow, zeroSumTerm a b ρ) + ∑ k ∈ Finset.Icc 24 kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ := by
          gcongr; exact finset_sum_biUnion_le hterm_nn
  have hsplit_shells : (∑ k ∈ Finset.Icc 24 kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ) =
      (∑ k ∈ Finset.Icc 24 k₁, ∑ ρ ∈ shell k, zeroSumTerm a b ρ) +
      (∑ k ∈ Finset.Icc (k₁ + 1) k₂, ∑ ρ ∈ shell k, zeroSumTerm a b ρ) +
      (∑ k ∈ Finset.Icc (k₂ + 1) kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ) := by
    have h1 : Finset.Icc 24 kT = Finset.Icc 24 k₂ ∪ Finset.Icc (k₂ + 1) kT := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Icc 24 k₂) (Finset.Icc (k₂ + 1) kT) := by
      rw [Finset.disjoint_left]; intro k a1 a2; simp only [Finset.mem_Icc] at a1 a2; omega
    have h2 : Finset.Icc 24 k₂ = Finset.Icc 24 k₁ ∪ Finset.Icc (k₁ + 1) k₂ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd2 : Disjoint (Finset.Icc 24 k₁) (Finset.Icc (k₁ + 1) k₂) := by
      rw [Finset.disjoint_left]; intro k a1 a2; simp only [Finset.mem_Icc] at a1 a2; omega
    rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
  have hZlow : ∑ ρ ∈ Zlow, zeroSumTerm a b ρ ≤ (1 / 1000 : ℝ) * x * δ :=
    zero_sum_low_bound hx_pos hx ha_pos hab hb_hi' hZ
  have hZA : ∑ k ∈ Finset.Icc 24 k₁, ∑ ρ ∈ shell k, zeroSumTerm a b ρ ≤ (11 / 100 : ℝ) * x * δ :=
    zero_sum_regionA_bound hx_pos hx ha_pos hab hb_hi' hZ
  have hZB1 : ∑ k ∈ Finset.Icc (k₁ + 1) k₂, ∑ ρ ∈ shell k, zeroSumTerm a b ρ ≤ (701 / 1000 : ℝ) * x * δ :=
    zero_sum_regionB1_bound hx_pos hx ha_pos hab hb_hi' hba hZ
  have hZB2 : ∑ k ∈ Finset.Icc (k₂ + 1) kT, ∑ ρ ∈ shell k, zeroSumTerm a b ρ ≤ (27 / 100 : ℝ) * x * δ :=
    zero_sum_regionB2_bound hx_pos hx ha_pos hab hb_hi' hba hZ
  have hpos_xd : 0 ≤ x * δ := by positivity
  change ∑ ρ ∈ Z, zeroSumTerm a b ρ ≤ (109 / 100 : ℝ) * x * δ
  linarith

private lemma psi1_diff_bound {a b R B : ℝ} {Z : Finset ℂ}
    (hab : a < b)
    (hEF_a : ‖((psi1 a : ℝ) : ℂ) -
        (((a ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          (a : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ R)
    (hEF_b : ‖((psi1 b : ℝ) : ℂ) -
        (((b ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          (b : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ R)
    (hZ_bd : ∑ ρ ∈ Z, zeroSumTerm a b ρ ≤ B) :
    |(psi1 b - psi1 a) / (b - a) - (a + b) / 2| ≤ (2 * R) / (b - a) + B := by
  have hh_pos : 0 < b - a := by linarith
  have hhne : (((b - a : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
  set E_b : ℂ := ((psi1 b : ℝ) : ℂ) -
      (((b ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (b : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))
  set E_a : ℂ := ((psi1 a : ℝ) : ℂ) -
      (((a ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (a : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))
  have hE_norm : ‖E_b - E_a‖ ≤ 2 * R := by
    have := (norm_sub_le E_b E_a).trans (add_le_add hEF_b hEF_a)
    linarith
  have hsum_sub :
      (∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * (b : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) -
       ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * (a : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) /
        (((b - a : ℝ) : ℂ)) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hdiff_eq : (((psi1 b - psi1 a) / (b - a) - (a + b) / 2 : ℝ) : ℂ) =
      (E_b - E_a) / (((b - a : ℝ) : ℂ)) -
      ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1))) := by
    rw [← hsum_sub]
    dsimp only [E_b, E_a]
    push_cast
    have hsub_ne : (b : ℂ) - (a : ℂ) ≠ 0 := by simpa using hhne
    field_simp [hsub_ne]
    ring
  have h1' : |(psi1 b - psi1 a) / (b - a) - (a + b) / 2| =
      ‖(((psi1 b - psi1 a) / (b - a) - (a + b) / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1', hdiff_eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]
    exact div_le_div_of_nonneg_right hE_norm hh_pos.le
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ ρ ∈ Z, ‖((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            (((b : ℂ) ^ (ρ + 1) - (a : ℂ) ^ (ρ + 1)) / ((((b - a : ℝ) : ℂ)) * ρ * (ρ + 1)))‖
        = ∑ ρ ∈ Z, zeroSumTerm a b ρ := by
          refine Finset.sum_congr rfl fun ρ _ => by
            unfold zeroSumTerm; rw [norm_mul, Complex.norm_natCast]
      _ ≤ B := hZ_bd

private lemma psi_sub_theta_small {t : ℝ} (ht_pos : 0 < t) (ht : 4500 ≤ Real.log t) :
    Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤
      (8 / 1000 : ℝ) * t * Real.exp (-((29 / 100 : ℝ) * Real.sqrt (Real.log t))) := by
  set L : ℝ := Real.log t
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hsqL_sq : sqL ^ 2 = L := Real.sq_sqrt (by linarith)
  have ht_ge1 : (1 : ℝ) ≤ t := by
    have := Real.add_one_le_exp L
    rw [Real.exp_log ht_pos] at this
    linarith
  have hsqrt_le : Real.sqrt t = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht_pos]; congr 1; ring
  have hcbrt_le : t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
  have hlog4 := log_four_lt
  have hL_le : L ≤ Real.exp (L / 4) := by
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ L / 4 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at hs
    nlinarith
  have h1 : Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * L ≤ 4 * Real.sqrt t * L := by
    have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
    nlinarith
  have h2 : 4 * Real.sqrt t * L ≤ 4 * Real.exp (3 * L / 4) := by
    rw [hsqrt_le]
    calc 4 * Real.exp (L / 2) * L ≤ 4 * Real.exp (L / 2) * Real.exp (L / 4) := by gcongr
      _ = 4 * Real.exp (3 * L / 4) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h3 : 4 * Real.exp (3 * L / 4) ≤ (8 / 1000 : ℝ) * t * δ := by
    have htd : t * δ = Real.exp (L - lam) := by
      dsimp [δ]
      nth_rw 1 [← Real.exp_log ht_pos]
      rw [← Real.exp_add, sub_eq_add_neg]
    rw [mul_assoc, htd]
    have hgap : 3 * L / 4 + 20 ≤ L - lam := by
      have : L = sqL * sqL := by rw [← sq, hsqL_sq]
      dsimp [lam]; nlinarith
    have h20 : (500 : ℝ) ≤ Real.exp 20 := by
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h20e : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h20e]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he 20
      have hnum : (500 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
      linarith
    calc 4 * Real.exp (3 * L / 4) ≤ (8 / 1000 : ℝ) * Real.exp 20 * Real.exp (3 * L / 4) := by
          nlinarith [Real.exp_pos (3 * L / 4)]
      _ = (8 / 1000 : ℝ) * Real.exp (3 * L / 4 + 20) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (8 / 1000 : ℝ) * Real.exp (L - lam) := by gcongr
  exact h1.trans (h2.trans h3)

private lemma explicit_theta_bound {t : ℝ} (ht_pos : 0 < t) (ht : 4500 ≤ Real.log t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
      (8 / 5 : ℝ) * t * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) := by
  set L : ℝ := Real.log t
  set sqL : ℝ := Real.sqrt L
  set lam : ℝ := (29 / 100 : ℝ) * sqL
  set δ : ℝ := Real.exp (-lam)
  set T : ℝ := Real.exp (3 * lam)
  set h : ℝ := δ * t
  have hδ_ast : Real.exp (-(29 / 100 : ℝ) * sqL) = δ := by dsimp [δ, lam]; congr 1; ring
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hsqL_sq : sqL ^ 2 = L := Real.sq_sqrt (by linarith)
  have hlam_lo : 19453 / 1000 ≤ lam := by dsimp [lam]; linarith
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 / 280000000 := by
    dsimp [δ]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [le_trans exp_19453_ge (Real.exp_le_exp.mpr hlam_lo)]
  have hh_pos : 0 < h := mul_pos hδ_pos ht_pos
  have ht_ge : (10000 : ℝ) ≤ t := by
    have h1 : Real.exp 10 ≤ t := by
      rw [← Real.exp_log ht_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (10000 : ℝ) ≤ Real.exp 10 := by
      have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he 10
      have hnum : (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
      linarith
    linarith
  have hh_le : h ≤ t / 10 := by dsimp [h]; nlinarith
  have hT_ge : 3 ≤ T := by
    dsimp [T]; have := Real.add_one_le_exp (3 * lam); linarith
  obtain ⟨Z, hZ, hEF_t⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi t T (by linarith) hT_ge
  obtain ⟨Zp, hZp, hEF_tp⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi (t + h) T (by linarith) hT_ge
  obtain ⟨Zm, hZm, hEF_tm⟩ := Conjectures.Goldbach.ZetaTruncatedExplicitPsi (t - h) T (by linarith) hT_ge
  have hZp_eq : Zp = Z := Finset.ext fun s => (hZp s).trans (hZ s).symm
  have hZm_eq : Zm = Z := Finset.ext fun s => (hZm s).trans (hZ s).symm
  rw [hZp_eq] at hEF_tp
  rw [hZm_eq] at hEF_tm
  set R : ℝ := 2 * (t + h) ^ 2 * (Real.log T + 5) / T + 4 * (t + h)
  have hlogT_nn : 0 ≤ Real.log T + 5 := by dsimp [T]; rw [Real.log_exp]; linarith
  have hEF_t' : ‖((psi1 t : ℝ) : ℂ) -
      (((t ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (t : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ R := by
    refine hEF_t.trans ?_
    have hsq : t ^ 2 ≤ (t + h) ^ 2 := by nlinarith
    have h1 : 2 * t ^ 2 * (Real.log T + 5) / T ≤ 2 * (t + h) ^ 2 * (Real.log T + 5) / T := by gcongr
    dsimp [R]; linarith
  have hEF_tm' : ‖((psi1 (t - h) : ℝ) : ℂ) -
      ((((t - h) ^ 2 / 2 : ℝ) : ℂ) - ∑ ρ ∈ Z, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((t - h : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))‖ ≤ R := by
    refine hEF_tm.trans ?_
    have hsq : (t - h) ^ 2 ≤ (t + h) ^ 2 := by nlinarith
    have h1 : 2 * (t - h) ^ 2 * (Real.log T + 5) / T ≤ 2 * (t + h) ^ 2 * (Real.log T + 5) / T := by gcongr
    dsimp [R]; linarith
  have hrem_bd : (2 * R) / h ≤ (1 / 1000 : ℝ) * t * δ := by
    dsimp [R]
    have hlogT : Real.log T = 3 * lam := Real.log_exp _
    rw [hlogT]
    have hpart1 : 4 * (t + h) ^ 2 * (3 * lam + 5) / (T * h) ≤ (5 / 10000 : ℝ) * t * δ := by
      have hT_eq : T * h = Real.exp (2 * lam) * t := by
        dsimp [T, h, δ]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hT_eq]
      have hnum : 4 * (t + h) ^ 2 ≤ 5 * t ^ 2 := by nlinarith
      have hlam_exp : (3 * lam + 5) * Real.exp (-lam) ≤ 1 / 10000 := by
        have h1 : 3 * lam + 5 ≤ 4 * lam := by linarith
        have hmono := lin_exp_mono (s0 := 19453 / 1000) (s := lam) (a := 1)
          (by norm_num) hlam_lo (by norm_num)
        have hexp_lo : Real.exp (-(1 : ℝ) * (19453 / 1000)) ≤ 1 / 280000000 := by
          rw [neg_one_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          linarith [exp_19453_ge]
        have hbd : lam * Real.exp (-lam) ≤ (19453 / 1000 : ℝ) * (1 / 280000000 : ℝ) := by
          have := hmono.trans (mul_le_mul_of_nonneg_left hexp_lo (by norm_num))
          simpa using this
        nlinarith [Real.exp_pos (-lam)]
      calc 4 * (t + h) ^ 2 * (3 * lam + 5) / (Real.exp (2 * lam) * t)
          ≤ (5 * t ^ 2) * (3 * lam + 5) / (Real.exp (2 * lam) * t) := by gcongr
        _ = 5 * t * ((3 * lam + 5) * Real.exp (-lam)) * δ := by
            dsimp [δ]
            rw [show Real.exp (2 * lam) = Real.exp lam * Real.exp lam by rw [← Real.exp_add]; ring,
              Real.exp_neg]
            field_simp [ht_pos.ne', (Real.exp_pos lam).ne']
        _ ≤ 5 * t * (1 / 10000 : ℝ) * δ := by gcongr
        _ = (5 / 10000 : ℝ) * t * δ := by ring
    have hpart2 : 8 * (t + h) / h ≤ (5 / 10000 : ℝ) * t * δ := by
      have hth : 8 * (t + h) ≤ 9 * t := by linarith
      have hexp_t : 18000 ≤ δ ^ 2 * t := by
        have h1 : Real.exp (L - 2 * lam) = δ ^ 2 * t := by
          dsimp [δ]
          rw [show Real.exp (-lam) ^ 2 = Real.exp (-(2 * lam)) by rw [← Real.exp_nat_mul]; congr 1; ring]
          nth_rw 1 [← Real.exp_log ht_pos]
          rw [← Real.exp_add]
          congr 1; dsimp [L]; ring
        rw [← h1]
        have h2 : (20 : ℝ) ≤ L - 2 * lam := by
          have : L = sqL * sqL := by rw [← sq, hsqL_sq]
          dsimp [lam]; nlinarith
        have h20 : (18000 : ℝ) ≤ Real.exp 20 := by
          have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h20e : Real.exp 20 = Real.exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h20e]
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) he 20
          have hnum : (18000 : ℝ) ≤ (2.71 : ℝ) ^ 20 := by norm_num
          linarith
        exact h20.trans (Real.exp_le_exp.mpr h2)
      calc 8 * (t + h) / h ≤ (9 * t) / (δ * t) := by
            dsimp [h]; exact div_le_div_of_nonneg_right hth (by positivity)
        _ = 9 / δ := by rw [mul_div_mul_right _ _ ht_pos.ne']
        _ ≤ (5 / 10000 : ℝ) * t * δ := by rw [div_le_iff₀ hδ_pos]; nlinarith
    have hsplit : 2 * (2 * (t + h) ^ 2 * (3 * lam + 5) / T + 4 * (t + h)) / h =
        4 * (t + h) ^ 2 * (3 * lam + 5) / (T * h) + 8 * (t + h) / h := by
      field_simp [hh_pos.ne', (by linarith : T ≠ 0)]; ring
    rw [hsplit]; linarith
  -- Upper bound on psiSum t via (t, t + h)
  have hpsi_hi : psiSum t - t ≤ (1592 / 1000 : ℝ) * t * δ := by
    have h1 := psi_upper_from_psi1 (x := t) (by linarith) hh_pos
    have hz := zero_sum_bound_interval (a := t) (b := t + h) ht_pos ht
      (by linarith) (by linarith) (by dsimp [h]; ring) hZ
    have hdiff := psi1_diff_bound (a := t) (b := t + h) (by linarith) hEF_t' hEF_tp hz
    have hsub : t + h - t = h := by ring
    rw [hsub] at hdiff
    have hpsi_le : psiSum t ≤ (psi1 (t + h) - psi1 t) / h := (le_div_iff₀' hh_pos).mpr h1
    have habs := (abs_le.mp hdiff).2
    dsimp [h] at habs
    linarith
  -- Lower bound on psiSum t via (t - h, t)
  have hpsi_lo : -(1592 / 1000 : ℝ) * t * δ ≤ psiSum t - t := by
    have h1 := psi_lower_from_psi1 (x := t) (by linarith) hh_pos
    have hz := zero_sum_bound_interval (a := t - h) (b := t) ht_pos ht
      (by linarith) (by linarith) (by dsimp [h]; ring) hZ
    have hdiff := psi1_diff_bound (a := t - h) (b := t) (by linarith) hEF_tm' hEF_t' hz
    have hsub : t - (t - h) = h := by ring
    rw [hsub] at hdiff
    have hpsi_ge : (psi1 t - psi1 (t - h)) / h ≤ psiSum t := (div_le_iff₀' hh_pos).mpr h1
    have habs := (abs_le.mp hdiff).1
    dsimp [h] at habs
    linarith
  -- Transfer from psiSum to theta via ExplicitPsiSubTheta
  obtain ⟨hpt_nn, hpt_ub⟩ := Conjectures.Goldbach.ExplicitPsiSubTheta t (by linarith)
  have hdiff_small : Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * L ≤ (8 / 1000 : ℝ) * t * δ :=
    psi_sub_theta_small ht_pos ht
  rw [hδ_ast, abs_le]
  unfold psiSum at hpsi_hi hpsi_lo
  constructor <;> linarith

/-! ### Section 3: Explicit Mertens lower bound on log x >= 4500 -/

private def mertensEnv (t : ℝ) : ℝ :=
  (8 / 5 : ℝ) * t * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t))

private def mertensAntideriv (t : ℝ) : ℝ :=
  -(2 * (8 / 5 : ℝ) / (29 / 100 : ℝ)) *
    (Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) / Real.sqrt (Real.log t))

private lemma mertensAntideriv_hasDerivAt {t : ℝ} (ht_pos : 0 < t) (hL : 4500 ≤ Real.log t) :
    HasDerivAt mertensAntideriv
      ((8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) / (t * Real.log t) *
        (1 + 1 / ((29 / 100 : ℝ) * Real.sqrt (Real.log t)))) t := by
  have hL_pos : 0 < Real.log t := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hL_pos
  have hd_log : HasDerivAt Real.log (1 / t) t := by
    simpa [one_div] using Real.hasDerivAt_log ht_pos.ne'
  have hd_sq : HasDerivAt (fun u => Real.sqrt (Real.log u))
      (1 / (2 * Real.sqrt (Real.log t) * t)) t := by
    have h1 := (Real.hasDerivAt_sqrt hL_pos.ne').comp t hd_log
    exact h1.congr_deriv (by ring)
  have hd_exp : HasDerivAt (fun u => Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log u)))
      (Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) *
        (-(29 / 100 : ℝ) * (1 / (2 * Real.sqrt (Real.log t) * t)))) t := by
    have h1 := (hd_sq.const_mul (-(29 / 100 : ℝ))).exp
    simpa [mul_comm, mul_assoc] using h1
  have hd_div := hd_exp.div hd_sq hsq_pos.ne'
  have hd_full := hd_div.const_mul (-(2 * (8 / 5 : ℝ) / (29 / 100 : ℝ)))
  refine hd_full.congr_deriv ?_
  have hsq2 : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hL_pos.le
  rw [← hsq2]
  simp only [Real.sqrt_sq hsq_pos.le]
  field_simp [ht_pos.ne', hsq_pos.ne']
  ring

private lemma mertens_integrand_le_deriv {t : ℝ} (ht_pos : 0 < t) (hL : 4500 ≤ Real.log t) :
    mertensEnv t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
      (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) / (t * Real.log t) *
        (1 + 1 / ((29 / 100 : ℝ) * Real.sqrt (Real.log t))) := by
  have hL_pos : 0 < Real.log t := by linarith
  have hsq_pos : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hL_pos
  have hrew : mertensEnv t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) =
      (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) / (t * Real.log t) *
        (1 + 1 / Real.log t) := by
    unfold mertensEnv
    field_simp [ht_pos.ne', hL_pos.ne']
  rw [hrew]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcomp : (29 / 100 : ℝ) * Real.sqrt (Real.log t) ≤ Real.log t := by
    have hsq2 : Real.sqrt (Real.log t) ^ 2 = Real.log t := Real.sq_sqrt hL_pos.le
    have h1 : 1 ≤ Real.sqrt (Real.log t) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log t by linarith)
      simpa using this
    nlinarith
  have hdiv : 1 / Real.log t ≤ 1 / ((29 / 100 : ℝ) * Real.sqrt (Real.log t)) :=
    one_div_le_one_div_of_le (by positivity) hcomp
  linarith

private lemma mertens_tail_abs_bound {x₀ : ℝ} (hx₀_pos : 0 < x₀) (hx₀ : 4500 ≤ Real.log x₀) :
    let M0 : ℝ := Real.eulerMascheroniConstant +
      ∑' p : Nat.Primes, (Real.log (1 - 1 / (p.1 : ℝ)) + 1 / (p.1 : ℝ))
    |(∑ p ∈ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        Real.log (Real.log x₀) - M0| ≤
      (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x₀)) *
        (1 / Real.log x₀ + 2 / ((29 / 100 : ℝ) * Real.sqrt (Real.log x₀))) := by
  intro M0
  have hx₀_ge2 : 2 ≤ x₀ := by
    have h1 := Real.add_one_le_exp (Real.log x₀)
    rw [Real.exp_log hx₀_pos] at h1
    linarith
  -- For every x >= x0, bound the difference between x and x0 via MertensAbelBridge
  have hdiff_all : ∀ x : ℝ, x₀ ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
        ((∑ p ∈ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x₀))| ≤
      mertensEnv x / (x * Real.log x) +
        (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x₀)) *
          (1 / Real.log x₀ + 2 / ((29 / 100 : ℝ) * Real.sqrt (Real.log x₀))) := by
    intro x hxx
    have hcontE : ContinuousOn mertensEnv (Set.Icc x₀ x) := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx₀_pos ht.1
      unfold mertensEnv
      exact (ContinuousAt.continuousWithinAt (by fun_prop))
    have hbdE : ∀ t ∈ Set.Icc x₀ x,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ mertensEnv t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx₀_pos ht.1
      have hLt : 4500 ≤ Real.log t := hx₀.trans (Real.log_le_log hx₀_pos ht.1)
      exact explicit_theta_bound ht0 hLt
    have hab := Conjectures.Goldbach.MertensAbelBridge x₀ x mertensEnv hx₀_ge2 hxx hcontE hbdE
    -- Relate Ioc ⌊x0⌋₊ ⌊x⌋₊ to difference of range (⌊·⌋₊ + 1)
    have hsum_diff : (∑ p ∈ (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
      have hsub : (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime ⊆
          (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpr⟩
        have hfl : ⌊x₀⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hxx
        have := Finset.mem_range.mp hr
        omega
      have hsdiff : (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime =
          (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime \ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨by omega, hpr⟩, fun h => by omega⟩
        · rintro ⟨⟨h1, hpr⟩, hnot⟩
          refine ⟨⟨?_, by omega⟩, hpr⟩
          by_contra hle; exact hnot ⟨by omega, hpr⟩
      rw [hsdiff]
      have h1 := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      linarith
    -- Bound integral using mertensAntideriv
    have hint_bd : ∫ t in x₀..x, mertensEnv t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2) ≤
        -mertensAntideriv x₀ := by
      let g' : ℝ → ℝ := fun t =>
        (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log t)) / (t * Real.log t) *
          (1 + 1 / ((29 / 100 : ℝ) * Real.sqrt (Real.log t)))
      have hderiv : ∀ t ∈ Set.uIcc x₀ x, HasDerivAt mertensAntideriv (g' t) t := by
        intro t ht
        rw [Set.uIcc_of_le hxx] at ht
        exact mertensAntideriv_hasDerivAt (lt_of_lt_of_le hx₀_pos ht.1)
          (hx₀.trans (Real.log_le_log hx₀_pos ht.1))
      have hint1 : IntervalIntegrable (fun t => mertensEnv t * (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
          volume x₀ x := by
        apply ContinuousOn.intervalIntegrable_of_Icc hxx
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hx₀_pos ht.1
        have hLt : 0 < Real.log t := by linarith [hx₀.trans (Real.log_le_log hx₀_pos ht.1)]
        have hc_log : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
        have hc_env : ContinuousAt mertensEnv t := by
          unfold mertensEnv
          exact ((continuousAt_const.mul continuousAt_id).mul
            (Real.continuous_exp.continuousAt.comp
              (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hc_log))))
        have hc_num : ContinuousAt (fun u => mertensEnv u * (Real.log u + 1)) t :=
          hc_env.mul (hc_log.add continuousAt_const)
        have hc_den : ContinuousAt (fun u => u ^ 2 * Real.log u ^ 2) t :=
          (continuousAt_id.pow 2).mul (hc_log.pow 2)
        exact (hc_num.div hc_den (by positivity)).continuousWithinAt
      have hint2 : IntervalIntegrable g' volume x₀ x := by
        apply ContinuousOn.intervalIntegrable_of_Icc hxx
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hx₀_pos ht.1
        have hLt : 0 < Real.log t := by linarith [hx₀.trans (Real.log_le_log hx₀_pos ht.1)]
        have hsq : 0 < Real.sqrt (Real.log t) := Real.sqrt_pos.mpr hLt
        have hc_log : ContinuousAt Real.log t := Real.continuousAt_log ht0.ne'
        have hc_sq : ContinuousAt (fun u => Real.sqrt (Real.log u)) t :=
          Real.continuous_sqrt.continuousAt.comp hc_log
        have hc_part1 : ContinuousAt
            (fun u => (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log u)) / (u * Real.log u)) t :=
          (continuousAt_const.mul
            (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hc_sq))).div
            (continuousAt_id.mul hc_log) (by positivity)
        have hden2 : (29 / 100 : ℝ) * Real.sqrt (Real.log t) ≠ 0 := by positivity
        have hc_part2 : ContinuousAt
            (fun u => 1 + 1 / ((29 / 100 : ℝ) * Real.sqrt (Real.log u))) t :=
          continuousAt_const.add
            (continuousAt_const.div (continuousAt_const.mul hc_sq) hden2)
        exact (hc_part1.mul hc_part2).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hxx hint1 hint2 fun t ht =>
        mertens_integrand_le_deriv (lt_of_lt_of_le hx₀_pos ht.1)
          (hx₀.trans (Real.log_le_log hx₀_pos ht.1))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2] at hmono
      have hGx_np : mertensAntideriv x ≤ 0 := by
        unfold mertensAntideriv
        have : 0 ≤ Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x)) / Real.sqrt (Real.log x) := by
          positivity
        nlinarith
      linarith
    have hE0_eq : mertensEnv x₀ / (x₀ * Real.log x₀) + (-mertensAntideriv x₀) =
        (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x₀)) *
          (1 / Real.log x₀ + 2 / ((29 / 100 : ℝ) * Real.sqrt (Real.log x₀))) := by
      unfold mertensEnv mertensAntideriv
      have hL0 : Real.log x₀ ≠ 0 := by linarith
      have hsq0 : Real.sqrt (Real.log x₀) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hx₀_pos.ne', hL0, hsq0]
    have hab_rew : (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) -
        ((∑ p ∈ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x₀)) =
        (∑ p ∈ (Finset.Ioc ⌊x₀⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log x) - Real.log (Real.log x₀)) := by
      rw [hsum_diff]; ring
    rw [hab_rew]
    linarith
  -- Pass x -> atTop using Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
  set c0 : ℝ := (∑ p ∈ (Finset.range (⌊x₀⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      Real.log (Real.log x₀)
  set B : ℝ := (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x₀)) *
      (1 / Real.log x₀ + 2 / ((29 / 100 : ℝ) * Real.sqrt (Real.log x₀)))
  have hlim_lhs : Tendsto (fun x : ℝ =>
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - c0|)
      atTop (𝓝 |M0 - c0|) :=
    (Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7.sub tendsto_const_nhds).abs
  have hlim_env : Tendsto (fun x : ℝ => mertensEnv x / (x * Real.log x)) atTop (𝓝 0) := by
    refine squeeze_zero' (f := fun x => mertensEnv x / (x * Real.log x))
      (g := fun x => (8 / 5 : ℝ) / Real.log x) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop x₀] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le hx₀_pos hx
      have hL : 0 < Real.log x := by linarith [hx₀.trans (Real.log_le_log hx₀_pos hx)]
      unfold mertensEnv; positivity
    · filter_upwards [eventually_ge_atTop x₀] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le hx₀_pos hx
      have hL : 0 < Real.log x := by linarith [hx₀.trans (Real.log_le_log hx₀_pos hx)]
      unfold mertensEnv
      have hrew : (8 / 5 : ℝ) * x * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x)) / (x * Real.log x) =
          (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x)) / Real.log x := by
        field_simp [hx0.ne', hL.ne']
      rw [hrew]
      have he1 : Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [Real.sqrt_nonneg (Real.log x)]
      exact div_le_div_of_nonneg_right (by nlinarith) hL.le
    · have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      simpa [div_eq_mul_inv] using hinv.const_mul (8 / 5 : ℝ)
  have hlim_rhs : Tendsto (fun x : ℝ => mertensEnv x / (x * Real.log x) + B) atTop (𝓝 B) := by
    simpa using hlim_env.add tendsto_const_nhds
  have hle_lim := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_ge_atTop x₀ |>.mono fun x hx => hdiff_all x hx)
  simpa [c0, B, abs_sub_comm] using hle_lim

private lemma range_floor_succ_le_ceil_add {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + 1 / x := by
  by_cases hle : ⌊x⌋₊ + 1 ≤ ⌈x⌉₊
  · have hsub : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆ (Finset.range ⌈x⌉₊).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono hle)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ _ _ => by positivity)
    linarith [show (0 : ℝ) ≤ 1 / x by positivity]
  · have hgt : ⌈x⌉₊ < ⌊x⌋₊ + 1 := Nat.lt_of_not_ge hle
    have hle2 : ⌊x⌋₊ ≤ ⌈x⌉₊ := by
      have : (⌊x⌋₊ : ℝ) ≤ (⌈x⌉₊ : ℝ) := le_trans (Nat.floor_le (by linarith)) (Nat.le_ceil x)
      exact_mod_cast this
    have heq : ⌈x⌉₊ = ⌊x⌋₊ := by omega
    have hfl_eq : (⌊x⌋₊ : ℝ) = x := by
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      rw [heq] at h2; linarith
    rw [heq, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hpr
    · rw [Finset.sum_insert (by simp), hfl_eq]; linarith
    · linarith [show (0 : ℝ) ≤ 1 / x by positivity]

private lemma mertens_numeric_final {x : ℝ} (hx_pos : 0 < x) (hL : 4500 ≤ Real.log x) :
    (8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * Real.sqrt (Real.log x)) *
      (1 / Real.log x + 2 / ((29 / 100 : ℝ) * Real.sqrt (Real.log x))) + 1 / x ≤
      2964e-9 / Real.log x := by
  set L : ℝ := Real.log x
  set sqL : ℝ := Real.sqrt L
  have hsqL_lo : (6708 / 100 : ℝ) ≤ sqL := by
    have h1 : (6708 / 100 : ℝ) ^ 2 ≤ L := by linarith [show (6708 / 100 : ℝ) ^ 2 ≤ 4500 by norm_num]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6708 / 100)] using Real.sqrt_le_sqrt h1
  have hsqL_sq : sqL ^ 2 = L := Real.sq_sqrt (by linarith)
  -- Show L * (LHS) <= 2964e-9
  rw [le_div_iff₀ (by linarith : 0 < L)]
  have h1 : L * ((8 / 5 : ℝ) * Real.exp (-(29 / 100 : ℝ) * sqL) *
      (1 / L + 2 / ((29 / 100 : ℝ) * sqL))) =
      (8 / 5 : ℝ) * (Real.exp (-(29 / 100 : ℝ) * sqL) +
        (200 / 29 : ℝ) * (sqL * Real.exp (-(29 / 100 : ℝ) * sqL))) := by
    rw [← hsqL_sq]
    have hne : sqL ≠ 0 := by linarith
    field_simp [hne]; ring
  have hmono := lin_exp_mono (s0 := 6708 / 100) (s := sqL) (a := 29 / 100)
    (by norm_num) hsqL_lo (by norm_num)
  have hexp_s0 : Real.exp (-(29 / 100 : ℝ) * (6708 / 100)) ≤ 1 / 280000000 := by
    have h1' : (19453 / 1000 : ℝ) ≤ (29 / 100 : ℝ) * (6708 / 100) := by norm_num
    have h2' := le_trans exp_19453_ge (Real.exp_le_exp.mpr h1')
    rw [show -(29 / 100 : ℝ) * (6708 / 100) = -((29 / 100 : ℝ) * (6708 / 100)) by ring,
      Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  have hexp_sq : Real.exp (-(29 / 100 : ℝ) * sqL) ≤ 1 / 280000000 :=
    (Real.exp_le_exp.mpr (by linarith)).trans hexp_s0
  have hlin_bd : sqL * Real.exp (-(29 / 100 : ℝ) * sqL) ≤ (6708 / 100 : ℝ) * (1 / 280000000 : ℝ) :=
    hmono.trans (mul_le_mul_of_nonneg_left hexp_s0 (by norm_num))
  have hterm2 : L * (1 / x) ≤ 1 / 1000000000 := by
    have hx_eq : x = Real.exp L := (Real.exp_log hx_pos).symm
    rw [hx_eq, mul_one_div, div_le_iff₀ (Real.exp_pos L)]
    have h1' : L ^ 3 / 6 ≤ Real.exp L := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ L by linarith) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
      nlinarith
    have h2' : L ^ 4 / 24 ≤ Real.exp L := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ L by linarith) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one] at h
      nlinarith
    have h3' : 1000000000 * L ≤ L ^ 4 / 24 := by
      have : (4500 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
      have hnum : (24000000000 : ℝ) ≤ (4500 : ℝ) ^ 3 := by norm_num
      nlinarith
    nlinarith
  have hnum_tot : (8 / 5 : ℝ) * (1 / 280000000 + (200 / 29 : ℝ) * ((6708 / 100 : ℝ) * (1 / 280000000 : ℝ))) +
      1 / 1000000000 ≤ 2964e-9 := by norm_num
  rw [add_mul, mul_comm _ L, mul_comm (1 / x) L, h1]
  linarith

end
end Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369_aux

theorem Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), Real.exp (100 : ℝ) < x2 → (4500 : ℝ) ≤ Real.log x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  dsimp only
  intro x hx100 hL
  have hx_pos : 0 < x := lt_trans (Real.exp_pos 100) hx100
  have hx_ge2 : 2 ≤ x := by
    have := Real.add_one_le_exp (100 : ℝ)
    linarith
  have htail := Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369_aux.mertens_tail_abs_bound hx_pos hL
  dsimp only at htail
  have hlo := (abs_le.mp htail).1
  have hceil := Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369_aux.range_floor_succ_le_ceil_add hx_ge2
  have hnum := Conjectures.Cuts.Taskcc799f7fef0cab0c95f43369_aux.mertens_numeric_final hx_pos hL
  linarith

