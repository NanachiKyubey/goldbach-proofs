import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwDecompCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Switched Mellin Spectral Factorization & Character-Sum Bridge (`SwDecompSpectral.lean`)

Layer 3 of the switched analytic decomposition bridge:
1. Unified critical-line Mellin kernel norm `swMellinKerNorm`, mode prefactor `swMellinPref`,
   evenness, continuity, and `Ioi 0` integrability of `log(4+t)^k * swMellinKerNorm` (`k ≤ 2`).
2. Unified trilinear Mellin factorization bound `norm_famNonPrincSum_le_integral` covering both
   `.quad` (`quadMajorantKernelC`) and `.linear` (dyadic staircase `logSmoothLinearKernelC`).
3. Trapezoid prime-sum reduction `swTrapPrimeCharSum_eq_trapezoidPrimeSum`, nonprincipal conductor
   inequality `coprimeDirichletCharMul_cond_gt_one`, `DecompPrimeL2Bounds → mixed_char_{l2,l1}_bound`,
   active-pair log bound `activePairs_log_le_cap`, and `effInterpWeight` interpolation identities.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

open BuchstabSwitchingK2.FiniteSlabs
open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter

noncomputable section

private lemma continuous_finset_sum_sw {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) (f : ι → ℝ → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hpt : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_crit_line : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma continuous_mellinLogSmooth_crit :
    Continuous (fun t : ℝ => mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  unfold mellinLogSmoothLinear
  have hz : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℂ) * I) + 1) :=
    continuous_crit_line.add continuous_const
  have hne : ∀ t : ℝ, ((1 / 1000 : ℝ) : ℂ) * (((1 / 2 : ℂ) + (t : ℂ) * I) + 1) ^ 2 ≠ 0 := by
    intro t
    have hz0 : ((1 / 2 : ℂ) + (t : ℂ) * I) + 1 ≠ 0 :=
      Complex.ne_zero_of_re_pos (by simp; norm_num)
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hz0)
  exact ((Complex.continuous_exp.comp (hz.mul continuous_const)).sub continuous_const).div
    (continuous_const.mul (hz.pow 2)) hne

/-! ## Section 1: Unified Mellin Kernel Norm, Prefactor & Integrability -/

/-- Critical-line Mellin kernel norm for `.quad` and `.linear` (`Δ = 1/1000`). -/
def swMellinKerNorm (mode : WeightMode) (t : ℝ) : ℝ :=
  match mode with
  | .quad => ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
  | .linear => ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖

/-- Exact mode prefactor multiplying `√N` in `swMellinNorm c N Z * (X * V_N(Z))`. -/
def swMellinPref (c : FiniteCellCert) (N : ℕ) : ℝ :=
  match c.mode with
  | .quad => betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps
  | .linear =>
    ∑ i ∈ Finset.range (c.primeLogSteps + 1),
      linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i

theorem swMellinKerNorm_nonneg (mode : WeightMode) (t : ℝ) :
    0 ≤ swMellinKerNorm mode t := by
  cases mode <;> exact norm_nonneg _

theorem swMellinKerNorm_even (mode : WeightMode) (t : ℝ) :
    swMellinKerNorm mode (-t) = swMellinKerNorm mode t := by
  cases mode with
  | quad =>
    unfold swMellinKerNorm
    rw [norm_mellinQuad_crit, norm_mellinQuad_crit]
    simp
  | linear =>
    unfold swMellinKerNorm mellinLogSmoothLinear
    set z : ℂ := ((1 / 2 : ℂ) + (t : ℂ) * I) + 1
    have hconj : ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) + 1 = starRingEnd ℂ z := by
      apply Complex.ext <;> simp [z]
    rw [hconj]
    have hstar :
        (Complex.exp (starRingEnd ℂ z * ((1 / 1000 : ℝ) : ℂ)) - 1) /
            (((1 / 1000 : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2) =
          starRingEnd ℂ ((Complex.exp (z * ((1 / 1000 : ℝ) : ℂ)) - 1) /
            (((1 / 1000 : ℝ) : ℂ) * z ^ 2)) := by
      have h1000 : starRingEnd ℂ ((1 / 1000 : ℝ) : ℂ) = ((1 / 1000 : ℝ) : ℂ) := Complex.conj_ofReal _
      have hexp : Complex.exp (starRingEnd ℂ z * ((1 / 1000 : ℝ) : ℂ)) =
          starRingEnd ℂ (Complex.exp (z * ((1 / 1000 : ℝ) : ℂ))) := by
        rw [← Complex.exp_conj, map_mul, h1000]
      rw [hexp]
      rw [map_div₀, map_sub, map_one, map_mul, h1000, map_pow]
    rw [hstar, Complex.norm_conj]

theorem continuous_swMellinKerNorm (mode : WeightMode) :
    Continuous (swMellinKerNorm mode) := by
  cases mode with
  | quad =>
    have heq : swMellinKerNorm .quad =
        fun t : ℝ => 1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
      funext norm_mellinQuad_crit
    rw [heq]
    refine Continuous.div continuous_const ?_ fun t =>
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Real.continuous_sqrt.comp (((continuous_pow 2).add continuous_const).mul ((continuous_pow 2).add continuous_const))
  | linear =>
    exact continuous_mellinLogSmooth_crit.norm

theorem swMellinKerNorm_le_const_div_sq (mode : WeightMode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → swMellinKerNorm mode t ≤ C / t ^ 2 := by
  cases mode with
  | quad =>
    refine ⟨1, zero_le_one, fun t ht => ?_⟩
    unfold swMellinKerNorm
    rw [norm_mellinQuad_crit]
    apply one_div_le_one_div_of_le (sq_pos_of_pos ht)
    rw [Real.le_sqrt (sq_nonneg t) (by positivity)]
    nlinarith
  | linear =>
    refine ⟨Real.exp (3 / 2000 : ℝ) * 2000, by positivity, fun t ht => ?_⟩
    unfold swMellinKerNorm
    have hbd := (norm_mellinLogSmoothLinear_crit_bounds (Δ := 1 / 1000) (by norm_num) t).2 ht.ne'
    refine hbd.2.trans (le_of_eq ?_)
    ring

theorem integrableOn_log_pow_mul_swMellinKerNorm_Ioi (mode : WeightMode) {k : ℕ} (hk : k ≤ 2) :
    IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k * swMellinKerNorm mode t) (Ioi (0 : ℝ)) volume := by
  obtain ⟨C, hC0, hC⟩ := swMellinKerNorm_le_const_div_sq mode
  have hcont : ContinuousOn (fun t : ℝ => Real.log (4 + t) ^ k * swMellinKerNorm mode t) (Ici (0 : ℝ)) := by
    refine ContinuousOn.mul ?_ (continuous_swMellinKerNorm mode).continuousOn
    refine ContinuousOn.pow ?_ k
    exact ContinuousOn.log (continuous_const.add continuous_id).continuousOn fun t ht => by
      linarith [Set.mem_Ici.mp ht]
  have h1 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k * swMellinKerNorm mode t) (Ioc (0 : ℝ) 1) volume :=
    (hcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ k * swMellinKerNorm mode t) (Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => (C * 128) * t ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).const_mul (C * 128)
    have hsub_ici : Ioi (1 : ℝ) ⊆ Ici (0 : ℝ) := fun t ht => Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp ht])
    refine hdom.mono' ((hcont.mono hsub_ici).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog_nn : 0 ≤ Real.log (4 + t) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hlog_nn k) (swMellinKerNorm_nonneg mode t))]
    have hlog_le : Real.log (4 + t) ≤ 8 * t ^ (1 / 4 : ℝ) := by
      have h4t : 4 + t ≤ 5 * t := by linarith
      have h1' : Real.log (4 + t) = 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      have h2' : Real.log ((4 + t) ^ (1 / 4 : ℝ)) ≤ (4 + t) ^ (1 / 4 : ℝ) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)).trans (by linarith)
      have h3' : (4 + t) ^ (1 / 4 : ℝ) ≤ (5 * t) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h4t (by norm_num)
      have h5 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have hlt : (5 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
        have := Real.rpow_le_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; exact this
      rw [h1']
      calc 4 * Real.log ((4 + t) ^ (1 / 4 : ℝ))
          ≤ 4 * (5 * t) ^ (1 / 4 : ℝ) := by linarith
        _ = 4 * (5 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) ht0.le]; ring
        _ ≤ 4 * 2 * t ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _)
        _ = 8 * t ^ (1 / 4 : ℝ) := by ring
    have hpow_le : Real.log (4 + t) ^ k ≤ 128 * t ^ (1 / 2 : ℝ) := by
      have ht14_ge : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht1.le (by norm_num)
      have ht12_ge : (1 : ℝ) ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht1.le (by norm_num)
      have hsq14 : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
      have hle2 : k = 0 ∨ k = 1 ∨ k = 2 := by lia
      rcases hle2 with rfl | rfl | rfl
      · simp; linarith
      · simp only [pow_one]
        have h14_le_12 : t ^ (1 / 4 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
        linarith
      · have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
        calc Real.log (4 + t) ^ 2 ≤ (8 * t ^ (1 / 4 : ℝ)) ^ 2 := hsq
          _ = 64 * (t ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 64 * t ^ (1 / 2 : ℝ) := by rw [hsq14]
          _ ≤ 128 * t ^ (1 / 2 : ℝ) := by linarith
    have ht_exp : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
      rw [show t ^ 2 = t ^ (2 : ℝ) from (Real.rpow_two t).symm, ← Real.rpow_sub ht0]
      norm_num
    calc Real.log (4 + t) ^ k * swMellinKerNorm mode t
        ≤ (128 * t ^ (1 / 2 : ℝ)) * (C / t ^ 2) :=
          mul_le_mul hpow_le (hC t ht0) (swMellinKerNorm_nonneg mode t) (by positivity)
      _ = (C * 128) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by ring
      _ = (C * 128) * t ^ (-(3 / 2 : ℝ)) := by rw [ht_exp]
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) = Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h1.union h2

theorem integrableOn_swMellinKerNorm_Ioi (mode : WeightMode) :
    IntegrableOn (swMellinKerNorm mode) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_log_pow_mul_swMellinKerNorm_Ioi mode (k := 0) (by lia)

theorem integrableOn_log_mul_swMellinKerNorm_Ioi (mode : WeightMode) :
    IntegrableOn (fun t : ℝ => Real.log (4 + t) * swMellinKerNorm mode t) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_log_pow_mul_swMellinKerNorm_Ioi mode (k := 1) (by lia)

theorem integrableOn_log_sq_mul_swMellinKerNorm_Ioi (mode : WeightMode) :
    IntegrableOn (fun t : ℝ => Real.log (4 + t) ^ 2 * swMellinKerNorm mode t) (Ioi (0 : ℝ)) volume := by
  simpa using integrableOn_log_pow_mul_swMellinKerNorm_Ioi mode (k := 2) (by lia)

theorem integrable_swMellinKerNorm_univ (mode : WeightMode) :
    Integrable (swMellinKerNorm mode) volume := by
  have hioi : IntegrableOn (swMellinKerNorm mode) (Ioi (0 : ℝ)) volume :=
    integrableOn_swMellinKerNorm_Ioi mode
  have hzero : IntegrableOn (swMellinKerNorm mode) ({0} : Set ℝ) volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_singleton 0)]
    exact integrable_zero_measure
  have hici : IntegrableOn (swMellinKerNorm mode) (Ici (0 : ℝ)) volume := by
    have hun : ({0} : Set ℝ) ∪ Ioi (0 : ℝ) = Ici (0 : ℝ) := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [← hun]; exact hzero.union hioi
  have hiic : IntegrableOn (swMellinKerNorm mode) (Iic (0 : ℝ)) volume := by
    have h := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := swMellinKerNorm mode) (s := Ici (0 : ℝ)) |>.mpr hici
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext t; simp
    rw [hpre] at h
    exact h.congr_fun (fun t _ => swMellinKerNorm_even mode t) measurableSet_Iic
  have hu : IntegrableOn (swMellinKerNorm mode) (Iic (0 : ℝ) ∪ Ioi (0 : ℝ)) volume := hiic.union hioi
  rw [Set.Iic_union_Ioi, integrableOn_univ] at hu
  exact hu

theorem swMellinPref_nonneg {c : FiniteCellCert} {N : ℕ} (hN2 : 2 ≤ N)
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    0 ≤ swMellinPref c N := by
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  unfold swMellinPref
  cases hmode : c.mode with
  | quad =>
    obtain ⟨hK4, hHK⟩ := hJ4 hmode
    unfold betaLogMellinBound
    simp only [hK4, ↓reduceIte]
    have hsum_le : ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
        (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) ≤ harmonicSum c.primeLogSteps := by
      unfold harmonicSum
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h15 : (15 : ℝ) ≤ (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) := by nlinarith only [hj1]
      nlinarith only [h15, hj1]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
        (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hfac_le1 : 1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) ≤ 1 := by
      have : 0 ≤ harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) := by
        unfold harmonicSum; exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    have hprod_le : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
        (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) ≤
        Real.log (N : ℝ) := by nlinarith only [hfac_le1, hsum_le, hsum_nn, hHK]
    have hdiv_le1 : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
        (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) /
        Real.log (N : ℝ) ≤ 1 := (div_le_one hL).mpr hprod_le
    linarith
  | linear =>
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (linearProfileCoeff_nonneg hL hK i) (linearProfileScale_pos i).le

theorem swMellinNorm_div_PR_mul_normalizer (c : FiniteCellCert) {N : ℕ} {Z : ℝ} {E_h : Finset ℕ}
    (heven : Even N) (hN_pos : 0 < N) (hE3 : ∀ p ∈ E_h, 3 ≤ p) :
    (swMellinNorm c N Z / P_R E_h N) * (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z) =
      (Real.log (N : ℝ) * Real.sqrt (N : ℝ) * swMellinPref c N) / P_R E_h N := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
  have hVZ : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hPR : 0 < P_R E_h N := P_R_pos hE3 N
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNR.le
  unfold swMellinNorm swMellinPref weightNormalizer
  cases c.mode with
  | quad =>
    field_simp [hsqN.ne', hVZ.ne', hPR.ne']
    rw [hsq]
  | linear =>
    field_simp [hsqN.ne', hVZ.ne', hPR.ne']
    rw [hsq]

/-! ## Section 2: Unified Trilinear Mellin Factorization on `famNonPrincSum` -/

/-- Pointwise norm of the three character sums `‖S_Q‖ * ‖S_R‖ * ‖S_S‖` for family `f` at `(χ, t)`. -/
def famCharTripleNorm (k : ℕ) (sp : QrCertSpec) (f : FamilyWitness) (N : ℕ)
    {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) : ℝ :=
  ‖primeCharSum (famQSet N sp) (fun _ => 1) χ t‖ *
  ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t‖ *
  ‖primeCharSum (famSSet k N f) (famSWeight k f) χ t‖

/-- Nonprincipal critical-line integrand for family `f` (before multiplying by `√N * swMellinPref c N`). -/
def famSpecIntegrand (k : ℕ) (c : FiniteCellCert) (T_N H_N : List (ℕ × ℕ))
    (cap N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) (t : ℝ) : ℝ :=
  let E_tN := (T_N.map Prod.fst).toFinset
  let E_hN := (H_N.map Prod.fst).toFinset
  let w : Finset ℕ → ℝ := fun D => rosserSubsetWeight false cap (T_N ++ H_N) D
  swMellinKerNorm c.mode t *
    ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
      (|upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| /
          (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
            else Finset.univ),
            famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t

private lemma continuous_primeCharSum (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    Continuous (fun t : ℝ => primeCharSum P w χ t) := by
  unfold primeCharSum
  refine continuous_finset_sum_sw P _ fun p hp => continuous_const.mul ?_
  have hp0 : 0 < (p : ℂ).re := by simp [Nat.cast_pos.mpr (hP p hp)]
  exact Continuous.cpow continuous_const continuous_crit_line.neg fun _ => Or.inl hp0

private lemma norm_primeCharSum_le_card (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (w : ℕ → ℝ) {d : ℕ} (χ : DirichletCharacter ℂ d) (t : ℝ) :
    ‖primeCharSum P w χ t‖ ≤ ∑ p ∈ P, |w p| := by
  unfold primeCharSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real]
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP p hp)
  have hcpow : ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR]
    have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
    rw [hre, Real.rpow_neg hpR.le]
    have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (hP p hp)) (by norm_num)
    exact inv_le_one_of_one_le₀ hge1
  have hchi : ‖χ (p : ZMod d)‖ ≤ 1 := by
    by_cases hu : IsUnit (p : ZMod d)
    · obtain ⟨v, hv⟩ := hu; rw [← hv, χ.unit_norm_eq_one v]
    · rw [χ.map_nonunit hu, norm_zero]; exact zero_le_one
  calc |w p| * ‖χ (p : ZMod d)‖ * ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖
      ≤ |w p| * 1 * 1 := by gcongr
    _ = |w p| := by ring

private lemma famQSet_pos {N : ℕ} {sp : QrCertSpec} {q : ℕ} (hq : q ∈ famQSet N sp) : 0 < q :=
  (mem_swSharpPrimes_iff.mp hq).1.pos

private lemma famRSet_pos {k N : ℕ} {sp : QrCertSpec} {f : FamilyWitness} {r : ℕ}
    (hr : r ∈ famRSet k N sp f) : 0 < r := by
  cases f with
  | single _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
  | hybrid _ _ _ _ _ _ => exact (mem_swSharpPrimes_iff.mp hr).1.pos
  | double _ _ rI _ _ =>
    unfold famRSet at hr
    cases hg : envLookupBMax k rI with
    | none => simp [hg] at hr
    | some _ => simp only [hg] at hr; exact (mem_swSharpPrimes_iff.mp hr).1.pos

private lemma famSSet_pos {k N : ℕ} {f : FamilyWitness} {s : ℕ}
    (hs : s ∈ famSSet k N f) : 0 < s := by
  unfold famSSet at hs
  cases hg : envLookupBMax k (fwSWinIdx f) with
  | none => simp [hg] at hs
  | some _ => simp only [hg] at hs; exact (mem_swSharpPrimes_iff.mp hs).1.pos

private lemma integrable_finset_sum_sw {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t : ℝ => ∑ i ∈ s, f i t) volume := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hpt : (fun t : ℝ => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun t => ∑ i ∈ s, f i t) volume :=
      integrable_finset_sum_sw s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hpt, integral_add hfa hfs, Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem integrable_famSpecIntegrand (k : ℕ) (c : FiniteCellCert) (T_N H_N : List (ℕ × ℕ))
    (cap N : ℕ) (sp : QrCertSpec) (f : FamilyWitness) :
    Integrable (famSpecIntegrand k c T_N H_N cap N sp f) volume := by
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  set w : Finset ℕ → ℝ := fun D => rosserSubsetWeight false cap (T_N ++ H_N) D
  set B_Q : ℝ := ∑ _q ∈ famQSet N sp, |(1 : ℝ)|
  set B_R : ℝ := ∑ r ∈ famRSet k N sp f, |famRWeight k sp f r|
  set B_S : ℝ := ∑ s ∈ famSSet k N f, |famSWeight k f s|
  set B_tot : ℝ :=
    ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
      (|upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| /
          (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
        ∑ _ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ _χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
            else Finset.univ),
            (B_Q * B_R * B_S)
  have hcont : Continuous (famSpecIntegrand k c T_N H_N cap N sp f) := by
    unfold famSpecIntegrand
    refine (continuous_swMellinKerNorm c.mode).mul ?_
    refine continuous_finset_sum_sw _ _ fun p _ => continuous_const.mul ?_
    refine continuous_finset_sum_sw _ _ fun ψ_h _ => continuous_finset_sum_sw _ _ fun χ_t _ => ?_
    unfold famCharTripleNorm
    exact ((continuous_primeCharSum _ (fun _ h => famQSet_pos h) _ _).norm.mul
      (continuous_primeCharSum _ (fun _ h => famRSet_pos h) _ _).norm).mul
      (continuous_primeCharSum _ (fun _ h => famSSet_pos h) _ _).norm
  refine ((integrable_swMellinKerNorm_univ c.mode).const_mul B_tot).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  have hnn : 0 ≤ famSpecIntegrand k c T_N H_N cap N sp f t := by
    unfold famSpecIntegrand
    refine mul_nonneg (swMellinKerNorm_nonneg c.mode t) (Finset.sum_nonneg fun p _ => ?_)
    refine mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun ψ_h _ => Finset.sum_nonneg fun χ_t _ => ?_)
    unfold famCharTripleNorm; positivity
  rw [Real.norm_of_nonneg hnn]
  unfold famSpecIntegrand
  rw [mul_comm B_tot]
  refine mul_le_mul_of_nonneg_left ?_ (swMellinKerNorm_nonneg c.mode t)
  refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun ψ_h _ => Finset.sum_le_sum fun χ_t _ => ?_
  unfold famCharTripleNorm
  have h1 := norm_primeCharSum_le_card (famQSet N sp) (fun _ h => famQSet_pos h) (fun _ => 1)
    (coprimeDirichletCharMul ψ_h χ_t) t
  have h2 := norm_primeCharSum_le_card (famRSet k N sp f) (fun _ h => famRSet_pos h) (famRWeight k sp f)
    (coprimeDirichletCharMul ψ_h χ_t) t
  have h3 := norm_primeCharSum_le_card (famSSet k N f) (fun _ h => famSSet_pos h)
    (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)

private def swKernC (c : FiniteCellCert) (N : ℕ) (t : ℝ) : ℂ :=
  match c.mode with
  | .quad =>
    mellinQuadMajorant c.primeLogSteps (Real.log (N : ℝ)) ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  | .linear =>
    (∑ i ∈ Finset.range (c.primeLogSteps + 1),
      ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
        (((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) *
      mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)

private lemma norm_swKernC_le {c : FiniteCellCert} {N : ℕ} (hN2 : 2 ≤ N)
    (hH_lt : c.mode = .quad → harmonicSum c.primeLogSteps < Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) (t : ℝ) :
    ‖swKernC c N t‖ ≤ Real.sqrt (N : ℝ) * swMellinPref c N * swMellinKerNorm c.mode t := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  unfold swKernC
  cases hmode : c.mode with
  | quad =>
    rw [norm_mul]
    have hN_norm : ‖(N : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt (N : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNR, Real.sqrt_eq_rpow]
      congr 1; simp
    have hmq := norm_mellinQuadMajorant_crit_le c.primeLogSteps hL (hH_lt hmode) t
    have hker : swMellinKerNorm .quad t = 1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4)) :=
      norm_mellinQuad_crit t
    have hpref : swMellinPref c N = betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps := by
      simp [swMellinPref, hmode]
    rw [hN_norm, hker, hpref]
    calc ‖mellinQuadMajorant c.primeLogSteps (Real.log (N : ℝ)) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ * Real.sqrt (N : ℝ)
        ≤ (betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps /
            Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4))) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right hmq (Real.sqrt_nonneg _)
      _ = Real.sqrt (N : ℝ) * betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps *
            (1 / Real.sqrt ((t ^ 2 + 9 / 4) * (t ^ 2 + 25 / 4))) := by ring
  | linear =>
    rw [norm_mul]
    have hpref : swMellinPref c N =
        ∑ i ∈ Finset.range (c.primeLogSteps + 1),
          linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i := by
      simp [swMellinPref, hmode]
    rw [hpref]
    have hsum_le :
        ‖∑ i ∈ Finset.range (c.primeLogSteps + 1),
          ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
            (((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
        Real.sqrt (N : ℝ) *
          ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hci_nn : 0 ≤ linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i :=
        linearProfileCoeff_nonneg hL hK i
      have hsi_pos : 0 < linearProfileScale i := linearProfileScale_pos i
      have hsi_le1 : linearProfileScale i ≤ 1 := by
        unfold linearProfileScale
        split_ifs
        · exact le_rfl
        · exact sub_le_self 1 (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hci_nn hsi_pos.le),
        Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hsi_pos hNR)]
      have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
      rw [hre, ← Real.sqrt_eq_rpow, Real.sqrt_mul hsi_pos.le]
      have hsq_le1 : Real.sqrt (linearProfileScale i) ≤ 1 := Real.sqrt_le_one.mpr hsi_le1
      have hfac_nn : 0 ≤ linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i :=
        mul_nonneg hci_nn hsi_pos.le
      calc (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) *
            (Real.sqrt (linearProfileScale i) * Real.sqrt (N : ℝ))
          ≤ (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) *
            (1 * Real.sqrt (N : ℝ)) := by gcongr
        _ = Real.sqrt (N : ℝ) * (linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i) := by ring
    exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)

private lemma integrable_swKernC {c : FiniteCellCert} {N : ℕ} (hN2 : 2 ≤ N)
    (hH_lt : c.mode = .quad → harmonicSum c.primeLogSteps < Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    Integrable (swKernC c N) volume := by
  have hN_pos : 0 < N := by lia
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  have haesm : AEStronglyMeasurable (swKernC c N) volume := by
    unfold swKernC
    cases hmode : c.mode with
    | quad =>
      exact (verticalIntegrable_mellinQuadMajorant_half c.primeLogSteps hL (hH_lt hmode)).aestronglyMeasurable.mul
        (Continuous.cpow continuous_const continuous_crit_line fun _ => Or.inl (by simp [hNR])).aestronglyMeasurable
    | linear =>
      refine ((continuous_finset_sum_sw _ _ fun i _ => continuous_const.mul ?_).mul
        continuous_mellinLogSmooth_crit).aestronglyMeasurable
      exact Continuous.cpow continuous_const continuous_crit_line fun _ =>
        Or.inl (by simp [mul_pos (linearProfileScale_pos i) hNR])
  refine ((integrable_swMellinKerNorm_univ c.mode).const_mul (Real.sqrt (N : ℝ) * swMellinPref c N)).mono'
    haesm ?_
  filter_upwards with t
  simpa [mul_assoc] using norm_swKernC_le hN2 hH_lt hK t

private lemma char_trilinear_mellin_fac {k : ℕ} {c : FiniteCellCert} {N : ℕ}
    {sp : QrCertSpec} {f : FamilyWitness}
    (hN2 : 2 ≤ N)
    (hH_lt : c.mode = .quad → harmonicSum c.primeLogSteps < Real.log (N : ℝ))
    {d : ℕ} (χ : DirichletCharacter ℂ d) :
    (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
      ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
        χ ((q * r * s : ℕ) : ZMod d) * swKernelC c N (q * r * s)) =
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ t : ℝ,
        primeCharSum (famQSet N sp) (fun _ => 1) χ t *
        primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
        primeCharSum (famSSet k N f) (famSWeight k f) χ t * swKernC c N t := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by lia : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by lia : 1 < N))
  unfold swKernelC swKernC
  cases hmode : c.mode with
  | quad =>
    have hfac := trilinear_mellin_factorization_quadMajorant c.primeLogSteps hL (hH_lt hmode) χ
      (famQSet N sp) (famRSet k N sp f) (famSSet k N f)
      (fun _ h => famQSet_pos h) (fun _ h => famRSet_pos h) (fun _ h => famSSet_pos h)
      (fun _ => 1) (fun r => (famRWeight k sp f r : ℂ)) (fun s => (famSWeight k f s : ℂ)) hNR
    have hlhs :
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            χ ((q * r * s : ℕ) : ZMod d) *
            quadMajorantKernelC c.primeLogSteps (Real.log (N : ℝ)) (((q * r * s : ℕ) : ℝ) / (N : ℝ))) =
        ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          1 * ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
            quadMajorantKernelC c.primeLogSteps (Real.log (N : ℝ)) (((q * r * s : ℕ) : ℝ) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      simp only [one_mul, Nat.cast_mul]
    rw [hlhs, hfac]
    refine congrArg ((1 / (2 * (Real.pi : ℂ))) * ·) ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    unfold primeCharSum
    simp only [Complex.ofReal_one, Complex.ofReal_natCast, mul_assoc]
  | linear =>
    have hswap :
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            χ ((q * r * s : ℕ) : ZMod d) *
            ∑ i ∈ Finset.range (c.primeLogSteps + 1),
              ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
                logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (linearProfileScale i * (N : ℝ)))) =
        ∑ i ∈ Finset.range (c.primeLogSteps + 1),
          ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
            ∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
              1 * ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
                χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
                logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (linearProfileScale i * (N : ℝ))) := by
      have hpush : ∀ q r s,
          ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            χ ((q * r * s : ℕ) : ZMod d) *
            (∑ i ∈ Finset.range (c.primeLogSteps + 1),
              ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
                logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (linearProfileScale i * (N : ℝ)))) =
          ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
              (1 * ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
                χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
                logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (linearProfileScale i * (N : ℝ)))) := by
        intro q r s
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [one_mul, Nat.cast_mul]; ring
      simp_rw [hpush]
      simp_rw [Finset.sum_comm (s := famSSet k N f)]
      simp_rw [Finset.sum_comm (s := famRSet k N sp f)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hswap]
    have hterm_i : ∀ i ∈ Finset.range (c.primeLogSteps + 1),
        (∑ q ∈ famQSet N sp, ∑ r ∈ famRSet k N sp f, ∑ s ∈ famSSet k N f,
          1 * ((famRWeight k sp f r : ℝ) : ℂ) * ((famSWeight k f s : ℝ) : ℂ) *
            χ ((q : ZMod d) * (r : ZMod d) * (s : ZMod d)) *
            logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (linearProfileScale i * (N : ℝ)))) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            primeCharSum (famQSet N sp) (fun _ => 1) χ t *
            primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
            primeCharSum (famSSet k N f) (famSWeight k f) χ t *
            mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I) *
            ((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      intro i _
      have hfac := trilinear_mellin_factorization_linear (Δ := 1 / 1000) (by norm_num) χ
        (famQSet N sp) (famRSet k N sp f) (famSSet k N f)
        (fun _ h => famQSet_pos h) (fun _ h => famRSet_pos h) (fun _ h => famSSet_pos h)
        (fun _ => 1) (fun r => (famRWeight k sp f r : ℂ)) (fun s => (famSWeight k f s : ℂ))
        (mul_pos (linearProfileScale_pos i) hNR)
      simpa only [primeCharSum, Complex.ofReal_one] using hfac
    have hint_i : ∀ i ∈ Finset.range (c.primeLogSteps + 1),
        Integrable (fun t : ℝ =>
          ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
            (primeCharSum (famQSet N sp) (fun _ => 1) χ t *
             primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
             primeCharSum (famSSet k N f) (famSWeight k f) χ t *
             mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I) *
             ((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) volume := by
      intro i _
      set B_prod : ℝ := (∑ _q ∈ famQSet N sp, |(1 : ℝ)|) *
        (∑ r ∈ famRSet k N sp f, |famRWeight k sp f r|) *
        (∑ s ∈ famSSet k N f, |famSWeight k f s|)
      have hci_pos : 0 < linearProfileScale i * (N : ℝ) := mul_pos (linearProfileScale_pos i) hNR
      have hcont : Continuous (fun t : ℝ =>
          primeCharSum (famQSet N sp) (fun _ => 1) χ t *
          primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
          primeCharSum (famSSet k N f) (famSWeight k f) χ t *
          mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I) *
          ((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
        ((((continuous_primeCharSum _ (fun _ h => famQSet_pos h) _ _).mul
          (continuous_primeCharSum _ (fun _ h => famRSet_pos h) _ _)).mul
          (continuous_primeCharSum _ (fun _ h => famSSet_pos h) _ _)).mul continuous_mellinLogSmooth_crit).mul
          (Continuous.cpow continuous_const continuous_crit_line fun _ =>
            Or.inl (by simp [hci_pos]))
      refine Integrable.const_mul ?_ _
      refine ((integrable_swMellinKerNorm_univ .linear).const_mul (B_prod * Real.sqrt (linearProfileScale i * (N : ℝ)))).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards with t
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hci_pos]
      have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by simp
      rw [hre, ← Real.sqrt_eq_rpow]
      have h1 := norm_primeCharSum_le_card (famQSet N sp) (fun _ h => famQSet_pos h) (fun _ => 1) χ t
      have h2 := norm_primeCharSum_le_card (famRSet k N sp f) (fun _ h => famRSet_pos h) (famRWeight k sp f) χ t
      have h3 := norm_primeCharSum_le_card (famSSet k N f) (fun _ h => famSSet_pos h) (famSWeight k f) χ t
      have hp_le : ‖primeCharSum (famQSet N sp) (fun _ => 1) χ t‖ *
          ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t‖ *
          ‖primeCharSum (famSSet k N f) (famSWeight k f) χ t‖ ≤ B_prod :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
      calc ‖primeCharSum (famQSet N sp) (fun _ => 1) χ t‖ *
            ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t‖ *
            ‖primeCharSum (famSSet k N f) (famSWeight k f) χ t‖ *
            ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ *
            Real.sqrt (linearProfileScale i * (N : ℝ))
          ≤ B_prod * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ *
            Real.sqrt (linearProfileScale i * (N : ℝ)) := by gcongr
        _ = B_prod * Real.sqrt (linearProfileScale i * (N : ℝ)) * swMellinKerNorm .linear t := by
            dsimp [swMellinKerNorm]; ring
    rw [Finset.sum_congr rfl fun i hi => congrArg _ (hterm_i i hi)]
    have hpull :
        (∑ i ∈ Finset.range (c.primeLogSteps + 1),
          ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
            ((1 / (2 * (Real.pi : ℂ))) *
              ∫ t : ℝ,
                primeCharSum (famQSet N sp) (fun _ => 1) χ t *
                primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
                primeCharSum (famSSet k N f) (famSWeight k f) χ t *
                mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I) *
                ((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            ∫ t : ℝ,
              ((linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i : ℝ) : ℂ) *
                (primeCharSum (famQSet N sp) (fun _ => 1) χ t *
                 primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
                 primeCharSum (famSSet k N f) (famSWeight k f) χ t *
                 mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I) *
                 ((linearProfileScale i * (N : ℝ) : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul]; ring
    rw [hpull, ← integral_finset_sum_c _ _ hint_i]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- **Unified Mellin-Factorization Bound on `famNonPrincSum`**:
    Valid for BOTH `.quad` and `.linear` modes and ALL family variants! -/
theorem norm_famNonPrincSum_le_integral {k : ℕ} {c : FiniteCellCert} {T_N H_N : List (ℕ × ℕ)}
    {cap N : ℕ} {sp : QrCertSpec} {f : FamilyWitness}
    (hN2 : 2 ≤ N)
    (hH_lt : c.mode = .quad → harmonicSum c.primeLogSteps < Real.log (N : ℝ))
    (hK : (c.primeLogSteps : ℝ) * Real.log 2 ≤ Real.log (N : ℝ)) :
    ‖famNonPrincSum k c T_N H_N cap N sp f‖ ≤
      Real.sqrt (N : ℝ) * swMellinPref c N *
        ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t) := by
  set E_tN := (T_N.map Prod.fst).toFinset
  set E_hN := (H_N.map Prod.fst).toFinset
  set w : Finset ℕ → ℝ := fun D => rosserSubsetWeight false cap (T_N ++ H_N) D
  have hkern_int : Integrable (swKernC c N) volume := integrable_swKernC hN2 hH_lt hK
  have hterm_int : ∀ {d : ℕ} (χ : DirichletCharacter ℂ d),
      Integrable (fun t : ℝ =>
        primeCharSum (famQSet N sp) (fun _ => 1) χ t *
        primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
        primeCharSum (famSSet k N f) (famSWeight k f) χ t * swKernC c N t) volume := by
    intro d χ
    set B_prod : ℝ := (∑ _q ∈ famQSet N sp, |(1 : ℝ)|) *
      (∑ r ∈ famRSet k N sp f, |famRWeight k sp f r|) *
      (∑ s ∈ famSSet k N f, |famSWeight k f s|)
    have hcont_p : Continuous (fun t : ℝ =>
        primeCharSum (famQSet N sp) (fun _ => 1) χ t *
        primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t *
        primeCharSum (famSSet k N f) (famSWeight k f) χ t) :=
      ((continuous_primeCharSum _ (fun _ h => famQSet_pos h) _ _).mul
        (continuous_primeCharSum _ (fun _ h => famRSet_pos h) _ _)).mul
        (continuous_primeCharSum _ (fun _ h => famSSet_pos h) _ _)
    refine (hkern_int.norm.const_mul B_prod).mono'
      (hcont_p.aestronglyMeasurable.mul hkern_int.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, norm_mul]
    have h1 := norm_primeCharSum_le_card (famQSet N sp) (fun _ h => famQSet_pos h) (fun _ => 1) χ t
    have h2 := norm_primeCharSum_le_card (famRSet k N sp f) (fun _ h => famRSet_pos h) (famRWeight k sp f) χ t
    have h3 := norm_primeCharSum_le_card (famSSet k N f) (fun _ h => famSSet_pos h) (famSWeight k f) χ t
    have hp_le : ‖primeCharSum (famQSet N sp) (fun _ => 1) χ t‖ *
        ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) χ t‖ *
        ‖primeCharSum (famSSet k N f) (famSWeight k f) χ t‖ ≤ B_prod :=
      mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3 (norm_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hp_le (norm_nonneg _)
  let F_tot : ℝ → ℂ := fun t =>
    ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
      ((upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
          (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
        ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
          ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
            else Finset.univ),
            coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
              (primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
               primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
               primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t)
  have hF_eq : famNonPrincSum k c T_N H_N cap N sp f = (1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, F_tot t := by
    unfold famNonPrincSum
    dsimp only [E_tN, E_hN, w]
    simp_rw [char_trilinear_mellin_fac hN2 hH_lt]
    have hpull1 : ∀ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        ((upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
            (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
          (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                ((1 / (2 * (Real.pi : ℂ))) *
                  ∫ t : ℝ,
                    primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
                    primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
                    primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t : ℝ,
            ((upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
                (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                  else Finset.univ),
                  coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                    (primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
                     primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
                     primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t) := by
      intro p _
      rw [integral_const_mul, integral_finset_sum_c _ _ (fun ψ_h _ =>
        integrable_finset_sum_sw _ _ (fun χ_t _ => (hterm_int _).const_mul _))]
      have hmid :
          (∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∫ t : ℝ, ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                (primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
                 primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
                 primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t)) =
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
              else Finset.univ),
              coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                ∫ t : ℝ,
                  primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
                  primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
                  primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t := by
        refine Finset.sum_congr rfl fun ψ_h _ => ?_
        rw [integral_finset_sum_c _ _ (fun χ_t _ => (hterm_int _).const_mul _)]
        refine Finset.sum_congr rfl fun χ_t _ => integral_const_mul _ _
      rw [hmid, mul_left_comm]
      refine congrArg (_ * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ_h _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ_t _ => by ring
    rw [Finset.sum_congr rfl hpull1, ← Finset.mul_sum]
    congr 1
    rw [← integral_finset_sum_c _ _ (fun p _ =>
      (integrable_finset_sum_sw _ _ (fun ψ_h _ =>
        integrable_finset_sum_sw _ _ (fun χ_t _ => (hterm_int _).const_mul _))).const_mul _)]
  have hF_int : Integrable F_tot volume :=
    integrable_finset_sum_sw _ _ fun p _ =>
      (integrable_finset_sum_sw _ _ fun ψ_h _ =>
        integrable_finset_sum_sw _ _ fun χ_t _ => (hterm_int _).const_mul _).const_mul _
  have hF_pt : ∀ t : ℝ, ‖F_tot t‖ ≤
      Real.sqrt (N : ℝ) * swMellinPref c N * famSpecIntegrand k c T_N H_N cap N sp f t := by
    intro t
    dsimp [F_tot]
    unfold famSpecIntegrand
    have hpt1 :
        ‖∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
          ((upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2 /
              (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) : ℝ) : ℂ) *
            ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
              ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                else Finset.univ),
                coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹ *
                  (primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t *
                   primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t *
                   primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t * swKernC c N t)‖ ≤
        ‖swKernC c N t‖ *
          ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
            (|upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| /
                (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
              ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
                ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
                  else Finset.univ),
                  famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have htot_abs : |(Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)| = (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, htot_abs, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ_h _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ_t _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have hchiN : ‖coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹‖ ≤ 1 := by
        by_cases hu : IsUnit ((N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹)
        · obtain ⟨v, hv⟩ := hu; rw [← hv, (coprimeDirichletCharMul ψ_h χ_t).unit_norm_eq_one v]
        · rw [(coprimeDirichletCharMul ψ_h χ_t).map_nonunit hu, norm_zero]; exact zero_le_one
      unfold famCharTripleNorm
      calc ‖coprimeDirichletCharMul ψ_h χ_t (N : ZMod ((∏ ℓ ∈ p.2, ℓ) * (∏ ℓ ∈ p.1, ℓ)))⁻¹‖ *
            (‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖ * ‖swKernC c N t‖)
          ≤ 1 * (‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖ * ‖swKernC c N t‖) := by gcongr
        _ = ‖swKernC c N t‖ * (‖primeCharSum (famQSet N sp) (fun _ => 1) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famRSet k N sp f) (famRWeight k sp f) (coprimeDirichletCharMul ψ_h χ_t) t‖ *
             ‖primeCharSum (famSSet k N f) (famSWeight k f) (coprimeDirichletCharMul ψ_h χ_t) t‖) := by ring
    have hsum_nn : 0 ≤ ∑ p ∈ (E_tN.powerset ×ˢ E_hN.powerset).erase (∅, ∅),
        (|upperConductorCoeff (fun D_h => w (p.1 ∪ D_h) / (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) E_hN p.2| /
            (Nat.totient (∏ ℓ ∈ p.1, ℓ) : ℝ)) *
          ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.2, ℓ))).filter (·.IsPrimitive),
            ∑ χ_t ∈ (if p.2 = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ p.1, ℓ))).erase 1
              else Finset.univ),
              famCharTripleNorm k sp f N (coprimeDirichletCharMul ψ_h χ_t) t :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by unfold famCharTripleNorm; positivity)
    calc ‖F_tot t‖
        ≤ ‖swKernC c N t‖ * _ := hpt1
      _ ≤ (Real.sqrt (N : ℝ) * swMellinPref c N * swMellinKerNorm c.mode t) * _ :=
          mul_le_mul_of_nonneg_right (norm_swKernC_le hN2 hH_lt hK t) hsum_nn
      _ = Real.sqrt (N : ℝ) * swMellinPref c N * (swMellinKerNorm c.mode t * _) := by ring
  rw [hF_eq, norm_mul]
  have hpi : ‖(1 : ℂ) / (2 * (Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi]
  have hint_le : ‖∫ t : ℝ, F_tot t‖ ≤
      Real.sqrt (N : ℝ) * swMellinPref c N * ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t := by
    calc ‖∫ t : ℝ, F_tot t‖
        ≤ ∫ t : ℝ, ‖F_tot t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, Real.sqrt (N : ℝ) * swMellinPref c N * famSpecIntegrand k c T_N H_N cap N sp f t :=
          integral_mono hF_int.norm
            ((integrable_famSpecIntegrand k c T_N H_N cap N sp f).const_mul _) hF_pt
      _ = Real.sqrt (N : ℝ) * swMellinPref c N * ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t :=
          integral_const_mul _ _
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, F_tot t‖
      ≤ (1 / (2 * Real.pi)) * (Real.sqrt (N : ℝ) * swMellinPref c N *
          ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = Real.sqrt (N : ℝ) * swMellinPref c N *
          ((1 / (2 * Real.pi)) * ∫ t : ℝ, famSpecIntegrand k c T_N H_N cap N sp f t) := by ring

/-! ## Section 3: Trapezoid Sum, Conductor, L²/L¹, Log-Cap & `effInterpWeight` Lemmas -/

/-- Exact reduction of a trapezoid-weighted prime character sum to `trapezoidPrimeSum` at `χ.primitiveCharacter`. -/
theorem swTrapPrimeCharSum_eq_trapezoidPrimeSum
    {N d : ℕ} [NeZero d] {a b wLo wHi : ℝ}
    (hcop : ∀ s ∈ swTrapPrimes N a b wLo wHi, Nat.Coprime s d)
    (χ : DirichletCharacter ℂ d) (t : ℝ) :
    primeCharSum (swTrapPrimes N a b wLo wHi) (fun s => trapezoidWindow a b wLo wHi (Real.log (s : ℝ))) χ t =
      trapezoidPrimeSum a b wLo wHi N χ.primitiveCharacter t := by
  unfold primeCharSum trapezoidPrimeSum
  set M := Nat.floor (Real.exp (b + wHi))
  have hsub : swTrapPrimes N a b wLo wHi ⊆ (Finset.Icc 2 M).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
    intro p hp
    obtain ⟨hpr, hnd, _, hle⟩ := mem_swSharpPrimes_iff.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Nat.le_floor_iff (Real.exp_pos _).le).mpr hle⟩, hpr, hnd⟩
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hc := hcop s hs
    have hdvd := χ.conductor_dvd_level
    have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos hdvd (NeZero.pos d)).ne'⟩
    have hprim_eq : χ (s : ZMod d) = χ.primitiveCharacter (s : ZMod χ.conductor) := by
      obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime s d).mpr hc
      conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
      rw [← hv, DirichletCharacter.changeLevel_eq_cast_of_dvd χ.primitiveCharacter hdvd v,
        hv, ZMod.cast_natCast hdvd]
    rw [hprim_eq]
  · intro p hp hnot
    have hpI := Finset.mem_filter.mp hp
    have hle_exp : (p : ℝ) ≤ Real.exp (a - wLo) := by
      by_contra hgt
      push Not at hgt
      have hle_hi : (p : ℝ) ≤ Real.exp (b + wHi) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI.1).2).trans (Nat.floor_le (Real.exp_pos _).le)
      exact hnot (mem_swSharpPrimes_iff.mpr ⟨hpI.2.1, hpI.2.2, hgt, hle_hi⟩)
    have hlog_le : Real.log (p : ℝ) ≤ a - wLo :=
      (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hpI.2.1.pos)).mpr hle_exp
    rw [trapezoidWindow_eq_zero_of_le hlog_le, Complex.ofReal_zero, zero_mul, zero_mul]

/-- Every nonprincipal `(ψ_h, χ_t)` product character has conductor `> 1` and `≤ u_h * d_t`. -/
theorem coprimeDirichletCharMul_cond_gt_one
    {U_h D_t : Finset ℕ}
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime)
    (hdisj : Disjoint U_h D_t)
    {ψ_h : DirichletCharacter ℂ (∏ ℓ ∈ U_h, ℓ)} (hψ : ψ_h.IsPrimitive)
    {χ_t : DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ)}
    (hχ : χ_t ∈ (if U_h = ∅ then (Finset.univ : Finset (DirichletCharacter ℂ (∏ ℓ ∈ D_t, ℓ))).erase 1
      else Finset.univ)) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let χ := coprimeDirichletCharMul ψ_h χ_t
    0 < u_h * d_t ∧
    1 < χ.conductor ∧
    Real.log (χ.conductor : ℝ) ≤ Real.log ((u_h * d_t : ℕ) : ℝ) := by
  intro u_h d_t χ
  have hu_pos : 0 < u_h := Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ hℓ).pos
  have hd_pos : 0 < d_t := Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos
  have hprod_pos : 0 < u_h * d_t := mul_pos hu_pos hd_pos
  have : NeZero u_h := ⟨hu_pos.ne'⟩
  have : NeZero d_t := ⟨hd_pos.ne'⟩
  have : NeZero (u_h * d_t) := ⟨hprod_pos.ne'⟩
  have hcop : Nat.Coprime u_h d_t :=
    Nat.Coprime.prod_left fun a ha => Nat.Coprime.prod_right fun b hb =>
      (Nat.coprime_primes (hUh_pr a ha) (hDt_pr b hb)).mpr fun hab =>
        (Finset.disjoint_left.mp hdisj ha) (hab ▸ hb)
  have hcond_eq : χ.conductor = ψ_h.conductor * χ_t.conductor :=
    coprimeDirichletCharMul_conductor hcop ψ_h χ_t
  have hcond_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hprod_pos
  have hgt1 : 1 < χ.conductor := by
    rw [hcond_eq, hψ]
    change 1 < u_h * χ_t.conductor
    by_cases hU0 : U_h = ∅
    · simp only [hU0, ↓reduceIte, Finset.mem_erase] at hχ
      have hne1 : χ_t.conductor ≠ 1 := fun h1 =>
        hχ.1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
      have hcp : 0 < χ_t.conductor := Nat.pos_of_dvd_of_pos χ_t.conductor_dvd_level hd_pos
      have hu1 : u_h = 1 := by simp [u_h, hU0]
      rw [hu1, one_mul]; lia
    · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
      have hp2 : 2 ≤ p := (hUh_pr p hp).two_le
      have hu_ge : p ≤ u_h := Nat.le_of_dvd hu_pos (Finset.dvd_prod_of_mem _ hp)
      have hcp : 0 < χ_t.conductor := Nat.pos_of_dvd_of_pos χ_t.conductor_dvd_level hd_pos
      nlinarith only [hp2, hu_ge, hcp]
  have hlog_le : Real.log (χ.conductor : ℝ) ≤ Real.log ((u_h * d_t : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hcond_pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hprod_pos χ.conductor_dvd_level))
  exact ⟨hprod_pos, hgt1, hlog_le⟩

/-- Bridge `DecompPrimeL2Bounds` directly into `mixed_char_l2_bound`. -/
theorem decompPrimeL2Bounds_to_mixed_l2 (prim : Bool)
    {U_h D_t : Finset ℕ}
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    {P : Finset ℕ} (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    {a : ℕ → ℝ} (ha0 : ∀ p ∈ P, 0 ≤ a p)
    {dRoot oRoot : ℝ} (hbd : DecompPrimeL2Bounds P a dRoot oRoot) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    let avg := (1 / ((∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)) * (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1)))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ^ 2
    Real.sqrt avg ≤
      Real.sqrt (effDiagFactor prim U_h) * dRoot +
      Real.sqrt (effSpaceFactor prim U_h / (d_t : ℝ)) * oRoot := by
  have hodd_prod : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ 3 ≤ ℓ) → Odd (∏ ℓ ∈ S, ℓ) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.prod_insert hxs]
      have hx := hS x (Finset.mem_insert_self x s)
      exact (hx.1.odd_of_ne_two (by lia)).mul (ih fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ))
  have hm := mixed_char_l2_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj P hP_pos hP_cop a ha0
    (dRoot ^ 2) (oRoot ^ 2) (sq_nonneg dRoot) (sq_nonneg oRoot) hbd.2.2.1
    (fun G hG => by
      have hGsub := Finset.mem_powerset.mp hG
      have hg_pos : 0 < (∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ) :=
        mul_pos (Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ (hGsub hℓ)).pos)
          (Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
      have hg_odd : Odd ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) :=
        (hodd_prod G fun ℓ hℓ => ⟨hUh_pr ℓ (hGsub hℓ), hUh3 ℓ (hGsub hℓ)⟩).mul
          (hodd_prod D_t fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, hDt3 ℓ hℓ⟩)
      have hcast : (((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ) : ℕ) : ℝ) = (∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ)) := by
        push_cast; rfl
      simpa only [hcast] using hbd.2.2.2 ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) hg_pos hg_odd) t
  have hres := hm.2
  rw [Real.sqrt_sq hbd.1, Real.sqrt_sq hbd.2.1] at hres
  exact hres

/-- Bridge `DecompPrimeL2Bounds` directly into `mixed_char_l1_bound`. -/
theorem decompPrimeL2Bounds_to_mixed_l1 (prim : Bool)
    {U_h D_t : Finset ℕ}
    (hUh_pr : ∀ ℓ ∈ U_h, ℓ.Prime) (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ)
    (hDt_pr : ∀ ℓ ∈ D_t, ℓ.Prime) (hDt3 : ∀ ℓ ∈ D_t, 3 ≤ ℓ)
    (hdisj : Disjoint U_h D_t)
    {P : Finset ℕ} (hP_pos : ∀ p ∈ P, 0 < p)
    (hP_cop : ∀ p ∈ P, Nat.Coprime p ((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ)))
    {a : ℕ → ℝ} (ha0 : ∀ p ∈ P, 0 ≤ a p)
    {dRoot oRoot : ℝ} (hbd : DecompPrimeL2Bounds P a dRoot oRoot) (t : ℝ) :
    let u_h := ∏ ℓ ∈ U_h, ℓ
    let d_t := ∏ ℓ ∈ D_t, ℓ
    (1 / (∏ ℓ ∈ D_t, ((ℓ : ℝ) - 1))) *
      ∑ ψ_h ∈ (Finset.univ : Finset (DirichletCharacter ℂ u_h)).filter (·.IsPrimitive),
        ∑ χ_t : DirichletCharacter ℂ d_t,
          ‖primeCharSum P a (coprimeDirichletCharMul ψ_h χ_t) t‖ ≤
      effInterpWeight prim 0 U_h * dRoot +
      effInterpWeight prim (1 / 2) U_h * (d_t : ℝ) ^ (-(1 / 2 : ℝ)) * oRoot := by
  have hodd_prod : ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime ∧ 3 ≤ ℓ) → Odd (∏ ℓ ∈ S, ℓ) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      rw [Finset.prod_insert hxs]
      have hx := hS x (Finset.mem_insert_self x s)
      exact (hx.1.odd_of_ne_two (by lia)).mul (ih fun ℓ hℓ => hS ℓ (Finset.mem_insert_of_mem hℓ))
  have hm := mixed_char_l1_bound prim U_h D_t hUh_pr hUh3 hDt_pr hDt3 hdisj P hP_pos hP_cop a ha0
    (dRoot ^ 2) (oRoot ^ 2) (sq_nonneg dRoot) (sq_nonneg oRoot) hbd.2.2.1
    (fun G hG => by
      have hGsub := Finset.mem_powerset.mp hG
      have hg_pos : 0 < (∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ) :=
        mul_pos (Finset.prod_pos fun ℓ hℓ => (hUh_pr ℓ (hGsub hℓ)).pos)
          (Finset.prod_pos fun ℓ hℓ => (hDt_pr ℓ hℓ).pos)
      have hg_odd : Odd ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) :=
        (hodd_prod G fun ℓ hℓ => ⟨hUh_pr ℓ (hGsub hℓ), hUh3 ℓ (hGsub hℓ)⟩).mul
          (hodd_prod D_t fun ℓ hℓ => ⟨hDt_pr ℓ hℓ, hDt3 ℓ hℓ⟩)
      have hcast : (((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ) : ℕ) : ℝ) = (∏ ℓ ∈ G, (ℓ : ℝ)) * (∏ ℓ ∈ D_t, (ℓ : ℝ)) := by
        push_cast; rfl
      simpa only [hcast] using hbd.2.2.2 ((∏ ℓ ∈ G, ℓ) * (∏ ℓ ∈ D_t, ℓ)) hg_pos hg_odd) t
  rw [Real.sqrt_sq hbd.1, Real.sqrt_sq hbd.2.1] at hm
  exact hm

/-- Exact totient product formula for a Finset of primes. -/
theorem totient_prod_primes_sw (U : Finset ℕ) (hU : ∀ ℓ ∈ U, ℓ.Prime) :
    (Nat.totient (∏ ℓ ∈ U, ℓ) : ℝ) = ∏ ℓ ∈ U, ((ℓ : ℝ) - 1) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert ℓ s hℓs ih =>
    have hℓ_pr := hU ℓ (Finset.mem_insert_self ℓ s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr => hU r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime ℓ (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hℓ_pr (hs_pr r hr)).mpr fun heq => hℓs (heq ▸ hr)
    rw [Finset.prod_insert hℓs, Finset.prod_insert hℓs, Nat.totient_mul hcop,
      Nat.totient_prime hℓ_pr, Nat.cast_mul, ih hs_pr, Nat.cast_sub hℓ_pr.one_lt.le, Nat.cast_one]

/-- Exact algebraic interpolation identities connecting `√(effDiag)` and `√(effSpace / d_t)` products
    to `effInterpWeight prim σ U_h * d_t^(-σ)` for `σ ∈ {0, 1/4, 1/2, 3/4, 1}`! -/
theorem effInterpWeight_mul_identities (prim : Bool) {U_h D_t : Finset ℕ}
    (hUh3 : ∀ ℓ ∈ U_h, 3 ≤ ℓ) (hDt_pos : ∀ ℓ ∈ D_t, 0 < ℓ) :
    let φ_u : ℝ := ∏ ℓ ∈ U_h, ((ℓ : ℝ) - 1)
    let d_t : ℝ := (∏ ℓ ∈ D_t, ℓ : ℕ)
    let D_p : ℝ := effDiagFactor prim U_h
    let C_p : ℝ := effSpaceFactor prim U_h / d_t
    φ_u * Real.sqrt D_p * Real.sqrt D_p = effInterpWeight prim 0 U_h * d_t ^ (-(0 : ℝ)) ∧
    φ_u * Real.sqrt D_p * (D_p ^ (1 / 4 : ℝ) * C_p ^ (1 / 4 : ℝ)) = effInterpWeight prim (1 / 4) U_h * d_t ^ (-(1 / 4 : ℝ)) ∧
    φ_u * Real.sqrt D_p * Real.sqrt C_p = effInterpWeight prim (1 / 2) U_h * d_t ^ (-(1 / 2 : ℝ)) ∧
    φ_u * Real.sqrt C_p * (D_p ^ (1 / 4 : ℝ) * C_p ^ (1 / 4 : ℝ)) = effInterpWeight prim (3 / 4) U_h * d_t ^ (-(3 / 4 : ℝ)) ∧
    φ_u * Real.sqrt C_p * Real.sqrt C_p = effInterpWeight prim 1 U_h * d_t ^ (-(1 : ℝ)) := by
  intro φ_u d_t D_p C_p
  have hD_nn : 0 ≤ D_p := effDiagFactor_nonneg prim hUh3
  have hS_nn : 0 ≤ effSpaceFactor prim U_h := effSpaceFactor_nonneg prim hUh3
  have hdt_pos : 0 < d_t := Nat.cast_pos.mpr (Finset.prod_pos hDt_pos)
  have hC_nn : 0 ≤ C_p := div_nonneg hS_nn hdt_pos.le
  have hpow_C : ∀ α : ℝ, C_p ^ α = (effSpaceFactor prim U_h) ^ α * d_t ^ (-α) := fun α => by
    dsimp [C_p]
    rw [Real.div_rpow hS_nn hdt_pos.le, div_eq_mul_inv, ← Real.rpow_neg hdt_pos.le]
  have hD_mul : ∀ a b : ℝ, 0 < a → 0 < b → D_p ^ a * D_p ^ b = D_p ^ (a + b) := fun a b ha hb => by
    by_cases h0 : D_p = 0
    · rw [h0, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow (by linarith), zero_mul]
    · exact (Real.rpow_add (lt_of_le_of_ne hD_nn (Ne.symm h0)) a b).symm
  have hC_mul : ∀ a b : ℝ, 0 < a → 0 < b → C_p ^ a * C_p ^ b = C_p ^ (a + b) := fun a b ha hb => by
    by_cases h0 : C_p = 0
    · rw [h0, Real.zero_rpow ha.ne', Real.zero_rpow hb.ne', Real.zero_rpow (by linarith), zero_mul]
    · exact (Real.rpow_add (lt_of_le_of_ne hC_nn (Ne.symm h0)) a b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, Real.mul_self_sqrt hD_nn]
    unfold effInterpWeight; simp [φ_u, D_p]
  · rw [Real.sqrt_eq_rpow, mul_assoc, ← mul_assoc (D_p ^ (1 / 2 : ℝ)), hD_mul (1 / 2) (1 / 4) (by norm_num) (by norm_num)]
    rw [hpow_C (1 / 4)]
    unfold effInterpWeight
    have h34 : (1 / 2 : ℝ) + 1 / 4 = 1 - (1 / 4 : ℝ) := by norm_num
    rw [h34]; dsimp [φ_u, D_p]; ring
  · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hpow_C (1 / 2)]
    unfold effInterpWeight
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]; dsimp [φ_u, D_p]; ring
  · rw [Real.sqrt_eq_rpow]
    have hre : φ_u * C_p ^ (1 / 2 : ℝ) * (D_p ^ (1 / 4 : ℝ) * C_p ^ (1 / 4 : ℝ)) =
        φ_u * D_p ^ (1 / 4 : ℝ) * (C_p ^ (1 / 2 : ℝ) * C_p ^ (1 / 4 : ℝ)) := by ring
    rw [hre, hC_mul (1 / 2) (1 / 4) (by norm_num) (by norm_num), hpow_C ((1 / 2 : ℝ) + 1 / 4)]
    unfold effInterpWeight
    have h34 : (1 / 2 : ℝ) + 1 / 4 = (3 / 4 : ℝ) := by norm_num
    have h14 : (1 : ℝ) - 3 / 4 = (1 / 4 : ℝ) := by norm_num
    rw [h34, h14]; dsimp [φ_u, D_p]; ring
  · rw [mul_assoc, Real.mul_self_sqrt hC_nn]
    have h1 : C_p = (effSpaceFactor prim U_h) * d_t ^ (-(1 : ℝ)) := by
      dsimp [C_p]; rw [Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1]
    unfold effInterpWeight
    simp [φ_u]; ring

/-- Every active pair `(D_t, U_h)` with nonzero `upperConductorCoeff` has
    `Real.log (∏ U_h * ∏ D_t) ≤ cap / stepInv`. -/
theorem activePairs_log_le_cap {T_N H_N : List (ℕ × ℕ)} {cap stepInv : ℕ}
    (hsi : 0 < stepInv)
    (hnd : ((T_N ++ H_N).map Prod.fst).Nodup)
    (hpos : ∀ x ∈ T_N ++ H_N, 0 < x.1)
    (hlog : ∀ x ∈ T_N ++ H_N, Real.log (x.1 : ℝ) ≤ (x.2 : ℝ) / (stepInv : ℝ))
    {D_t U_h : Finset ℕ}
    (hDt : D_t ⊆ (T_N.map Prod.fst).toFinset)
    (hUh : U_h ⊆ (H_N.map Prod.fst).toFinset)
    (hne : upperConductorCoeff
      (fun D_h => rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) /
        (Nat.totient (∏ ℓ ∈ D_h, ℓ) : ℝ)) (H_N.map Prod.fst).toFinset U_h ≠ 0) :
    Real.log ((((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ) : ℕ) : ℝ)) ≤ (cap : ℝ) / (stepInv : ℝ) := by
  have hsiR : (0 : ℝ) < (stepInv : ℝ) := Nat.cast_pos.mpr hsi
  set E_hN := (H_N.map Prod.fst).toFinset
  have hex : ∃ D_h ∈ E_hN.powerset, U_h ⊆ D_h ∧
      rosserSubsetWeight false cap (T_N ++ H_N) (D_t ∪ D_h) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    unfold upperConductorCoeff
    refine Finset.sum_eq_zero fun D_h hDh => ?_
    split_ifs with hsub
    · dsimp only; rw [hall D_h hDh hsub, zero_div]
    · rfl
  obtain ⟨D_h, hDh_mem, hUh_sub, hros_ne⟩ := hex
  have hDh_sub' : D_h ⊆ E_hN := Finset.mem_powerset.mp hDh_mem
  have hsub_all : D_t ∪ D_h ⊆ ((T_N ++ H_N).map Prod.fst).toFinset := by
    rw [List.map_append, List.toFinset_append]
    exact Finset.union_subset (hDt.trans Finset.subset_union_left) (hDh_sub'.trans Finset.subset_union_right)
  have hcost_le : ∑ ℓ ∈ D_t ∪ D_h, ((T_N ++ H_N).lookup ℓ).getD 0 ≤ cap :=
    rosserSubsetWeight_cost_le (T_N ++ H_N) false cap (D_t ∪ D_h) hnd hsub_all hros_ne
  have hdisj : Disjoint D_t U_h := by
    rw [List.map_append, List.nodup_append] at hnd
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 =>
      hnd.2.2 ℓ (List.mem_toFinset.mp (hDt h1)) ℓ (List.mem_toFinset.mp (hUh h2)) rfl
  have hsub_DU : D_t ∪ U_h ⊆ D_t ∪ D_h := Finset.union_subset_union_right hUh_sub
  have hlk_log : ∀ ℓ ∈ D_t ∪ U_h,
      Real.log (ℓ : ℝ) ≤ ((((T_N ++ H_N).lookup ℓ).getD 0 : ℕ) : ℝ) / (stepInv : ℝ) := by
    intro ℓ hℓ
    have hmem : ℓ ∈ (T_N ++ H_N).map Prod.fst := List.mem_toFinset.mp (hsub_all (hsub_DU hℓ))
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    have hlk : (T_N ++ H_N).lookup x.1 = some x.2 := by
      have : ∀ (l : List (ℕ × ℕ)), (l.map Prod.fst).Nodup → x ∈ l → l.lookup x.1 = some x.2 := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons y tl ih =>
          intro hnd' hx'
          simp only [List.map_cons, List.nodup_cons] at hnd'
          rcases List.mem_cons.mp hx' with rfl | hxt
          · simp [List.lookup]
          · have hne_xy : (x.1 == y.1) = false := beq_false_of_ne fun heq =>
              hnd'.1 (heq ▸ List.mem_map.mpr ⟨x, hxt, rfl⟩)
            simp [List.lookup, hne_xy, ih hnd'.2 hxt]
      exact this (T_N ++ H_N) hnd hx
    rw [hlk]; exact hlog x hx
  have hpos_DU : ∀ ℓ ∈ D_t ∪ U_h, (ℓ : ℝ) ≠ 0 := fun ℓ hℓ => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hsub_all (hsub_DU hℓ)))
    exact Nat.cast_ne_zero.mpr (hpos x hx).ne'
  have hprod_eq : (((∏ ℓ ∈ U_h, ℓ) * (∏ ℓ ∈ D_t, ℓ) : ℕ) : ℝ) = ∏ ℓ ∈ D_t ∪ U_h, (ℓ : ℝ) := by
    rw [Finset.prod_union hdisj, mul_comm]; push_cast; rfl
  rw [hprod_eq, Real.log_prod hpos_DU]
  calc ∑ ℓ ∈ D_t ∪ U_h, Real.log (ℓ : ℝ)
      ≤ ∑ ℓ ∈ D_t ∪ U_h, ((((T_N ++ H_N).lookup ℓ).getD 0 : ℕ) : ℝ) / (stepInv : ℝ) :=
        Finset.sum_le_sum hlk_log
    _ = ((∑ ℓ ∈ D_t ∪ U_h, ((T_N ++ H_N).lookup ℓ).getD 0 : ℕ) : ℝ) / (stepInv : ℝ) := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ ((∑ ℓ ∈ D_t ∪ D_h, ((T_N ++ H_N).lookup ℓ).getD 0 : ℕ) : ℝ) / (stepInv : ℝ) :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hsub_DU)) hsiR.le
    _ ≤ (cap : ℝ) / (stepInv : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcost_le) hsiR.le

/-! ## Section 4: Mode-Unified Kernel Moment Tuple -/

/-- Exact kernel moment triple `(km0, km1, km2, ksc)` matching `checkKernelMomentsCert_sound`. -/
def swKernelMomTuple (mode : WeightMode) : ℝ × ℝ × ℝ × ℝ :=
  match mode with
  | .quad =>
    (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
     ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
     ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
     1)
  | .linear =>
    let s := Real.exp (3 / 2000 : ℝ)
    ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s,
     (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s,
     (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / s,
     s)

theorem swKernelMomTuple_spec (mode : WeightMode) :
    let km := swKernelMomTuple mode
    0 ≤ km.1 ∧ 0 ≤ km.2.1 ∧ 0 ≤ km.2.2.1 ∧ 0 ≤ km.2.2.2 ∧
    (∫ t in Ioi (0 : ℝ), swMellinKerNorm mode t) = km.1 * km.2.2.2 ∧
    (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * swMellinKerNorm mode t) = km.2.1 * km.2.2.2 ∧
    (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * swMellinKerNorm mode t) = km.2.2.1 * km.2.2.2 := by
  cases mode with
  | quad =>
    dsimp [swKernelMomTuple, swMellinKerNorm]
    refine ⟨setIntegral_nonneg measurableSet_Ioi (fun _ _ => norm_nonneg _),
      setIntegral_nonneg measurableSet_Ioi (fun t ht => mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)),
      setIntegral_nonneg measurableSet_Ioi (fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)),
      zero_le_one, (mul_one _).symm, (mul_one _).symm, (mul_one _).symm⟩
  | linear =>
    dsimp [swKernelMomTuple, swMellinKerNorm]
    have hs : 0 < Real.exp (3 / 2000 : ℝ) := Real.exp_pos _
    refine ⟨div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) hs.le,
      div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) hs.le,
      div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) hs.le,
      hs.le, (div_mul_cancel₀ _ hs.ne').symm, (div_mul_cancel₀ _ hs.ne').symm, (div_mul_cancel₀ _ hs.ne').symm⟩

theorem swKernelMomTuple_encl {grids : SharedPrimeGrids} (mode : WeightMode)
    (hkm : checkKernelMomentsCert grids = true) :
    let km := swKernelMomTuple mode
    match mode with
    | .quad =>
      SciHi.MemUpper km.1 grids.betaMomentsSci.1 ∧
      SciHi.MemUpper km.2.1 grids.betaMomentsSci.2.1 ∧
      SciHi.MemUpper km.2.2.1 grids.betaMomentsSci.2.2 ∧
      SciHi.MemUpper km.2.2.2 (SciHi.ofNat 1)
    | .linear =>
      SciHi.MemUpper km.1 grids.linearMomentsSci.1 ∧
      SciHi.MemUpper km.2.1 grids.linearMomentsSci.2.1 ∧
      SciHi.MemUpper km.2.2.1 grids.linearMomentsSci.2.2 ∧
      SciHi.MemUpper km.2.2.2 grids.expThreeHalfDelta := by
  have h := checkKernelMomentsCert_sound hkm
  cases mode with
  | quad => exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2, SciHi.ofNat_mem 1⟩
  | linear => exact ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2, h.1⟩

end
end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
