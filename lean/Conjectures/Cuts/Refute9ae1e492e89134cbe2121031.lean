import Mathlib

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real Finset HurwitzZeta

namespace Refute4471943a

/-! ### Part 1: Polar Landau Lemma (pure Mathlib) -/

private def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧ ∃ (C : ℝ) (Φ : ℂ → ℂ), Meromorphic Φ ∧ (∀ v ≥ 0, |E v| ≤ C * v.exp) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, (E v : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) ∧
    ∀ ρ : ℂ, 0 < ρ.re → (𝓝[≠] ρ).Tendsto (fun z : ℂ ↦ (z - ρ) * Φ z) (𝓝 (r ρ))

private lemma IsPolar.const_mul {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) (c : ℝ) :
    IsPolar (fun v ↦ c * E v) (fun ρ ↦ (c : ℂ) * r ρ) := by
  obtain ⟨m, C, Φ, hM, hC, he, hres⟩ := h
  refine ⟨m.const_mul c, |c| * C, fun s ↦ (c : ℂ) * Φ s, fun z ↦ by fun_prop,
    fun v hv ↦ ?_, fun s hs ↦ ?_, fun ρ hρ ↦ ?_⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC v hv) (abs_nonneg c)
  · dsimp only
    rw [he s hs, ← integral_const_mul]
    congr 1; ext v; simp [mul_assoc]
  · have h1 := (hres ρ hρ).const_mul (c : ℂ)
    exact h1.congr fun z ↦ by ring

private lemma integrableOn_laplace_of_abs_le {E : ℝ → ℝ} {C : ℝ} {s : ℂ}
    (m : Measurable E) (h : ∀ v ≥ 0, |E v| ≤ C * v.exp) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * Complex.exp ((1 - s) * (v : ℂ))) (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem (by simp) (by
      intro v hv
      have hv0 : 0 ≤ v := le_of_lt hv
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, mul_re, sub_re,
        one_re, ofReal_re, sub_im, one_im, ofReal_im, mul_zero, sub_zero]
      calc |E v| * Real.exp ((1 - s.re) * v)
          ≤ (C * Real.exp v) * Real.exp ((1 - s.re) * v) := by
            gcongr; exact h v hv0
        _ = C * Real.exp ((2 - s.re) * v) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring))

private lemma summable_taylor_of_removable {Ψ : ℂ → ℂ} {ε : ℝ} {a z : ℂ} (σ : ℂ)
    (D : AnalyticOnNhd ℂ (fun w ↦ (w - a) * Ψ w) (ball z ε))
    (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
    Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z :=
  (hasSum_taylorSeries_on_ball
    ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
  ).summable.congr (by
    intro k
    congr 2
    exact (eqOn_dslope_sub_smul (f := Ψ) a).iteratedDeriv_of_isOpen isOpen_ne k u.1)

private lemma IsPolar.landau {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp)
    {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨⟨m, C, Φ, M, hC, e, h⟩, Y, hY⟩ := h, eventually_atTop.1 hw
  let K : ℝ := 1 ⊔ |C| * Y.exp ^ 2
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun v ↦
    (K * (β * v).exp - E v * v.exp).toNNReal
  let S := integrableExpSet (-|·|) μ
  let Ψ (s : ℂ) := (K : ℂ) / (s - β) - Φ s
  have e' : ∀ s : ℂ, 2 < s.re → β - s.re < 0 → s.re ∈ S ∧ complexMGF (-|·|) μ s = Ψ s := by
    intro s u w
    have hw_c : ((β : ℂ) - s).re < 0 := by simpa using w
    have hi : IntegrableOn (fun v : ℝ ↦ (K : ℂ) * Complex.exp ((β - s) * v)) (Ioi 0) :=
      (integrableOn_exp_mul_complex_Ioi hw_c 0).const_mul (K : ℂ)
    have hj := integrableOn_laplace_of_abs_le m hC u
    have hq : (fun v : ℝ ↦ (K * (β * v).exp - E v * v.exp).toNNReal •
        Complex.exp (s * ↑(-|v|))) =ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))]
        fun v : ℝ ↦ (K : ℂ) * Complex.exp ((β - s) * v) - (E v : ℂ) * Complex.exp ((1 - s) * v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hnonneg : 0 ≤ K * (β * v).exp - E v * v.exp := by
        rw [sub_nonneg]
        rcases le_total Y v with hYv | hvY
        · calc E v * v.exp ≤ ((β - 1) * v).exp * v.exp := by gcongr; exact hY v hYv
            _ = (β * v).exp := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ K * (β * v).exp := le_mul_of_one_le_left (Real.exp_nonneg _) le_sup_left
        · have h1 : E v ≤ |C| * v.exp :=
            (le_abs_self _).trans ((hC v hv.out.le).trans (by gcongr; exact le_abs_self _))
          have h2 : v.exp * v.exp ≤ Y.exp ^ 2 := by
            rw [sq]; exact mul_le_mul (Real.exp_le_exp.mpr hvY) (Real.exp_le_exp.mpr hvY)
              (Real.exp_nonneg _) (Real.exp_nonneg _)
          calc E v * v.exp ≤ |C| * v.exp * v.exp := by gcongr
            _ = |C| * (v.exp * v.exp) := by ring
            _ ≤ |C| * Y.exp ^ 2 := by gcongr
            _ ≤ K := le_sup_right
            _ ≤ K * (β * v).exp :=
              le_mul_of_one_le_right (le_trans zero_le_one le_sup_left)
                (Real.one_le_exp (mul_nonneg hβ.le hv.out.le))
      rw [NNReal.smul_def, Real.coe_toNNReal _ hnonneg, abs_of_pos hv, Complex.real_smul]
      simp only [ofReal_sub, ofReal_mul, ofReal_exp, ofReal_neg, sub_mul,
        mul_assoc, ← Complex.exp_add]
      congr 2 <;> ring_nf
    refine ⟨?_, ?_⟩
    · have hint : Integrable (fun v : ℝ ↦ Complex.exp (s * ↑(-|v|))) μ :=
        (integrable_withDensity_iff_integrable_coe_smul (by fun_prop)).2 ((hi.sub hj).congr (by
          filter_upwards [hq] with v hv
          simpa [NNReal.smul_def] using hv.symm))
      refine hint.norm.congr (ae_of_all _ fun v ↦ ?_)
      simp [Complex.norm_exp, mul_re]
    · rw [complexMGF, integral_withDensity_eq_integral_smul (by fun_prop)]
      rw [integral_congr_ae hq]
      rw [integral_sub hi hj, integral_const_mul, integral_exp_mul_complex_Ioi hw_c 0]
      simp only [Ψ, ofReal_zero, mul_zero, Complex.exp_zero]
      rw [e s u]
      congr 1
      have hne : (s : ℂ) - β ≠ 0 := by
        intro h0
        have : s.re - β = 0 := by simpa using congrArg Complex.re h0
        linarith
      have hne2 : (β : ℂ) - s ≠ 0 := by
        intro h0; apply hne; linear_combination -h0
      field_simp [hne, hne2]
      ring
  have H : ∀ ρ : ℂ, β < ρ.re → (𝓝[≠] ρ).Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝 (-r ρ)) := by
    intro ρ u
    have hne : ρ - (β : ℂ) ≠ 0 := by
      intro h0
      have : ρ.re - β = 0 := by simpa using congrArg Complex.re h0
      linarith
    have h1 : (𝓝[≠] ρ).Tendsto (fun z ↦ (z - ρ) * ((K : ℂ) / (z - β))) (𝓝 0) := by
      have hc : ContinuousWithinAt (fun z : ℂ ↦ (z - ρ) * ((K : ℂ) / (z - β))) {ρ}ᶜ ρ := by
        fun_prop (disch := exact hne)
      simpa using hc.tendsto
    have h2 := h1.sub (h ρ (hβ.trans u))
    rw [zero_sub] at h2
    exact h2.congr fun z ↦ (mul_sub (z - ρ) ((K : ℂ) / (z - β)) (Φ z)).symm
  have hS_bdd : BddAbove (insert β Sᶜ) := by
    refine ⟨2 + β, ?_⟩
    rintro x (rfl | hx)
    · linarith
    · by_contra hlt
      push Not at hlt
      exact hx (e' ⟨x, 0⟩ (by simp; linarith) (by simp; linarith)).1
  obtain ⟨a, ha⟩ := exists_isLUB (Sᶜ.insert_nonempty β) hS_bdd
  have hA : Ioi a ⊆ interior S :=
    interior_maximal (fun x hx ↦ by
      by_contra hxS
      exact (ha.1 (Or.inr hxS)).not_gt hx) isOpen_Ioi
  have hT : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have hN : Meromorphic Ψ := fun z ↦ by fun_prop
  have hG : AnalyticOnNhd ℂ (complexMGF (-|·|) μ) {z : ℂ | a < z.re} :=
    analyticOnNhd_complexMGF.mono fun z hz ↦ hA hz
  have hI : ∀ {w : ℂ}, a < w.re → complexMGF (-|·|) μ =ᶠ[𝓝[≠] w] Ψ := by
    intro w hw
    rw [eventuallyEq_iff_sub]
    apply meromorphicOrderAt_eq_top_iff.1
    have hpc := (convex_halfSpace_re_gt a).isPreconnected
    have hpt : (⟨max a β + 3, 0⟩ : ℂ) ∈ {z : ℂ | a < z.re} := by
      show a < (⟨max a β + 3, 0⟩ : ℂ).re
      simp; linarith [le_max_left a β]
    refine ((hG.meromorphicOn.fun_sub hN.meromorphicOn).meromorphicOrderAt_ne_top_of_isPreconnected
      (x := w) hpc hw hpt).mtr ?_
    rw [meromorphicOrderAt_eq_top_iff]
    refine mem_nhdsWithin.2 ⟨{z : ℂ | 2 + max a β < z.re}, isOpen_re_gt (2 + max a β), ?_, ?_⟩
    · simp; linarith [le_max_left a β, le_max_right a β]
    · rintro z ⟨hz, -⟩
      change 2 + max a β < z.re at hz
      have hz2 : 2 < z.re := by linarith [hβ, le_max_right a β]
      have hzb : β - z.re < 0 := by linarith [le_max_right a β]
      simp [(e' z hz2 hzb).2]
  obtain rfl | p := (ha.1 (.inl rfl)).eq_or_lt
  · have huniq := tendsto_nhds_unique ((H ρ hρ).congr' (hI hρ).symm.mul_left)
      (tendsto_inf_left (.mul (.sub_const le_rfl ρ) (hG _ hρ).continuousAt))
    simp only [sub_self, zero_mul, neg_eq_zero] at huniq
    exact huniq
  · exfalso
    have hJ : ∀ᶠ z : ℝ in 𝓝[>] a, complexMGF (-|·|) μ =ᶠ[𝓝 (z : ℂ)] Ψ := by
      have h_ev := hT.eventually (hN (a : ℂ)).eventually_analyticAt
      filter_upwards [h_ev, self_mem_nhdsWithin] with z hAz hza
      have hza' : a < (z : ℂ).re := by simpa using hza
      exact ((hG _ hza').frequently_eq_iff_eventually_eq hAz).1 (hI hza').frequently
    have hlim_nonneg : 0 ≤ (-r a).re := by
      have hcomp : Tendsto (fun x : ℝ ↦ (((x : ℂ) - (a : ℂ)) * Ψ (x : ℂ)).re) (𝓝[>] a) (𝓝 (-r a).re) :=
        (Complex.continuous_re.tendsto _).comp ((H a (by simpa using p)).comp hT)
      refine ge_of_tendsto hcomp ?_
      filter_upwards [hJ, self_mem_nhdsWithin] with x hx hxa
      rw [← hx.self_of_nhds, complexMGF_ofReal, ← ofReal_sub, ← ofReal_mul, ofReal_re]
      exact mul_nonneg (sub_nonneg.mpr hxa.out.le) mgf_nonneg
    have hr_zero : -r a = 0 := by
      rw [neg_re] at hlim_nonneg
      have hre0 : (r a).re = 0 := le_antisymm (by linarith) (hr a p)
      have hcomp_im : Tendsto (fun x : ℝ ↦ (((x : ℂ) - (a : ℂ)) * Ψ (x : ℂ)).im) (𝓝[>] a) (𝓝 (-r a).im) :=
        (Complex.continuous_im.tendsto _).comp ((H a (by simpa using p)).comp hT)
      have him0 : (-r a).im = 0 := by
        refine tendsto_nhds_unique hcomp_im (tendsto_const_nhds.congr' ?_)
        filter_upwards [hJ] with x hx
        rw [← hx.self_of_nhds, complexMGF_ofReal, ← ofReal_sub, ← ofReal_mul, ofReal_im]
      exact Complex.ext (by simp [hre0]) him0
    have hD_at : AnalyticAt ℂ (fun z ↦ (z - (a : ℂ)) * Ψ z) (a : ℂ) := by
      refine MeromorphicAt.analyticAt (by fun_prop) (continuousWithinAt_compl_self.1 ?_)
      have hH := H a (by simpa using p)
      rw [hr_zero] at hH
      simpa [ContinuousWithinAt] using hH
    obtain ⟨ε, hε, D⟩ := hD_at.exists_ball_analyticOnNhd
    have hmem : {x : ℝ | a < x ∧ x < ε / 2 + a} ∈ 𝓝[>] a := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨z, hJz, hza, hze⟩ := (hJ.and hmem).exists
    obtain ⟨σ, hσ_mem, hσ_lo, hσ_hi⟩ := ha.exists_between (max_lt p (sub_left_lt_of_lt_add hze))
    rcases hσ_mem with rfl | hσ_not_S
    · exact (lt_of_le_of_lt (le_max_left _ _) hσ_lo).false
    · apply hσ_not_S
      have h_int_pow : ∀ k : ℕ, Integrable (fun y : ℝ ↦ (-|y|) ^ k * Real.exp (z * -|y|)) μ :=
        integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hA hza)
      have h_ball_sub : ball (z : ℂ) (ε / 2) ⊆ ball (a : ℂ) ε :=
        ball_half_subset (z : ℂ) (by
          rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr hza)]
          linarith)
      have hσlt : σ < z := lt_of_le_of_lt hσ_hi hza
      have h_u : (z : ℂ) ≠ (a : ℂ) ∧ (a : ℂ) ∈ ball (z : ℂ) (ε / 2) ∧ (σ : ℂ) ∈ ball (z : ℂ) (ε / 2) := by
        refine ⟨Complex.ofReal_injective.ne hza.ne', ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (sub_neg.mpr hza), neg_sub]
          linarith
        · rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_neg (sub_neg.mpr hσlt), neg_sub]
          linarith [lt_of_le_of_lt (le_max_right _ _) hσ_lo]
      have h_summable := (summable_taylor_of_removable (σ : ℂ) (D.mono h_ball_sub) h_u).mapL reCLM
      have h_term : ∀ k : ℕ,
          ∫⁻ y, ‖(((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|))‖ₑ ∂μ =
          ENNReal.ofReal (reCLM ((k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k • iteratedDeriv k Ψ (z : ℂ))) := by
        intro k
        have h_nonneg : ∀ y : ℝ, 0 ≤ (k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k * Real.exp (z * -|y|) := by
          intro y
          have h1 : 0 ≤ (σ - z) * -|y| :=
            mul_nonneg_of_nonpos_of_nonpos (by linarith) (neg_nonpos.mpr (abs_nonneg y))
          positivity
        rw [← ofReal_integral_norm_eq_lintegral_eNorm]
        · congr 1
          rw [← EventuallyEq.iteratedDeriv_eq k hJz]
          rw [iteratedDeriv_complexMGF (z := (z : ℂ)) (by simpa using hA hza) k]
          simp only [reCLM_apply, smul_eq_mul, ← ofReal_natCast, ← ofReal_inv, ← ofReal_sub,
            ← ofReal_pow, ← ofReal_mul]
          have h_eq_int :
              ∫ y, (((-|y|) ^ k : ℝ) : ℂ) * Complex.exp ((z * -|y| : ℝ) : ℂ) ∂μ =
              ((∫ y, (-|y|) ^ k * Real.exp (z * -|y|) ∂μ : ℝ) : ℂ) := by
            calc ∫ y, (((-|y|) ^ k : ℝ) : ℂ) * Complex.exp ((z * -|y| : ℝ) : ℂ) ∂μ
                = ∫ y, (((-|y|) ^ k * Real.exp (z * -|y|) : ℝ) : ℂ) ∂μ := by
                  congr 1; ext y; simp [ofReal_exp]
              _ = ((∫ y, (-|y|) ^ k * Real.exp (z * -|y|) ∂μ : ℝ) : ℂ) := integral_ofReal
          rw [h_eq_int, ← ofReal_mul, ← ofReal_mul, ofReal_re]
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [Real.norm_of_nonneg (h_nonneg y), mul_pow]
          ring
        · have h_int_k := ((h_int_pow k).const_mul ((σ - z) ^ k)).const_mul (k ! : ℝ)⁻¹
          refine h_int_k.congr (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [mul_pow]; ring
      have h_fin : ∫⁻ y, ‖Real.exp (σ * -|y|)‖ₑ ∂μ < ⊤ := by
        calc ∫⁻ y, ‖Real.exp (σ * -|y|)‖ₑ ∂μ
            ≤ ∫⁻ y, ∑' k : ℕ, ‖(((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|))‖ₑ ∂μ := by
              refine lintegral_mono fun y ↦ ?_
              have hsum : ∑' k : ℕ, (k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k * Real.exp (z * -|y|) =
                  Real.exp ((σ - z) * -|y|) * Real.exp (z * -|y|) := by
                have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((σ - z) * -|y|)).mul_right
                  (Real.exp (z * -|y|))).tsum_eq
                simpa [smul_eq_mul, ← Real.exp_eq_exp_ℝ] using h
              have hexp : Real.exp (σ * -|y|) = Real.exp ((σ - z) * -|y|) * Real.exp (z * -|y|) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp, ← hsum]
              exact eNorm_tsum_le_tsum_eNorm
          _ = ∑' k : ℕ, ∫⁻ y, ‖(((k ! : ℝ)⁻¹ * ((σ - z) * -|y|) ^ k) * Real.exp (z * -|y|))‖ₑ ∂μ :=
              lintegral_tsum fun k ↦ by fun_prop
          _ = ∑' k : ℕ, ENNReal.ofReal
                (reCLM ((k ! : ℂ)⁻¹ • ((σ : ℂ) - (z : ℂ)) ^ k • iteratedDeriv k Ψ (z : ℂ))) :=
              tsum_congr h_term
          _ < ⊤ := h_summable.tsum_ofReal_lt_top
      exact ⟨by fun_prop, h_fin⟩

/-! ### Part 2: Quadratic character mod 11 and non-vanishing on (0, inf) -/

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def chi11Z : DirichletCharacter ℤ 11 := quadraticChar (ZMod 11)

private def chi11 : DirichletCharacter ℂ 11 := chi11Z.ringHomComp (Int.castRingHom ℂ)

private lemma chi11_apply (a : ZMod 11) : chi11 a = (chi11Z a : ℂ) := rfl

private lemma chi11_im (a : ZMod 11) : (chi11 a).im = 0 := by
  rw [chi11_apply, intCast_im]

private lemma chi11_eq_re (a : ZMod 11) : chi11 a = ((chi11 a).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [chi11_im]

private lemma chi11Z_val_eq (a : ZMod 11) :
    chi11Z a = if a = 0 then 0 else if a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 9 then 1 else -1 := by
  have hsq : ∀ b : ZMod 11, IsSquare b ↔ b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 9 := by
    decide
  change quadraticCharFun (ZMod 11) a = _
  rw [quadraticCharFun]
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have hiff : IsSquare a ↔ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 9 := by
      rw [hsq a]; simp [h0]
    simp only [hiff]

private lemma chi11Z_apply_nat (n : ℕ) :
    chi11Z (n : ZMod 11) =
      if Nat.mod n 11 = 0 then 0
      else if Nat.mod n 11 = 1 ∨ Nat.mod n 11 = 3 ∨ Nat.mod n 11 = 4 ∨
        Nat.mod n 11 = 5 ∨ Nat.mod n 11 = 9 then 1 else -1 := by
  rw [chi11Z_val_eq]
  have hcast : ∀ k : ℕ, k < 11 → ((n : ZMod 11) = (k : ZMod 11) ↔ Nat.mod n 11 = k) := by
    intro k hk
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk]
    rfl
  have h0 : ((n : ZMod 11) = 0) ↔ Nat.mod n 11 = 0 := by simpa using hcast 0 (by decide)
  have h1 : ((n : ZMod 11) = 1) ↔ Nat.mod n 11 = 1 := by simpa using hcast 1 (by decide)
  have h3 : ((n : ZMod 11) = 3) ↔ Nat.mod n 11 = 3 := by simpa using hcast 3 (by decide)
  have h4 : ((n : ZMod 11) = 4) ↔ Nat.mod n 11 = 4 := by simpa using hcast 4 (by decide)
  have h5 : ((n : ZMod 11) = 5) ↔ Nat.mod n 11 = 5 := by simpa using hcast 5 (by decide)
  have h9 : ((n : ZMod 11) = 9) ↔ Nat.mod n 11 = 9 := by simpa using hcast 9 (by decide)
  simp only [h0, h1, h3, h4, h5, h9]

private lemma chi11_odd : chi11.Odd := by
  rw [DirichletCharacter.Odd, chi11_apply, chi11Z_val_eq]
  have h1 : (-1 : ZMod 11) ≠ 0 := by decide
  have h2 : ¬ ((-1 : ZMod 11) = 1 ∨ (-1 : ZMod 11) = 3 ∨ (-1 : ZMod 11) = 4 ∨
      (-1 : ZMod 11) = 5 ∨ (-1 : ZMod 11) = 9) := by decide
  simp [h1, h2]

private lemma chi11_ne_one : chi11 ≠ 1 := by
  intro h
  have h2 := congrFun (congrArg DFunLike.coe h) (2 : ZMod 11)
  have hu : IsUnit (2 : ZMod 11) := by decide
  rw [MulChar.one_apply hu, chi11_apply, chi11Z_val_eq] at h2
  have ha : (2 : ZMod 11) ≠ 0 := by decide
  have hb : ¬ ((2 : ZMod 11) = 1 ∨ (2 : ZMod 11) = 3 ∨ (2 : ZMod 11) = 4 ∨
      (2 : ZMod 11) = 5 ∨ (2 : ZMod 11) = 9) := by decide
  simp only [ha, hb, ↓reduceIte, Int.cast_neg, Int.cast_one] at h2
  norm_num at h2

private lemma chi11_inv : chi11⁻¹ = chi11 := by
  ext a
  have hZ : ∀ x : ZMod 11, chi11Z x⁻¹ = chi11Z x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hmul : chi11Z x * chi11Z x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hx, map_one]
      have hvals : chi11Z x = 1 ∨ chi11Z x = -1 := by
        rw [chi11Z_val_eq]; simp only [hx, ↓reduceIte]; split_ifs <;> simp
      rcases hvals with h1 | h1 <;> rw [h1] at hmul ⊢ <;> linarith
  rw [MulChar.inv_apply', chi11_apply, chi11_apply, hZ]

private lemma chi11_isPrimitive : chi11.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chi11.conductor ∣ 11 := DirichletCharacter.conductor_dvd_level chi11
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd with h1 | h11
  · exfalso
    exact chi11_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1)
  · exact h11

private lemma chi11_partialSum_bounds (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 N, (chi11 k).re ∧ ∑ k ∈ Finset.Icc 1 N, (chi11 k).re ≤ 3 := by
  have hval : ∀ k : ℕ, (chi11 k).re =
      if Nat.mod k 11 = 0 then (0 : ℝ)
      else if Nat.mod k 11 = 1 ∨ Nat.mod k 11 = 3 ∨ Nat.mod k 11 = 4 ∨
        Nat.mod k 11 = 5 ∨ Nat.mod k 11 = 9 then 1 else -1 := by
    intro k
    rw [chi11_apply, intCast_re, chi11Z_apply_nat]
    split_ifs <;> norm_num
  have hrem : ∀ r : ℕ, r < 11 →
      0 ≤ ∑ k ∈ Finset.Icc 1 r, (chi11 k).re ∧ ∑ k ∈ Finset.Icc 1 r, (chi11 k).re ≤ 3 := by
    intro r hr
    interval_cases r <;>
      simp [Finset.sum_Icc_succ_top, hval, Nat.mod] <;>
      norm_num
  have hdecomp : ∑ k ∈ Finset.Icc 1 N, (chi11 k).re =
      ∑ k ∈ Finset.Icc 1 (N : ZMod 11).val, (chi11 k).re := by
    induction N using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 11
      · rw [ZMod.val_natCast_of_lt hn]
      · have hn11 : 11 ≤ n := Nat.le_of_not_lt hn
        have hsplit : Finset.Icc 1 n = Finset.Icc 1 (n - 11) ∪ Finset.Icc (n - 11 + 1) n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (n - 11)) (Finset.Icc (n - 11 + 1) n) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hblock : ∑ k ∈ Finset.Icc (n - 11 + 1) n, (chi11 k).re = 0 := by
          have hsum_zmod : ∑ k ∈ Finset.Icc (n - 11 + 1) n, (chi11 k).re =
              ∑ a : ZMod 11, (chi11 a).re := by
            refine Finset.sum_nbij (fun k ↦ (k : ZMod 11)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro k1 hk1 k2 hk2 h
              have hk1' := Finset.mem_Icc.mp hk1
              have hk2' := Finset.mem_Icc.mp hk2
              have hmod : Nat.mod k1 11 = Nat.mod k2 11 :=
                (ZMod.natCast_eq_natCast_iff' k1 k2 11).mp h
              change k1 % 11 = k2 % 11 at hmod
              omega
            · intro a _
              let d : ZMod 11 := a - ((n - 11 + 1 : ℕ) : ZMod 11)
              refine ⟨n - 11 + 1 + d.val, ?_, ?_⟩
              · rw [Finset.mem_coe, Finset.mem_Icc]
                have hd : d.val < 11 := d.val_lt
                omega
              · push_cast
                rw [ZMod.natCast_zmod_val]
                dsimp only [d]
                push_cast
                ring
            · intro k _; rfl
          rw [hsum_zmod]
          have h0 : ∑ a : ZMod 11, chi11 a = 0 := chi11.sum_eq_zero_of_ne_one chi11_ne_one
          have := congrArg Complex.re h0
          simpa using this
        rw [hblock, add_zero, ih (n - 11) (by omega)]
        have hcast : ((n - 11 : ℕ) : ZMod 11) = (n : ZMod 11) := by
          have hsub : n = (n - 11) + 11 := by omega
          conv_rhs => rw [hsub]
          rw [Nat.cast_add, ZMod.natCast_self, add_zero]
        rw [hcast]
  rw [hdecomp]
  exact hrem _ (ZMod.val_lt _)

private lemma partialSum_integral_differentiableOn {f : ℕ → ℝ} {B : ℝ}
    (hS_nonneg : ∀ N, 0 ≤ ∑ k ∈ Finset.Icc 1 N, f k)
    (hS_le : ∀ N, ∑ k ∈ Finset.Icc 1 N, f k ≤ B) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hB0 : 0 ≤ B := le_trans (hS_nonneg 0) (hS_le 0)
  have hS_meas : Measurable (fun t : ℝ ↦ ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp
      ((measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k)).comp Nat.measurable_floor)
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := half_pos hs₀
  let ε : ℝ := δ
  have hε : 0 < ε := hδ
  have h_bound_int : IntegrableOn (fun t : ℝ ↦ B * (2 / δ) * t ^ (-(1 + δ / 2))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have h_s0_int : IntegrableOn
      (fun t : ℝ ↦ ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-(s₀ + 1))) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hs₀.out] : -(s₀.re + 1) < -1)
      zero_lt_one).const_mul B).mono' ?_ ?_
    · exact (hS_meas.mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hS_nonneg _),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      gcongr
      exact hS_le _
  have h_diff : HasDerivAt
      (fun s : ℂ ↦ ∫ t in Ioi (1 : ℝ), ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (∫ t in Ioi (1 : ℝ),
        -((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s₀ + 1))) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε)
      (F := fun s t ↦ ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (F' := fun s t ↦ -((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (bound := fun t : ℝ ↦ B * (2 / δ) * t ^ (-(1 + δ / 2))) ?_ h_s0_int ?_ ?_ h_bound_int ?_).2
    · exact Eventually.of_forall fun s ↦ (hS_meas.mul (by fun_prop)).aestronglyMeasurable
    · exact ((hS_meas.neg.mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hre : δ < s.re := by
        have hdist : ‖s - s₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre_sub : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa using Complex.abs_re_le_norm (s - s₀)
        have hlt : |s.re - s₀.re| < δ := hre_sub.trans_lt hdist
        have hlt1 := (abs_lt.mp hlt).1
        dsimp only [δ] at hlt1 ⊢
        linarith
      have hlog : Real.log t ≤ (2 / δ) * t ^ (δ / 2) := by
        have h1 : Real.log (t ^ (δ / 2)) ≤ t ^ (δ / 2) := Real.log_le_self (by positivity)
        rw [Real.log_rpow ht0] at h1
        have h2 : 0 < δ / 2 := half_pos hδ
        calc Real.log t = (2 / δ) * ((δ / 2) * Real.log t) := by field_simp
          _ ≤ (2 / δ) * t ^ (δ / 2) := by gcongr
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hS_nonneg _), abs_of_nonneg (Real.log_nonneg ht1.le),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have hstep1 : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * Real.log t ≤ B * ((2 / δ) * t ^ (δ / 2)) :=
        mul_le_mul (hS_le _) hlog (Real.log_nonneg ht1.le) hB0
      calc (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * Real.log t * t ^ (-(s.re + 1))
          ≤ B * ((2 / δ) * t ^ (δ / 2)) * t ^ (-(δ + 1)) :=
            mul_le_mul hstep1 hpow (by positivity) (by positivity)
        _ = B * (2 / δ) * (t ^ (δ / 2) * t ^ (-(δ + 1))) := by ring
        _ = B * (2 / δ) * t ^ (-(1 + δ / 2)) := by
            rw [← Real.rpow_add ht0]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
      have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-(w + 1)))
          ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s := by
        have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1) s :=
          ((hasDerivAt_id s).add_const 1).neg
        simpa using h1.const_cpow (Or.inl hne)
      have hmul := hcpow.const_mul ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ)
      convert hmul using 1
      rw [← Complex.ofReal_log ht0.le]
      ring
  exact h_diff.differentiableAt.differentiableWithinAt

private lemma pos_of_nonneg_bounded_partialSum {f : ℕ → ℝ} {B : ℝ}
    (hS_nonneg : ∀ N, 0 ≤ ∑ k ∈ Finset.Icc 1 N, f k)
    (hS_le : ∀ N, ∑ k ∈ Finset.Icc 1 N, f k ≤ B)
    (hS1 : 0 < f 1)
    {U : Set ℂ} (hUc : IsPreconnected U)
    (hUsub : U ⊆ {s : ℂ | 0 < s.re}) (hUgt1 : {s : ℂ | 1 < s.re} ⊆ U)
    {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F U)
    (hF_eq : ∀ s : ℂ, 1 < s.re → F s = LSeries (fun n ↦ (f n : ℂ)) s)
    (hF_summ : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (f n : ℂ)) s)
    {x : ℝ} (hx : 0 < x) (hxU : (x : ℂ) ∈ U) :
    0 < (F x).re := by
  let G : ℂ → ℂ := fun s ↦ s * ∫ t in Ioi (1 : ℝ),
    ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hG_an : AnalyticOnNhd ℂ G U := by
    have hD : DifferentiableOn ℂ G {s : ℂ | 0 < s.re} :=
      differentiableOn_id.mul (partialSum_integral_differentiableOn hS_nonneg hS_le)
    exact (hD.analyticOnNhd (isOpen_re_gt 0)).mono hUsub
  have hFG : F (x : ℂ) = G (x : ℂ) := by
    have h2U : (2 : ℂ) ∈ U := hUgt1 (by simp)
    refine hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an hUc h2U ?_ hxU
    filter_upwards [(isOpen_re_gt 1).mem_nhds (by simp : 1 < (2 : ℂ).re)] with s hs
    rw [hF_eq s hs]
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (f k : ℂ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun n ↦ ?_)
      simp only [Real.rpow_zero, norm_one, mul_one, ← ofReal_sum, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hS_nonneg n)]
      exact hS_le n
    have hmul := LSeries_eq_mul_integral (fun n ↦ (f n : ℂ)) le_rfl (by linarith : (0 : ℝ) < s.re)
      (hF_summ s hs) hO
    simpa [G, ofReal_sum] using hmul
  rw [hFG]
  have hint_real : ∫ t in Ioi (1 : ℝ),
      ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-((x : ℂ) + 1)) =
      ((∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) : ℝ) : ℂ) := by
    calc ∫ t in Ioi (1 : ℝ), ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k : ℝ) : ℂ) * (t : ℂ) ^ (-((x : ℂ) + 1))
        = ∫ t in Ioi (1 : ℝ), (((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
          rw [ofReal_mul, ofReal_cpow ht0, ofReal_neg, ofReal_add, ofReal_one]
      _ = ((∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) : ℝ) : ℂ) :=
          integral_ofReal
  rw [show G (x : ℂ) = (x : ℂ) * _ from rfl, hint_real, ← ofReal_mul, ofReal_re]
  refine mul_pos hx ?_
  have hint : IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1))) (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := -(x + 1)) (by linarith) zero_lt_one).const_mul B).mono' ?_ ?_
    · exact (((measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k)).comp
        Nat.measurable_floor).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hS_nonneg _) (by positivity))]
      gcongr; exact hS_le _
  have hsub_le : ∫ t in Ioo (1 : ℝ) 2, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) ≤
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun t ht ↦ ht.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hS_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hpos_sub : 0 < ∫ t in Ioo (1 : ℝ) 2, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) := by
    have hlow : ∀ t ∈ Ioo (1 : ℝ) 2, f 1 * (2 : ℝ) ^ (-(x + 1)) ≤
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) := by
      intro t ht
      have hfl : ⌊t⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (zero_lt_one.trans ht.1).le]
        exact ⟨ht.1.le, by norm_num; exact ht.2⟩
      rw [hfl, Finset.Icc_self, Finset.sum_singleton]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans ht.1) ht.2.le (by linarith)) hS1.le
    have hconst_le : ∫ t in Ioo (1 : ℝ) 2, f 1 * (2 : ℝ) ^ (-(x + 1)) ≤
        ∫ t in Ioo (1 : ℝ) 2, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * t ^ (-(x + 1)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hlow
    have hconst_pos : 0 < ∫ t in Ioo (1 : ℝ) 2, f 1 * (2 : ℝ) ^ (-(x + 1)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
      positivity
    exact hconst_pos.trans_le hconst_le
  exact hpos_sub.trans_le hsub_le

private lemma LFunction_chi11_re_pos {x : ℝ} (hx : 0 < x) :
    0 < (LFunction chi11 x).re := by
  refine pos_of_nonneg_bounded_partialSum (f := fun n ↦ (chi11 n).re) (B := 3)
    (fun N ↦ (chi11_partialSum_bounds N).1) (fun N ↦ (chi11_partialSum_bounds N).2) ?_
    (convex_halfSpace_re_gt 0).isPreconnected Subset.rfl
    (fun s hs ↦ by show 0 < s.re; change 1 < s.re at hs; linarith)
    ((differentiable_LFunction chi11_ne_one).differentiableOn.analyticOnNhd (isOpen_re_gt 0))
    ?_ ?_ hx (by simpa using hx)
  · simp [chi11_apply]
  · intro s hs
    rw [LFunction_eq_LSeries chi11 hs]
    exact LSeries_congr (fun {n} _ ↦ (chi11_eq_re (n : ZMod 11))) s
  · intro s hs
    exact (LSeriesSummable_congr s fun {n} _ ↦ (chi11_eq_re (n : ZMod 11)).symm).mp
      (ZMod.LSeriesSummable_of_one_lt_re chi11 hs)

private lemma LFunction_chi11_ne_zero_of_real_pos {x : ℝ} (hx : 0 < x) :
    LFunction chi11 x ≠ 0 := by
  intro h
  have hpos := LFunction_chi11_re_pos hx
  rw [h, zero_re] at hpos
  exact lt_irrefl 0 hpos

private def etaCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else if Even n then -1 else 1

private lemma etaCoeff_partialSum_bounds (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 N, etaCoeff k ∧ ∑ k ∈ Finset.Icc 1 N, etaCoeff k ≤ 1 := by
  have heq : ∑ k ∈ Finset.Icc 1 N, etaCoeff k = if Even N then 0 else 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      simp only [etaCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.even_add_one]
      split_ifs <;> norm_num
  rw [heq]; split_ifs <;> norm_num

private lemma joinedIn_of_line {U : Set ℂ} {a b : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • a + t • b ∈ U) : JoinedIn U a b := by
  refine ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩, ?_⟩
  intro t
  exact h t.1 t.2.1 t.2.2

private lemma riemannZeta_ne_zero_of_real_pos {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    riemannZeta x ≠ 0 := by
  by_cases h1 : 1 ≤ x
  · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1)
  · intro hzero
    let U : Set ℂ := {s : ℂ | 0 < s.re} \ {1}
    have hUo : IsOpen U := (isOpen_re_gt 0).sdiff isClosed_singleton
    have hUc : IsPreconnected U := by
      refine IsPathConnected.isConnected ?_ |>.isPreconnected
      refine ⟨2, ⟨by simp, by norm_num⟩, ?_⟩
      rintro y ⟨hy_re, hy1⟩
      change 0 < y.re at hy_re
      by_cases him : y.im = 0
      · have hp1 : JoinedIn U 2 (2 + I) := joinedIn_of_line fun t ht0 ht1 ↦ by
          refine ⟨by simp only [Set.mem_ofPred_eq]; simp [Complex.real_smul]; linarith, ?_⟩
          intro h
          have h1 : (1 - t) • (2 : ℂ) + t • (2 + I) = 1 := h
          have hre := congrArg Complex.re h1
          simp [Complex.real_smul] at hre
          linarith
        have hp2 : JoinedIn U (2 + I) (y + I) := joinedIn_of_line fun t ht0 ht1 ↦ by
          have hpos : 0 < (1 - t) * 2 + t * y.re := by
            rcases eq_or_lt_of_le ht0 with rfl | ht0'
            · norm_num
            · nlinarith
          refine ⟨by simp only [Set.mem_ofPred_eq]; simp [Complex.real_smul]; linarith, ?_⟩
          intro h
          have h1 : (1 - t) • ((2 : ℂ) + I) + t • (y + I) = 1 := h
          have him' := congrArg Complex.im h1
          simp [Complex.real_smul, him] at him'
        have hp3 : JoinedIn U (y + I) y := joinedIn_of_line fun t ht0 ht1 ↦ by
          refine ⟨by simp only [Set.mem_ofPred_eq]; simp [Complex.real_smul]; nlinarith, ?_⟩
          intro h
          have h1 : (1 - t) • (y + I) + t • y = 1 := h
          have hre := congrArg Complex.re h1
          have him' := congrArg Complex.im h1
          simp [Complex.real_smul, him] at hre him'
          have ht1' : t = 1 := by linarith
          subst ht1'
          have hyre1 : y.re = 1 := by linarith
          apply hy1
          exact Complex.ext (by simp [hyre1]) (by simp [him])
        exact (hp1.trans hp2).trans hp3
      · refine joinedIn_of_line fun t ht0 ht1 ↦ ?_
        have hpos : 0 < (1 - t) * 2 + t * y.re := by
          rcases eq_or_lt_of_le ht0 with rfl | ht0'
          · norm_num
          · nlinarith
        refine ⟨by simp only [Set.mem_ofPred_eq]; simp [Complex.real_smul]; linarith, ?_⟩
        intro h
        have h1 : (1 - t) • (2 : ℂ) + t • y = 1 := h
        have him' := congrArg Complex.im h1
        simp [Complex.real_smul] at him'
        rcases him' with rfl | h0
        · have hre := congrArg Complex.re h1
          simp at hre
        · exact absurd h0 him
    have hF_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) hUo
      refine DifferentiableAt.differentiableWithinAt ?_
      refine ((differentiableAt_const 1).sub ?_).mul (differentiableAt_riemannZeta hs.2)
      exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl (by norm_num))
    have hF_summ : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n ↦ (etaCoeff n : ℂ)) s := by
      intro s hs
      refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ ?_) hs
      simp only [etaCoeff]
      split_ifs <;> norm_num
    have hF_eq : ∀ s : ℂ, 1 < s.re →
        (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = LSeries (fun n ↦ (etaCoeff n : ℂ)) s := by
      intro s hs
      have h1_sum : LSeriesSummable 1 s := LSeriesSummable_one_iff.mpr hs
      have heven_sum : Summable fun n : ℕ ↦ if Even n then LSeries.term 1 s n else 0 := by
        refine Summable.of_norm_bounded (g := fun n ↦ ‖LSeries.term 1 s n‖) h1_sum.norm fun n ↦ ?_
        split_ifs <;> simp
      have htsum_even : ∑' n : ℕ, (if Even n then LSeries.term 1 s n else 0) =
          (2 : ℂ) ^ (-s) * riemannZeta s := by
        have hcomp : ∑' n : ℕ, (if Even n then LSeries.term 1 s n else 0) =
            ∑' k : ℕ, LSeries.term 1 s (2 * k) := by
          refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ 2 * k.1) ?_ ?_ ?_
          · intro a b h; dsimp at h; exact Subtype.ext (by omega)
          · intro n hn
            simp only [Function.mem_support, ne_eq] at hn
            have hev : Even n := by
              by_contra hne; simp [hne] at hn
            rcases hev with ⟨k, rfl⟩
            have hne2 : LSeries.term 1 s (2 * k) ≠ 0 := by
              rw [two_mul]
              have hk : Even (k + k) := ⟨k, rfl⟩
              simpa [hk] using hn
            exact ⟨⟨k, hne2⟩, by dsimp; omega⟩
          · intro k; simp
        rw [hcomp, ← LSeries_one_eq_riemannZeta hs, LSeries, ← tsum_mul_left]
        congr 1; ext k
        rcases eq_or_ne k 0 with rfl | hk
        · simp [LSeries.term]
        · simp only [LSeries.term_of_ne_zero (by omega : 2 * k ≠ 0), LSeries.term_of_ne_zero hk,
            Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
          have hmul_pow : ((2 : ℂ) * (k : ℂ)) ^ s = (2 : ℂ) ^ s * (k : ℂ) ^ s := by
            have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (k : ℝ))
              (by positivity) (Nat.cast_nonneg k) s
            simpa using this
          rw [hmul_pow, cpow_neg, one_div, one_div, mul_inv]
      have hterm_eq : ∀ n : ℕ, LSeries.term (fun k ↦ (etaCoeff k : ℂ)) s n =
          LSeries.term 1 s n - 2 * (if Even n then LSeries.term 1 s n else 0) := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · simp only [LSeries.term_of_ne_zero hn, etaCoeff, hn, ↓reduceIte, Pi.one_apply]
          split_ifs <;> push_cast <;> ring
      rw [LSeries, tsum_congr hterm_eq, Summable.tsum_sub h1_sum (heven_sum.mul_left 2),
        tsum_mul_left, htsum_even, show (∑' n : ℕ, LSeries.term 1 s n) = LSeries 1 s from rfl,
        LSeries_one_eq_riemannZeta hs]
      have hpow : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
        rw [sub_eq_add_neg, cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), cpow_one]
      rw [← mul_assoc, hpow]
      ring
    have hpos := pos_of_nonneg_bounded_partialSum (f := etaCoeff) (B := 1)
      (fun N ↦ (etaCoeff_partialSum_bounds N).1) (fun N ↦ (etaCoeff_partialSum_bounds N).2)
      (by simp [etaCoeff]) hUc (fun _ h ↦ h.1)
      (fun s hs ↦ by
        change 1 < s.re at hs
        refine ⟨by show 0 < s.re; linarith, ?_⟩
        intro h
        have hs1 : s = 1 := h
        subst hs1
        simp at hs)
      hF_an hF_eq hF_summ hx ⟨by simpa using hx, by simpa [Complex.ext_iff] using hx1⟩
    rw [hzero, mul_zero, zero_re] at hpos
    exact lt_irrefl 0 hpos

/-! ### Part 3: Weighted prime-counting error E0 is Polar -/

private def w11 (n : ℕ) : ℝ := (1 + (chi11 n).re) * Λ n

private def psiW (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w11 n

private def E0 (v : ℝ) : ℝ := (psiW (Real.exp v) - Real.exp v) / Real.exp v

private lemma w11_nonneg (n : ℕ) : 0 ≤ w11 n := by
  have h1 : -1 ≤ (chi11 n).re := by
    rw [chi11_apply, intCast_re, chi11Z_apply_nat]
    split_ifs <;> norm_num
  exact mul_nonneg (by linarith) vonMangoldt_nonneg

private lemma w11_le (n : ℕ) : w11 n ≤ 2 * (n : ℝ) := by
  have h1 : 1 + (chi11 n).re ≤ 2 := by
    rw [chi11_apply, intCast_re, chi11Z_apply_nat]
    split_ifs <;> norm_num
  have h2 : Λ n ≤ (n : ℝ) := (vonMangoldt_le_log).trans (Real.log_le_self (Nat.cast_nonneg n))
  exact mul_le_mul h1 h2 vonMangoldt_nonneg (by norm_num)

private lemma psiW_le (x : ℝ) (hx : 0 ≤ x) : psiW x ≤ 2 * x ^ 2 := by
  unfold psiW
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w11 n
      ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (2 * x) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
        exact (w11_le n).trans (by linarith)
    _ = ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) * (2 * x) := by simp
    _ ≤ x * (2 * x) := by
        have hc : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
          simp only [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le hx
        gcongr
    _ = 2 * x ^ 2 := by ring

private lemma abs_E0_le {v : ℝ} (hv : 0 ≤ v) : |E0 v| ≤ 3 * Real.exp v := by
  have hexp : 0 < Real.exp v := Real.exp_pos v
  have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv
  have hpsi_nn : 0 ≤ psiW (Real.exp v) := Finset.sum_nonneg fun n _ ↦ w11_nonneg n
  have hpsi_ub : psiW (Real.exp v) / Real.exp v ≤ 2 * Real.exp v := by
    rw [div_le_iff₀ hexp]
    calc psiW (Real.exp v) ≤ 2 * (Real.exp v) ^ 2 := psiW_le _ hexp.le
      _ = 2 * Real.exp v * Real.exp v := by ring
  unfold E0
  rw [sub_div, div_self hexp.ne']
  calc |psiW (Real.exp v) / Real.exp v - 1|
      ≤ |psiW (Real.exp v) / Real.exp v| + |1| := abs_sub _ _
    _ = psiW (Real.exp v) / Real.exp v + 1 := by
        rw [abs_of_nonneg (div_nonneg hpsi_nn hexp.le), abs_one]
    _ ≤ 2 * Real.exp v + Real.exp v := by linarith
    _ = 3 * Real.exp v := by ring

private lemma tendsto_sub_mul_logDeriv_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : ∃ w : ℂ, f w ≠ 0) (ρ : ℂ) :
    (analyticOrderNatAt f ρ = 0 ↔ f ρ ≠ 0) ∧
    Tendsto (fun z ↦ (z - ρ) * logDeriv f z) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  have han : AnalyticAt ℂ f ρ := hf.analyticAt ρ
  have hnot_top : analyticOrderAt f ρ ≠ ⊤ := by
    intro htop
    have hzero : f = 0 :=
      (analyticOrderAt_eq_top_iff_eq_zero ρ (fun z ↦ hf.analyticAt z)).1 htop
    rcases hne with ⟨w, hw⟩
    exact hw (congrFun hzero w)
  obtain ⟨g, hg_an, hg_ne, hfe⟩ := han.analyticOrderAt_ne_top.1 hnot_top
  refine ⟨?_, ?_⟩
  · have hval := hfe.eq_of_nhds
    simp [hval, hg_ne]
  · have h_ev : (fun z ↦ (z - ρ) * logDeriv f z) =ᶠ[𝓝[≠] ρ]
        fun z ↦ (analyticOrderNatAt f ρ : ℂ) + (z - ρ) * (deriv g z / g z) := by
      rw [eventuallyEq_iff_exists_mem]
      have hmem : ∀ᶠ z in 𝓝[≠] ρ, z ≠ ρ ∧ f z = (z - ρ) ^ analyticOrderNatAt f ρ * g z ∧
          deriv f z = deriv (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ * g w) z ∧
          g z ≠ 0 ∧ DifferentiableAt ℂ g z := by
        filter_upwards [self_mem_nhdsWithin, hfe.filter_mono nhdsWithin_le_nhds,
          hfe.deriv.filter_mono nhdsWithin_le_nhds,
          (hg_an.continuousAt.eventually_ne hg_ne).filter_mono nhdsWithin_le_nhds,
          (hg_an.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
          with z hz1 hz2 hz3 hz4 hz5
        exact ⟨hz1, hz2, hz3, hz4, hz5.differentiableAt⟩
      refine ⟨_, hmem, ?_⟩
      rintro z ⟨hz1, hz2, hz3, hz4, hz5⟩
      dsimp only
      have hsub : z - ρ ≠ 0 := sub_ne_zero.mpr hz1
      rw [logDeriv_apply, hz2, hz3]
      have hderiv : deriv (fun w ↦ (w - ρ) ^ analyticOrderNatAt f ρ * g w) z =
          (analyticOrderNatAt f ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt f ρ - 1) * g z +
          (z - ρ) ^ analyticOrderNatAt f ρ * deriv g z := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (w - ρ) ^ analyticOrderNatAt f ρ)
            ((analyticOrderNatAt f ρ : ℂ) * (z - ρ) ^ (analyticOrderNatAt f ρ - 1) * 1) z :=
          ((hasDerivAt_id z).sub_const ρ).pow _
        simpa using (h1.fun_mul hz5.hasDerivAt).deriv
      rw [hderiv]
      cases hm : analyticOrderNatAt f ρ with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        have hpow : (z - ρ) ^ k ≠ 0 := pow_ne_zero k hsub
        field_simp [hsub, hpow, hz4]
    have hlim : Tendsto (fun z : ℂ ↦ (analyticOrderNatAt f ρ : ℂ) + (z - ρ) * (deriv g z / g z))
        (𝓝[≠] ρ) (𝓝 ((analyticOrderNatAt f ρ : ℂ) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have hc : ContinuousAt (fun z : ℂ ↦ (z - ρ) * (deriv g z / g z)) ρ :=
        (continuousAt_id.sub continuousAt_const).mul (hg_an.deriv.div hg_an hg_ne).continuousAt
      have hct : Tendsto (fun z : ℂ ↦ (z - ρ) * (deriv g z / g z)) (𝓝 ρ) (𝓝 0) := by
        simpa using hc.tendsto
      exact hct.mono_left nhdsWithin_le_nhds
    rw [add_zero] at hlim
    exact hlim.congr' h_ev.symm

private def Phi0 (s : ℂ) : ℂ :=
  -(1 + logDeriv (LFunctionTrivChar₁ 1) s + logDeriv (LFunction chi11) s) / s

private def res0 (ρ : ℂ) : ℂ :=
  -((analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ : ℂ) +
    (analyticOrderNatAt (LFunction chi11) ρ : ℂ)) / ρ

private lemma isPolar_E0 : IsPolar E0 res0 := by
  have hzeta1_diff : Differentiable ℂ (LFunctionTrivChar₁ 1) := differentiable_LFunctionTrivChar₁ 1
  have hchi11_diff : Differentiable ℂ (LFunction chi11) := differentiable_LFunction chi11_ne_one
  have hE0_meas : Measurable E0 := by
    have hpsi_meas : Measurable (fun v : ℝ ↦ psiW (Real.exp v)) :=
      (measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w11 k)).comp
        (Nat.measurable_floor.comp Real.measurable_exp)
    exact (hpsi_meas.sub Real.measurable_exp).div Real.measurable_exp
  refine ⟨hE0_meas, 3, Phi0, ?_, fun v hv ↦ abs_E0_le hv, ?_, ?_⟩
  · intro s
    unfold Phi0
    have h1 : MeromorphicAt (logDeriv (LFunctionTrivChar₁ 1)) s := by
      rw [show logDeriv (LFunctionTrivChar₁ 1) = fun z ↦ deriv (LFunctionTrivChar₁ 1) z / LFunctionTrivChar₁ 1 z from rfl]
      exact (hzeta1_diff.analyticAt s).deriv.meromorphicAt.div (hzeta1_diff.analyticAt s).meromorphicAt
    have h2 : MeromorphicAt (logDeriv (LFunction chi11)) s := by
      rw [show logDeriv (LFunction chi11) = fun z ↦ deriv (LFunction chi11) z / LFunction chi11 z from rfl]
      exact (hchi11_diff.analyticAt s).deriv.meromorphicAt.div (hchi11_diff.analyticAt s).meromorphicAt
    exact ((((analyticAt_const (v := (1 : ℂ))).meromorphicAt.add h1).add h2).neg).div
      analyticAt_id.meromorphicAt
  · intro s hs
    have hs1 : 1 < s.re := by linarith
    have hs_ne0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; linarith
    have hs_ne1 : s ≠ 1 := by intro h; rw [h, one_re] at hs; linarith
    have h_int1 : IntegrableOn (fun v : ℝ ↦ (psiW (Real.exp v) : ℂ) * Complex.exp (-s * (v : ℂ))) (Ioi 0) := by
      have hmeas : Measurable (fun v : ℝ ↦ (psiW (Real.exp v) : ℂ) * Complex.exp (-s * (v : ℂ))) := by
        have hpsi : Measurable (fun v : ℝ ↦ psiW (Real.exp v)) :=
          (measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w11 k)).comp
            (Nat.measurable_floor.comp Real.measurable_exp)
        exact (Complex.measurable_ofReal.comp hpsi).mul (by fun_prop)
      refine ((integrableOn_exp_mul_Ioi (by linarith : 2 - s.re < 0) 0).const_mul 2).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hnn : 0 ≤ psiW (Real.exp v) := Finset.sum_nonneg fun n _ ↦ w11_nonneg n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn, Complex.norm_exp]
      simp only [mul_re, neg_re, ofReal_re, neg_im, ofReal_im, mul_zero, sub_zero]
      calc psiW (Real.exp v) * Real.exp (-s.re * v)
          ≤ (2 * (Real.exp v) ^ 2) * Real.exp (-s.re * v) := by
            gcongr; exact psiW_le _ (Real.exp_pos v).le
        _ = 2 * (Real.exp (2 * v) * Real.exp (-s.re * v)) := by
            rw [sq, ← Real.exp_add, two_mul]; ring
        _ = 2 * Real.exp ((2 - s.re) * v) := by
            rw [← Real.exp_add]; congr 2; ring
    have h_int2 : IntegrableOn (fun v : ℝ ↦ Complex.exp ((1 - s) * (v : ℂ))) (Ioi 0) :=
      integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
    have h_eq_integrand : EqOn
        (fun v : ℝ ↦ (E0 v : ℂ) * Complex.exp ((1 - s) * (v : ℂ)))
        (fun v : ℝ ↦ (psiW (Real.exp v) : ℂ) * Complex.exp (-s * (v : ℂ)) - Complex.exp ((1 - s) * (v : ℂ)))
        (Ioi 0) := by
      intro v _
      dsimp only [E0]
      rw [sub_div, div_self (Real.exp_pos v).ne', ofReal_sub, ofReal_div, ofReal_one, sub_mul,
        one_mul, div_mul_eq_mul_div, ofReal_exp, mul_div_assoc, ← Complex.exp_sub]
      congr 3; ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq_integrand, integral_sub h_int1 h_int2]
    have h_val2 : ∫ v : ℝ in Ioi 0, Complex.exp ((1 - s) * (v : ℂ)) = 1 / (s - 1) := by
      rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
      simp only [ofReal_zero, mul_zero, Complex.exp_zero]
      have hne1 : (1 : ℂ) - s ≠ 0 := by intro h; apply hs_ne1; linear_combination -h
      have hne2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      field_simp [hne1, hne2]
      ring
    have h_val1 : ∫ v : ℝ in Ioi 0, (psiW (Real.exp v) : ℂ) * Complex.exp (-s * (v : ℂ)) =
        LSeries (fun n ↦ (w11 n : ℂ)) s / s := by
      have hsub : ∫ v : ℝ in Ioi 0, (psiW (Real.exp v) : ℂ) * Complex.exp (-s * (v : ℂ)) =
          ∫ x : ℝ in Ioi 1, (psiW x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
        have hc := integral_comp_exp_Ioi (fun x : ℝ ↦ (psiW x : ℂ) * (x : ℂ) ^ (-(s + 1))) 0
        rw [Real.exp_zero] at hc
        rw [← hc]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        have hexp_pow : ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (v : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
            ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
          congr 1; ring
        rw [Complex.real_smul, ← mul_assoc, mul_comm (Real.exp v : ℂ), mul_assoc,
          hexp_pow, ofReal_exp, ← Complex.exp_add]
        congr 2; ring
      rw [hsub]
      have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, w11 k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (2 : ℝ) := by
        refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_)
        have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, w11 k := Finset.sum_nonneg fun k _ ↦ w11_nonneg k
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.rpow_two]
        simpa [psiW, Nat.floor_natCast] using psiW_le (n : ℝ) (Nat.cast_nonneg n)
      have hLS := LSeries_eq_mul_integral_of_nonneg w11 (r := 2) (by norm_num) hs hO w11_nonneg
      rw [hLS, mul_div_cancel_left₀ _ hs_ne0]
      congr 1; ext x; simp [psiW]
    have h_LS_val : LSeries (fun n ↦ (w11 n : ℂ)) s =
        1 / (s - 1) - logDeriv (LFunctionTrivChar₁ 1) s - logDeriv (LFunction chi11) s := by
      have hterm : ∀ n : ℕ, LSeries.term (fun k ↦ (w11 k : ℂ)) s n =
          LSeries.term (fun k ↦ (Λ k : ℂ)) s n +
          LSeries.term (fun k ↦ chi11 k * (Λ k : ℂ)) s n := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · simp only [LSeries.term_of_ne_zero hn, w11, ofReal_mul, ofReal_add, ofReal_one,
            ← chi11_eq_re]
          ring
      have hsum1 : LSeriesSummable (fun k ↦ (Λ k : ℂ)) s := LSeriesSummable_vonMangoldt hs1
      have hsum2 : LSeriesSummable (fun k ↦ chi11 k * (Λ k : ℂ)) s :=
        LSeriesSummable_twist_vonMangoldt chi11 hs1
      rw [LSeries, tsum_congr hterm, Summable.tsum_add hsum1 hsum2]
      have h_lam : (∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) s n) =
          1 / (s - 1) - logDeriv (LFunctionTrivChar₁ 1) s := by
        change LSeries (fun k ↦ (Λ k : ℂ)) s = _
        rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1]
        have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
        have htriv : LFunctionTrivChar 1 = riemannZeta := LFunction_modOne_eq
        have hval : LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
          rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne1, htriv]
        have hder : deriv (LFunctionTrivChar₁ 1) s =
            (s - 1) * deriv riemannZeta s + riemannZeta s := by
          rw [deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs_ne1, htriv]
        rw [logDeriv_apply, hval, hder]
        have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
        field_simp [hsub, hz_ne]
        ring
      have h_chi : (∑' n : ℕ, LSeries.term (fun k ↦ chi11 k * (Λ k : ℂ)) s n) =
          -logDeriv (LFunction chi11) s := by
        change LSeries (fun k ↦ chi11 k * (Λ k : ℂ)) s = _
        have h1 := LSeries_twist_vonMangoldt_eq chi11 hs1
        have h2 : LFunction chi11 s = LSeries (chi11 ·) s := LFunction_eq_LSeries chi11 hs1
        have h3 : deriv (LFunction chi11) s = deriv (LSeries (chi11 ·)) s :=
          deriv_LFunction_eq_deriv_LSeries chi11 hs1
        rw [logDeriv_apply, h2, h3, ← neg_div]
        exact h1
      rw [h_lam, h_chi]; ring
    rw [h_val1, h_val2, h_LS_val]
    unfold Phi0
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    field_simp [hs_ne0, hsub]
    ring
  · intro ρ hρ
    have hρ0 : ρ ≠ 0 := by intro h; rw [h, zero_re] at hρ; linarith
    have h1 := (tendsto_sub_mul_logDeriv_entire hzeta1_diff
      ⟨1, LFunctionTrivChar₁_apply_one_ne_zero 1⟩ ρ).2
    have h2 := (tendsto_sub_mul_logDeriv_entire hchi11_diff
      ⟨1, LFunction_apply_one_ne_zero chi11_ne_one⟩ ρ).2
    have h0 : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      have hc : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝 ρ) (𝓝 0) := by
        simpa using ((continuousAt_id (x := ρ)).fun_sub (continuousAt_const (x := ρ) (y := ρ))).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (𝓝[≠] ρ) (𝓝 ρ⁻¹) :=
      (continuousAt_inv₀ hρ0).tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (((h0.add h1).add h2).neg).mul hinv
    simp only [zero_add] at hcomb
    refine hcomb.congr fun z ↦ ?_
    unfold Phi0
    ring

/-! ### Part 4: Existence of a zero of LFunction chi11 on Re s = 1/2 -/

private lemma completedLFunction_chi11_half_re_pos :
    0 < (completedLFunction chi11 ((1 / 2 : ℝ) : ℂ)).re := by
  have hL := LFunction_chi11_re_pos (x := (1 / 2 : ℝ)) (by norm_num)
  have hrel := LFunction_eq_completed_div_gammaFactor chi11 ((1 / 2 : ℝ) : ℂ) (Or.inr (by decide))
  rw [chi11_odd.gammaFactor_def] at hrel
  have hG_real : Gammaℝ (((1 / 2 : ℝ) : ℂ) + 1) =
      (((π : ℝ) ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4) : ℝ) : ℂ) := by
    rw [Gammaℝ_def]
    have h32 : (((1 / 2 : ℝ) : ℂ) + 1) = ((3 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [h32]
    have hdiv : ((3 / 2 : ℝ) : ℂ) / 2 = ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
    have hnegdiv : -((3 / 2 : ℝ) : ℂ) / 2 = ((-(3 / 4 : ℝ)) : ℂ) := by push_cast; norm_num
    rw [hdiv, hnegdiv, Complex.Gamma_ofReal, ← ofReal_neg, ← ofReal_cpow Real.pi_pos.le, ofReal_mul]
  have hG_pos : 0 < (π : ℝ) ^ (-(3 / 4 : ℝ)) * Real.Gamma (3 / 4) :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  have hG_ne : Gammaℝ (((1 / 2 : ℝ) : ℂ) + 1) ≠ 0 := by
    rw [hG_real]; exact ofReal_ne_zero.mpr hG_pos.ne'
  have hcomp : completedLFunction chi11 ((1 / 2 : ℝ) : ℂ) =
      LFunction chi11 ((1 / 2 : ℝ) : ℂ) * Gammaℝ (((1 / 2 : ℝ) : ℂ) + 1) := by
    rw [hrel, div_mul_cancel₀ _ hG_ne]
  rw [hcomp, hG_real, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_pos hL hG_pos

private lemma rootNumber_chi11_eq_one : rootNumber chi11 = 1 := by
  have hfe := chi11_isPrimitive.completedLFunction_one_sub ((1 / 2 : ℝ) : ℂ)
  have hhalf : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hzero : ((1 / 2 : ℝ) : ℂ) - 1 / 2 = 0 := by push_cast; ring
  rw [hhalf, hzero, cpow_zero, one_mul, chi11_inv] at hfe
  have hne : completedLFunction chi11 ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hpos := completedLFunction_chi11_half_re_pos
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  have hmul : (rootNumber chi11 - 1) * completedLFunction chi11 ((1 / 2 : ℝ) : ℂ) = 0 := by
    linear_combination -hfe
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)

private lemma gaussSum_chi11_eq : gaussSum chi11 ZMod.stdAddChar = I * (Real.sqrt 11 : ℂ) := by
  have hr := rootNumber_chi11_eq_one
  rw [rootNumber, ite_eq_right chi11_odd.not_even, pow_one] at hr
  have hsqrt : ((11 : ℕ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 11 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 11)]
    norm_num
  rw [hsqrt] at hr
  have hne1 : (Real.sqrt 11 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne2 : (I : ℂ) ≠ 0 := I_ne_zero
  rw [div_eq_iff hne1, one_mul, div_eq_iff hne2] at hr
  rw [hr, mul_comm]

private def theta11 (t : ℝ) : ℝ :=
  ∑' n : ℕ, (chi11 n).re * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * t / 11)

private lemma abs_chi11_re_le_one (n : ℕ) : |(chi11 n).re| ≤ 1 := by
  rw [chi11_apply, intCast_re, chi11Z_apply_nat]
  split_ifs <;> norm_num

private lemma summable_nat_mul_exp_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * (n : ℝ) ^ 2) := by
  have hgeom : Summable fun n : ℕ ↦ (2 / c) * (Real.exp (-(c / 2))) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hgeom
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      nlinarith
  have h1 : Real.exp (-c * (n : ℝ) ^ 2) ≤ Real.exp (-c * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : (c / 2) * (n : ℝ) ≤ Real.exp ((c / 2) * (n : ℝ)) :=
    (le_add_of_nonneg_left zero_le_one).trans (by
      simpa [add_comm] using Real.add_one_le_exp ((c / 2) * (n : ℝ)))
  calc (n : ℝ) * Real.exp (-c * (n : ℝ) ^ 2)
      ≤ (n : ℝ) * Real.exp (-c * (n : ℝ)) := by gcongr
    _ = (2 / c) * ((c / 2) * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by field_simp
    _ ≤ (2 / c) * Real.exp ((c / 2) * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by gcongr
    _ = (2 / c) * Real.exp (-(c / 2) * (n : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = (2 / c) * (Real.exp (-(c / 2))) ^ n := by
        rw [← Real.exp_nat_mul]; congr 2; ring

private lemma summable_theta11 {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ ↦ (chi11 n).re * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * t / 11) := by
  have hc : 0 < π * t / 11 := by positivity
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) * Real.exp (-(π * t / 11) * (n : ℝ) ^ 2))
    (summable_nat_mul_exp_sq hc) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (Real.exp_pos _).le]
  have harg : -π * (n : ℝ) ^ 2 * t / 11 = -(π * t / 11) * (n : ℝ) ^ 2 := by ring
  rw [harg]
  calc |(chi11 n).re| * (n : ℝ) * Real.exp (-(π * t / 11) * (n : ℝ) ^ 2)
      ≤ 1 * (n : ℝ) * Real.exp (-(π * t / 11) * (n : ℝ) ^ 2) := by
        gcongr; exact abs_chi11_re_le_one n
    _ = (n : ℝ) * Real.exp (-(π * t / 11) * (n : ℝ) ^ 2) := by ring

private lemma sum_chi11_oddKernel {x : ℝ} (hx : 0 < x) :
    ∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) x =
      (2 / 11 : ℝ) * theta11 (x / 11) := by
  have hsum_j : ∀ j : ZMod 11, HasSum
      (fun n : ℤ ↦ (chi11 j).re * ((n : ℝ) + (j.val : ℝ) / 11) *
        Real.exp (-π * ((n : ℝ) + (j.val : ℝ) / 11) ^ 2 * x))
      ((chi11 j).re * oddKernel (ZMod.toAddCircle j) x) := by
    intro j
    have h := (hasSum_int_oddKernel ((j.val : ℝ) / 11) hx).mul_left (chi11 j).re
    rw [ZMod.toAddCircle_apply]
    simpa [mul_assoc] using h
  let fpair : ZMod 11 × ℤ → ℝ := fun p ↦
    (chi11 p.1).re * ((p.2 : ℝ) + (p.1.val : ℝ) / 11) *
      Real.exp (-π * ((p.2 : ℝ) + (p.1.val : ℝ) / 11) ^ 2 * x)
  have hsum_prod : HasSum fpair (∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) x) := by
    have hslice : ∀ j : ZMod 11, HasSum (fun p : ZMod 11 × ℤ ↦ if p.1 = j then fpair p else 0)
        ((chi11 j).re * oddKernel (ZMod.toAddCircle j) x) := by
      intro j
      have hinj : Function.Injective (fun n : ℤ ↦ (j, n)) := fun a b h ↦ (Prod.mk.inj h).2
      refine (Function.Injective.hasSum_iff hinj (fun p hp ↦ ?_)).mp ?_
      · have hne : p.1 ≠ j := fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩
        simp [hne]
      · simpa [Function.comp_def, fpair] using hsum_j j
    have htot := hasSum_sum (s := (Finset.univ : Finset (ZMod 11))) fun j _ ↦ hslice j
    refine htot.congr_fun fun p ↦ ?_
    simp
  let e : ZMod 11 × ℤ ≃ ℤ :=
    { toFun := fun p ↦ 11 * p.2 + (p.1.val : ℤ)
      invFun := fun m ↦ ((m : ZMod 11), m / 11)
      left_inv := fun ⟨j, n⟩ ↦ by
        dsimp only
        have hj : (j.val : ℤ) < 11 := by exact_mod_cast j.val_lt
        have hj0 : 0 ≤ (j.val : ℤ) := Int.natCast_nonneg j.val
        refine Prod.ext ?_ ?_
        · push_cast
          rw [ZMod.natCast_zmod_val]
          have : (11 : ZMod 11) = 0 := by decide
          simp [this]
        · omega
      right_inv := fun m ↦ by
        dsimp only
        have hmod_nn : 0 ≤ Int.emod m 11 := Int.emod_nonneg m (by decide)
        have hmod_lt : Int.emod m 11 < 11 := Int.emod_lt_of_pos m (by decide)
        have hval : ((m : ZMod 11).val : ℤ) = Int.emod m 11 := by
          have hm : ((Int.emod m 11).toNat : ZMod 11) = (m : ZMod 11) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hmod_nn]
            rw [ZMod.intCast_eq_intCast_iff]
            exact Int.mod_modEq m 11
          rw [← hm, ZMod.val_natCast_of_lt (by omega : (Int.emod m 11).toNat < 11),
            Int.toNat_of_nonneg hmod_nn]
        rw [hval]
        change 11 * (m / 11) + m % 11 = m
        omega }
  have hsum_int : HasSum (fun m : ℤ ↦ (1 / 11 : ℝ) * (chi11 (m : ZMod 11)).re * (m : ℝ) *
      Real.exp (-π * (m : ℝ) ^ 2 * (x / 11) / 11))
      (∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) x) := by
    refine (e.hasSum_iff (f := fun m : ℤ ↦ (1 / 11 : ℝ) * (chi11 (m : ZMod 11)).re * (m : ℝ) *
      Real.exp (-π * (m : ℝ) ^ 2 * (x / 11) / 11))).mp ?_
    refine hsum_prod.congr_fun fun ⟨j, n⟩ ↦ ?_
    dsimp only [fpair, e, Equiv.coe_fn_mk, Function.comp_apply]
    have hchi : (chi11 ((11 * n + (j.val : ℤ) : ℤ) : ZMod 11)).re = (chi11 j).re := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have : (11 : ZMod 11) = 0 := by decide
      simp [this]
    rw [hchi]
    have hlin : ((n : ℝ) + (j.val : ℝ) / 11) = (11 * (n : ℝ) + (j.val : ℝ)) / 11 := by ring
    push_cast
    rw [hlin]
    ring_nf
  have hsum_nat := hsum_int.nat_add_neg
  have hzero_term : (1 / 11 : ℝ) * (chi11 ((0 : ℤ) : ZMod 11)).re * ((0 : ℤ) : ℝ) *
      Real.exp (-π * ((0 : ℤ) : ℝ) ^ 2 * (x / 11) / 11) = 0 := by simp
  rw [hzero_term, add_zero] at hsum_nat
  have hfinal : HasSum
      (fun n : ℕ ↦ (2 / 11 : ℝ) * ((chi11 n).re * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * (x / 11) / 11)))
      (∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) x) := by
    refine hsum_nat.congr_fun fun n ↦ ?_
    have hneg_chi : (chi11 (-(n : ZMod 11))).re = -(chi11 n).re := by
      have := chi11_odd.to_fun (n : ZMod 11)
      have hre := congrArg Complex.re this
      simpa using hre
    push_cast
    rw [hneg_chi]
    ring_nf
  rw [← hfinal.tsum_eq, tsum_mul_left, theta11]

private lemma sum_chi11_sinKernel {u : ℝ} (hu : 0 < u) :
    ∑ j : ZMod 11, (chi11 j).re * sinKernel (ZMod.toAddCircle j) u =
      2 * Real.sqrt 11 * theta11 (11 * u) := by
  have hsum_j : ∀ j : ZMod 11, HasSum
      (fun n : ℕ ↦ (chi11 j).re * (2 * (n : ℝ) * Real.sin (2 * π * ((j.val : ℝ) / 11) * (n : ℝ)) *
        Real.exp (-π * (n : ℝ) ^ 2 * u)))
      ((chi11 j).re * sinKernel (ZMod.toAddCircle j) u) := by
    intro j
    rw [ZMod.toAddCircle_apply]
    exact (hasSum_nat_sinKernel ((j.val : ℝ) / 11) hu).mul_left (chi11 j).re
  have hsum_all := hasSum_sum (s := (Finset.univ : Finset (ZMod 11))) fun j _ ↦ hsum_j j
  have hgauss_sin : ∀ n : ℕ,
      ∑ j : ZMod 11, (chi11 j).re * Real.sin (2 * π * ((j.val : ℝ) / 11) * (n : ℝ)) =
      Real.sqrt 11 * (chi11 n).re := by
    intro n
    have hg := gaussSum_mulShift_of_isPrimitive (e := ZMod.stdAddChar)
      chi11_isPrimitive (n : ZMod 11)
    rw [chi11_inv, gaussSum_chi11_eq] at hg
    have him := congrArg Complex.im hg
    have hrhs : (chi11 (n : ZMod 11) * (I * (Real.sqrt 11 : ℂ))).im = Real.sqrt 11 * (chi11 n).re := by
      rw [chi11_eq_re (n : ZMod 11)]
      simp [mul_re, mul_im]
      ring
    rw [hrhs] at him
    rw [← him, gaussSum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chi11_eq_re j, AddChar.mulShift_apply, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have hval_eq : (((n : ZMod 11) * j).val : ℝ) / 11 - ((j.val : ℝ) / 11) * (n : ℝ) =
        -(((((n * j.val) / 11 : ℕ) : ℝ))) := by
      have hdiv : n * j.val = 11 * ((n * j.val) / 11) + ((n : ZMod 11) * j).val := by
        have hcast : ((n * j.val : ℕ) : ZMod 11) = (n : ZMod 11) * j := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [← hcast, ZMod.val_natCast]
        exact (Nat.div_add_mod (n * j.val) 11).symm
      have hdivR : (n : ℝ) * (j.val : ℝ) =
          11 * (((n * j.val) / 11 : ℕ) : ℝ) + (((n : ZMod 11) * j).val : ℝ) := by
        exact_mod_cast hdiv
      linarith
    have harg_eq : 2 * π * ((((n : ZMod 11) * j).val : ℝ) / 11) =
        2 * π * ((j.val : ℝ) / 11) * (n : ℝ) - (((n * j.val) / 11 : ℕ) : ℝ) * (2 * π) := by
      linear_combination (2 * π) * hval_eq
    have hexp_im : (((chi11 j).re : ℂ) *
        Complex.exp (2 * π * I * (((n : ZMod 11) * j).val : ℂ) / (11 : ℕ))).im =
        (chi11 j).re * Real.sin (2 * π * ((((n : ZMod 11) * j).val : ℝ) / 11)) := by
      have hrew : (2 * (π : ℂ) * I * (((n : ZMod 11) * j).val : ℂ) / ((11 : ℕ) : ℂ)) =
          ((2 * π * ((((n : ZMod 11) * j).val : ℝ) / 11) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [hrew, Complex.exp_mul_I, mul_add, Complex.add_im, ← ofReal_cos, ← ofReal_sin,
        ← ofReal_mul, ofReal_im, zero_add, ← mul_assoc, ← ofReal_mul, mul_I_im, ofReal_re]
    rw [hexp_im, harg_eq, Real.sin_sub_nat_mul_two_pi, ofReal_re]
  have hcongr : ∀ n : ℕ,
      2 * Real.sqrt 11 * ((chi11 n).re * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * (11 * u) / 11)) =
      (∑ j : ZMod 11, (chi11 j).re * (2 * (n : ℝ) * Real.sin (2 * π * ((j.val : ℝ) / 11) * (n : ℝ)) *
        Real.exp (-π * (n : ℝ) ^ 2 * u))) := by
    intro n
    have hfac : (∑ j : ZMod 11, (chi11 j).re * (2 * (n : ℝ) * Real.sin (2 * π * ((j.val : ℝ) / 11) * (n : ℝ)) *
        Real.exp (-π * (n : ℝ) ^ 2 * u))) =
        (2 * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * u)) *
        ∑ j : ZMod 11, (chi11 j).re * Real.sin (2 * π * ((j.val : ℝ) / 11) * (n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac, hgauss_sin n]
    have harg : -π * (n : ℝ) ^ 2 * (11 * u) / 11 = -π * (n : ℝ) ^ 2 * u := by ring
    rw [harg]; ring
  have hfinal := hsum_all.congr_fun hcongr
  rw [← hfinal.tsum_eq, tsum_mul_left, theta11]

private lemma theta11_functional_eq {t : ℝ} (ht : 0 < t) :
    theta11 (1 / t) = t ^ (3 / 2 : ℝ) * theta11 t := by
  have hx : 0 < 11 / t := div_pos (by norm_num) ht
  have hu : 0 < t / 11 := div_pos ht (by norm_num)
  have h1 := sum_chi11_oddKernel hx
  have h2 := sum_chi11_sinKernel hu
  have hfe : ∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) (11 / t) =
      (1 / (11 / t) ^ (3 / 2 : ℝ)) *
      ∑ j : ZMod 11, (chi11 j).re * sinKernel (ZMod.toAddCircle j) (t / 11) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [oddKernel_functional_equation (ZMod.toAddCircle j) (11 / t),
      show 1 / (11 / t) = t / 11 by field_simp]
    ring
  rw [show (11 / t) / 11 = 1 / t by field_simp] at h1
  rw [show 11 * (t / 11) = t by field_simp] at h2
  rw [h1, h2] at hfe
  have hpow : (11 / t) ^ (3 / 2 : ℝ) = (11 : ℝ) * Real.sqrt 11 / t ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 11) ht.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 11),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow] at hfe
  have hsq : Real.sqrt 11 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htpow : t ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  field_simp [hsq, htpow] at hfe
  linarith

private def Xi11 (y : ℝ) : ℂ :=
  (11 : ℂ) ^ (((1 / 2 : ℂ) + (y : ℂ) * I) / 2) *
    completedLFunction chi11 ((1 / 2 : ℂ) + (y : ℂ) * I)

private lemma Xi11_integrable_oddKernel (y : ℝ) (j : ZMod 11) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((((1 / 2 : ℂ) + (y : ℂ) * I) - 1) / 2) *
      (chi11 j * (oddKernel (ZMod.toAddCircle j) x : ℂ))) (Ioi 0) := by
  let s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
  have hm := (isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).hasMellin ((s + 1) / 2)
  have hi : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((s + 1) / 2 - 1) * (oddKernel (ZMod.toAddCircle j) x : ℂ)) (Ioi 0) :=
    hm.1
  refine IntegrableOn.congr_fun (hi.const_mul (chi11 j)) (fun x _ ↦ ?_) measurableSet_Ioi
  have hpow : (s + 1) / 2 - 1 = (s - 1) / 2 := by ring
  rw [hpow]; ring

private lemma Xi11_integrable_theta11 (y : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((((1 / 2 : ℂ) + (y : ℂ) * I) - 1) / 2) * (theta11 t : ℂ)) (Ioi 0) := by
  let s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
  have hsum_int0 : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) : ℂ)) (Ioi 0) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ ∑ j : ZMod 11,
        (x : ℂ) ^ ((s - 1) / 2) * (chi11 j * (oddKernel (ZMod.toAddCircle j) x : ℂ))) (Ioi 0) :=
      integrable_finsetSum Finset.univ fun j _ ↦ Xi11_integrable_oddKernel y j
    refine IntegrableOn.congr_fun h0 (fun x hx ↦ ?_) measurableSet_Ioi
    rw [← Finset.mul_sum, ← sum_chi11_oddKernel hx, ofReal_sum]
    refine congrArg ((x : ℂ) ^ ((s - 1) / 2) * ·) ?_
    refine Finset.sum_congr rfl fun j _ ↦ by rw [ofReal_mul, ← chi11_eq_re j]
  have hcomp11 := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ ↦ (x : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) : ℂ))
    0 (a := (11 : ℝ)) (by norm_num)).mpr (by rwa [mul_zero])
  have hne_c : (2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [cpow_def_of_ne_zero (by norm_num : (11 : ℂ) ≠ 0)]
    exact Complex.exp_ne_zero _
  refine IntegrableOn.congr_fun (hcomp11.const_mul ((2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2))⁻¹)
    (fun t ht ↦ ?_) measurableSet_Ioi
  change ((2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2))⁻¹ *
      (((11 * t : ℝ) : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 ((11 * t) / 11) : ℝ) : ℂ)) =
      (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ)
  have hdiv : (11 * t) / 11 = t := by ring
  rw [hdiv, ofReal_mul, ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 11) ht.out.le]
  have h211 : ((2 / 11 : ℝ) : ℂ) = (2 / 11 : ℂ) := by push_cast; rfl
  have h11c : ((11 : ℝ) : ℂ) = (11 : ℂ) := by norm_num
  rw [h211, h11c]
  calc ((2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2))⁻¹ *
        ((11 : ℂ) ^ ((s - 1) / 2) * (t : ℂ) ^ ((s - 1) / 2) * ((2 / 11 : ℂ) * (theta11 t : ℂ)))
      = (((2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2))⁻¹ * ((2 / 11 : ℂ) * (11 : ℂ) ^ ((s - 1) / 2))) *
        ((t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ)) := by ring
    _ = 1 * ((t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ)) := by rw [inv_mul_cancel₀ hne_c]
    _ = (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ) := one_mul _

private lemma Xi11_eq_mellin_theta11 (y : ℝ) :
    Xi11 y = (1 / (Real.sqrt 11 : ℂ)) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((((1 / 2 : ℂ) + (y : ℂ) * I) - 1) / 2) * (theta11 t : ℂ) ∧
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((((1 / 2 : ℂ) + (y : ℂ) * I) - 1) / 2) * (theta11 t : ℂ)) (Ioi 0) := by
  let s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
  have hcomp : completedLFunction chi11 s =
      (11 : ℂ) ^ (-s) * ∑ j : ZMod 11, chi11 j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s :=
    ZMod.completedLFunction_def_odd chi11_odd.to_fun s
  have hmel : ∀ j : ZMod 11,
      completedHurwitzZetaOdd (ZMod.toAddCircle j) s =
        (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s - 1) / 2) * (oddKernel (ZMod.toAddCircle j) x : ℂ) := by
    intro j
    rw [completedHurwitzZetaOdd, (isStrong_hurwitzOddFEPair (ZMod.toAddCircle j)).Λ_eq, mellin,
      div_eq_inv_mul, one_div]
    refine congrArg ((2 : ℂ)⁻¹ * ·) ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [hurwitzOddFEPair_f, Function.comp_apply, smul_eq_mul]
    exact congrArg (· * (oddKernel (ZMod.toAddCircle j) x : ℂ))
      (congrArg ((x : ℂ) ^ ·) (by ring))
  have hsum_int : ∑ j : ZMod 11, chi11 j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s =
      (1 / 2 : ℂ) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s - 1) / 2) *
        ((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) := by
    simp_rw [hmel, ← mul_assoc, mul_comm (chi11 _) (1 / 2 : ℂ), mul_assoc, ← Finset.mul_sum]
    refine congrArg ((1 / 2 : ℂ) * ·) ?_
    have hmove : ∑ j : ZMod 11, chi11 j * ∫ x in Ioi (0 : ℝ),
          (x : ℂ) ^ ((s - 1) / 2) * (oddKernel (ZMod.toAddCircle j) x : ℂ) =
        ∫ x in Ioi (0 : ℝ), ∑ j : ZMod 11,
          (x : ℂ) ^ ((s - 1) / 2) * (chi11 j * (oddKernel (ZMod.toAddCircle j) x : ℂ)) := by
      rw [integral_finsetSum Finset.univ (fun j _ ↦ Xi11_integrable_oddKernel y j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hmove]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← Finset.mul_sum, ← sum_chi11_oddKernel hx, ofReal_sum]
    refine congrArg ((x : ℂ) ^ ((s - 1) / 2) * ·) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ofReal_mul, ← chi11_eq_re j]
  have hsub_11 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) : ℂ) =
      2 * (11 : ℂ) ^ ((s - 1) / 2) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ) := by
    have hc := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ (x : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) : ℂ))
      0 (b := (11 : ℝ)) (by norm_num)
    rw [mul_zero] at hc
    have h1 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((s - 1) / 2) * (((2 / 11 : ℝ) * theta11 (x / 11) : ℝ) : ℂ) =
        (11 : ℝ) • ∫ t in Ioi (0 : ℝ), ((11 * t : ℝ) : ℂ) ^ ((s - 1) / 2) *
          (((2 / 11 : ℝ) * theta11 ((11 * t) / 11) : ℝ) : ℂ) := by
      rw [hc, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (by norm_num : (11 : ℝ) ≠ 0), one_smul]
    rw [h1, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hdiv : (11 * t) / 11 = t := by ring
    rw [hdiv, ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 11) ht.out.le]
    push_cast; ring
  have hXi_0 : Xi11 y = (1 / (Real.sqrt 11 : ℂ)) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ) := by
    dsimp only [Xi11]
    rw [show ((1 / 2 : ℂ) + (y : ℂ) * I) = s from rfl, hcomp, hsum_int, hsub_11]
    have h11ne : (11 : ℂ) ≠ 0 := by norm_num
    have hpow_comb : (11 : ℂ) ^ (s / 2) * ((11 : ℂ) ^ (-s) * ((1 / 2 : ℂ) * (2 * (11 : ℂ) ^ ((s - 1) / 2)))) =
        1 / (Real.sqrt 11 : ℂ) := by
      have hsq : (Real.sqrt 11 : ℂ) = (11 : ℂ) ^ (1 / 2 : ℂ) := by
        rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num : (0 : ℝ) ≤ 11)]; norm_num
      calc (11 : ℂ) ^ (s / 2) * ((11 : ℂ) ^ (-s) * ((1 / 2 : ℂ) * (2 * (11 : ℂ) ^ ((s - 1) / 2))))
          = ((11 : ℂ) ^ (s / 2) * (11 : ℂ) ^ (-s)) * (11 : ℂ) ^ ((s - 1) / 2) := by ring
        _ = (11 : ℂ) ^ (s / 2 + -s + (s - 1) / 2) := by
            rw [← cpow_add _ _ h11ne, ← cpow_add _ _ h11ne]
        _ = (11 : ℂ) ^ (-(1 / 2 : ℂ)) := congrArg ((11 : ℂ) ^ ·) (by ring)
        _ = 1 / (Real.sqrt 11 : ℂ) := by rw [cpow_neg, one_div, hsq, one_div, one_div]
    have hfactor : (11 : ℂ) ^ (s / 2) * ((11 : ℂ) ^ (-s) * ((1 / 2 : ℂ) * (2 * (11 : ℂ) ^ ((s - 1) / 2) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ)))) =
        ((11 : ℂ) ^ (s / 2) * ((11 : ℂ) ^ (-s) * ((1 / 2 : ℂ) * (2 * (11 : ℂ) ^ ((s - 1) / 2))))) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ) := by ring
    rw [hfactor, hpow_comb]
  exact ⟨hXi_0, Xi11_integrable_theta11 y⟩

private lemma Xi11_eq_real_integral (y : ℝ) :
    Xi11 y = (((2 / Real.sqrt 11) *
      ∫ t in Ioi (1 : ℝ), theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (y / 2 * Real.log t) : ℝ) : ℂ) := by
  let s : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
  obtain ⟨hXi_0, hint_t⟩ := Xi11_eq_mellin_theta11 y
  -- Now substitute t = exp v on Ioi 0 -> ℝ, split at 0 using evenness of exp(3v/4) * theta11(exp v),
  -- and substitute back t = exp v on Ioi 0 -> Ioi 1!
  let g (v : ℝ) : ℝ := Real.exp (3 * v / 4) * theta11 (Real.exp v)
  have hg_even : ∀ v : ℝ, g (-v) = g v := by
    intro v
    dsimp only [g]
    rw [Real.exp_neg, ← one_div, theta11_functional_eq (Real.exp_pos v),
      Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp, ← mul_assoc, ← Real.exp_add]
    exact congrArg (· * theta11 (Real.exp v)) (congrArg Real.exp (by ring))
  have hintegrand_v : ∀ v : ℝ,
      Real.exp v • (((Real.exp v : ℝ) : ℂ) ^ ((s - 1) / 2) * (theta11 (Real.exp v) : ℂ)) =
      (g v : ℂ) * Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) := by
    intro v
    rw [Complex.real_smul]
    have hpow : ((Real.exp v : ℝ) : ℂ) ^ ((s - 1) / 2) =
        Complex.exp (-(v / 4 : ℂ)) * Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
        ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp, ← Complex.exp_add]
      exact congrArg Complex.exp (by dsimp only [s]; push_cast; ring)
    have hexp_mul : Complex.exp (v : ℂ) * Complex.exp (-(v / 4 : ℂ)) =
        Complex.exp ((3 * v / 4 : ℝ) : ℂ) := by
      rw [← Complex.exp_add]
      exact congrArg Complex.exp (by push_cast; ring)
    rw [hpow, ofReal_exp]
    dsimp only [g]
    rw [Complex.ofReal_mul (Real.exp (3 * v / 4)) (theta11 (Real.exp v)), ofReal_exp]
    calc Complex.exp (v : ℂ) *
          (Complex.exp (-(v / 4 : ℂ)) * Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) * (theta11 (Real.exp v) : ℂ))
        = (Complex.exp (v : ℂ) * Complex.exp (-(v / 4 : ℂ))) * (theta11 (Real.exp v) : ℂ) *
            Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) := by ring
      _ = Complex.exp ((3 * v / 4 : ℝ) : ℂ) * (theta11 (Real.exp v) : ℂ) *
            Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) := by rw [hexp_mul]
  have hsub_exp : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ) =
      ∫ v : ℝ, (g v : ℂ) * Complex.exp (((y / 2 * v : ℝ) : ℂ) * I) := by
    rw [← integral_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ))]
    exact integral_congr_ae (ae_of_all _ hintegrand_v)
  have hint_v : Integrable (fun v : ℝ ↦ (g v : ℂ) * Complex.exp (((y / 2 * v : ℝ) : ℂ) * I)) :=
    ((integrable_comp_exp (fun t : ℝ ↦ (t : ℂ) ^ ((s - 1) / 2) * (theta11 t : ℂ))).mpr hint_t).congr
      (ae_of_all _ hintegrand_v)
  have hsplit_v : ∫ v : ℝ, (g v : ℂ) * Complex.exp ((y / 2 * v : ℝ) * I) =
      2 * ∫ v in Ioi (0 : ℝ), ((g v * Real.cos (y / 2 * v) : ℝ) : ℂ) := by
    have hcompl : (Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := by ext v; simp
    rw [← integral_add_compl measurableSet_Ioi hint_v, hcompl]
    have hneg_int : ∫ v in Set.Iic (0 : ℝ), (g v : ℂ) * Complex.exp ((y / 2 * v : ℝ) * I) =
        ∫ v in Ioi (0 : ℝ), (g v : ℂ) * Complex.exp ((-(y / 2 * v) : ℝ) * I) := by
      have h1 := integral_comp_neg_Ioi (0 : ℝ)
        (fun v : ℝ ↦ (g v : ℂ) * Complex.exp ((y / 2 * v : ℝ) * I))
      rw [neg_zero] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [hg_even v]
      exact congrArg ((g v : ℂ) * ·) (congrArg Complex.exp (by push_cast; ring))
    rw [hneg_int, ← integral_add hint_v.integrableOn]
    · rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [Complex.ofReal_mul (g v) (Real.cos (y / 2 * v)), ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos]
      ring
    · have hneg_int_able : IntegrableOn (fun v : ℝ ↦ (g v : ℂ) * Complex.exp ((-(y / 2 * v) : ℝ) * I)) (Ioi 0) := by
        have hcomp := (hint_v.comp_neg).integrableOn (s := Ioi 0)
        refine IntegrableOn.congr_fun hcomp (fun v _ ↦ ?_) measurableSet_Ioi
        rw [hg_even v]
        exact congrArg ((g v : ℂ) * ·) (congrArg Complex.exp (by push_cast; ring))
      exact hneg_int_able
  have hback_t : ∫ v in Ioi (0 : ℝ), ((g v * Real.cos (y / 2 * v) : ℝ) : ℂ) =
      ((∫ t in Ioi (1 : ℝ), theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (y / 2 * Real.log t) : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    refine congrArg Complex.ofReal ?_
    have hc := integral_comp_exp_Ioi
      (fun t : ℝ ↦ theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (y / 2 * Real.log t)) 0
    rw [Real.exp_zero] at hc
    rw [← hc]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [smul_eq_mul, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos v), Real.log_exp]
    dsimp only [g]
    have hmul : Real.exp v * Real.exp (v * -(1 / 4 : ℝ)) = Real.exp (3 * v / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (3 * v / 4) * theta11 (Real.exp v) * Real.cos (y / 2 * v)
        = (Real.exp v * Real.exp (v * -(1 / 4 : ℝ))) * theta11 (Real.exp v) * Real.cos (y / 2 * v) := by
          rw [hmul]
      _ = Real.exp v * (theta11 (Real.exp v) * Real.exp (v * -(1 / 4 : ℝ)) * Real.cos (y / 2 * v)) := by
          ring
  rw [hXi_0, hsub_exp, hsplit_v, hback_t, ofReal_mul, ofReal_div, ofReal_ofNat]
  ring

/-! ### Elementary exp bounds and theta11 bounds for t >= 1 -/

private lemma exp_neg_ge_poly3 {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := by
    intro t ht
    have hmono : MonotoneOn (fun u : ℝ ↦ (1 - u + u ^ 2 / 2) - Real.exp (-u)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      have hd : HasDerivAt (fun x : ℝ ↦ (1 - x + x ^ 2 / 2) - Real.exp (-x))
          (Real.exp (-u) - (1 - u)) u := by
        have ha : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + u) u := by
          have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
            ((hasDerivAt_pow 2 u).div_const 2)
          convert h using 1; norm_num
        have hb : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_id' u).neg.exp
        convert ha.fun_sub hb using 1; ring
      rw [hd.deriv]
      have hu0 : 0 < u := by rwa [interior_Ici] at hu
      exact h1 u hu0.le
    have h0 := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simpa using h0
  have hmono3 : MonotoneOn (fun u : ℝ ↦ Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6))
        ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id' u).neg.exp
      have hb : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := by
        have h := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_add
          ((hasDerivAt_pow 2 u).div_const 2)).fun_sub ((hasDerivAt_pow 3 u).div_const 6)
        convert h using 1; norm_num; ring
      convert ha.fun_sub hb using 1; ring
    rw [hd.deriv]
    have hu0 : 0 < u := by rwa [interior_Ici] at hu
    exact h2 u hu0.le
  have h0 := hmono3 (Set.mem_Ici.mpr le_rfl) hy hy
  dsimp only at h0
  have hval0 : Real.exp (-0) - (1 - 0 + 0 ^ 2 / 2 - 0 ^ 3 / 6) = 0 := by norm_num
  rw [hval0] at h0
  linarith

private lemma exp_ge_poly4 {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  linarith

private lemma exp_neg_ge_of_pow4 {y h L : ℝ} (hh : 0 ≤ h) (hy : y ≤ 4 * h)
    (hp : 0 ≤ 1 - h + h ^ 2 / 2 - h ^ 3 / 6)
    (hL : L ≤ (1 - h + h ^ 2 / 2 - h ^ 3 / 6) ^ 4) :
    L ≤ Real.exp (-y) := by
  have h1 : 1 - h + h ^ 2 / 2 - h ^ 3 / 6 ≤ Real.exp (-h) := exp_neg_ge_poly3 hh
  calc L ≤ (1 - h + h ^ 2 / 2 - h ^ 3 / 6) ^ 4 := hL
    _ ≤ (Real.exp (-h)) ^ 4 := pow_le_pow_left₀ hp h1 4
    _ = Real.exp (-(4 * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)

private lemma exp_neg_ge_of_pow8 {y h L : ℝ} (hh : 0 ≤ h) (hy : y ≤ 8 * h)
    (hp : 0 ≤ 1 - h + h ^ 2 / 2 - h ^ 3 / 6)
    (hL : L ≤ (1 - h + h ^ 2 / 2 - h ^ 3 / 6) ^ 8) :
    L ≤ Real.exp (-y) := by
  have h1 : 1 - h + h ^ 2 / 2 - h ^ 3 / 6 ≤ Real.exp (-h) := exp_neg_ge_poly3 hh
  calc L ≤ (1 - h + h ^ 2 / 2 - h ^ 3 / 6) ^ 8 := hL
    _ ≤ (Real.exp (-h)) ^ 8 := pow_le_pow_left₀ hp h1 8
    _ = Real.exp (-(8 * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)

private lemma exp_neg_le_of_pow4 {y h U : ℝ} (hh : 0 ≤ h) (hy : 4 * h ≤ y)
    (hU : 1 ≤ U * (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24) ^ 4) :
    Real.exp (-y) ≤ U := by
  have hpos : 0 < 1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24 := by positivity
  have hUpos : 0 < U := by
    by_contra hU0; push Not at hU0
    have : U * (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24) ^ 4 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hU0 (by positivity)
    linarith
  have h1 : (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24) ^ 4 ≤ Real.exp (4 * h) := by
    calc (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24) ^ 4
        ≤ (Real.exp h) ^ 4 := pow_le_pow_left₀ hpos.le (exp_ge_poly4 hh) 4
      _ = Real.exp (4 * h) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-(4 * h)) ≤ U := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hUpos]
    exact ((inv_le_iff_one_le_mul₀' hUpos).mpr hU).trans h1
  exact (Real.exp_le_exp.mpr (by linarith)).trans h2

private lemma c1_bounds : (31415 / 110000 : ℝ) < π / 11 ∧ π / 11 < (31416 / 110000 : ℝ) := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor <;> linarith

private lemma theta11_tail4_le {t : ℝ} (ht : 1 ≤ t) :
    ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) ≤
      Real.exp (-9 * (π / 11) * t) := by
  let c : ℝ := π / 11
  have hc_lo : (31415 / 110000 : ℝ) < c := c1_bounds.1
  have hc_pos : 0 < c := by linarith
  have hexp9 : 10 ≤ Real.exp (9 * c * t) := by
    have harg : (257 / 100 : ℝ) ≤ 9 * c * t := by nlinarith
    have h4 := exp_ge_poly4 (y := (257 / 100 : ℝ)) (by norm_num)
    have hmono := Real.exp_le_exp.mpr harg
    linarith [show (10 : ℝ) ≤ 1 + (257 / 100) + (257 / 100) ^ 2 / 2 + (257 / 100) ^ 3 / 6 +
      (257 / 100) ^ 4 / 24 by norm_num]
  have hexp7 : 5 ≤ Real.exp (7 * c * t) := by
    have harg : (199 / 100 : ℝ) ≤ 7 * c * t := by nlinarith
    have h4 := exp_ge_poly4 (y := (199 / 100 : ℝ)) (by norm_num)
    have hmono := Real.exp_le_exp.mpr harg
    linarith [show (5 : ℝ) ≤ 1 + (199 / 100) + (199 / 100) ^ 2 / 2 + (199 / 100) ^ 3 / 6 +
      (199 / 100) ^ 4 / 24 by norm_num]
  have hr_le : 2 * Real.exp (-(9 * c * t)) ≤ (1 / 5 : ℝ) := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (9 * c * t))⁻¹ ≤ (1 / 10 : ℝ) := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact hexp9
    linarith
  have hterm_le : ∀ m : ℕ,
      ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) ≤
      (4 * Real.exp (-16 * c * t)) * ((1 / 5 : ℝ) ^ m) := by
    intro m
    have hpow2 : (m + 4 : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ k ih =>
        push_cast
        have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ]; linarith
    have hsq : (16 : ℝ) + 9 * (m : ℝ) ≤ ((m + 4 : ℕ) : ℝ) ^ 2 := by
      have hsqN : 16 + 9 * m ≤ (m + 4) ^ 2 := by
        cases m with
        | zero => norm_num
        | succ k => nlinarith
      exact_mod_cast hsqN
    have hexp_le : Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) ≤
        Real.exp (-16 * c * t) * (Real.exp (-(9 * c * t))) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : -π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11 = -(((m + 4 : ℕ) : ℝ) ^ 2) * (c * t) := by
        dsimp only [c]; ring
      rw [this]
      nlinarith [mul_pos hc_pos (by linarith : (0 : ℝ) < t)]
    calc ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11)
        ≤ (4 * (2 : ℝ) ^ m) * (Real.exp (-16 * c * t) * (Real.exp (-(9 * c * t))) ^ m) := by
          gcongr
          exact_mod_cast hpow2
      _ = (4 * Real.exp (-16 * c * t)) * (2 * Real.exp (-(9 * c * t))) ^ m := by
          rw [mul_pow]; ring
      _ ≤ (4 * Real.exp (-16 * c * t)) * (1 / 5 : ℝ) ^ m := by
          gcongr
  have hsum_lhs : Summable fun m : ℕ ↦ ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) :=
    ((summable_nat_mul_exp_sq (c := π * t / 11) (by positivity)).comp_injective
      (show Function.Injective (fun m : ℕ ↦ m + 4) from fun a b h ↦ by dsimp only at h; omega)).congr fun m ↦ by
        dsimp only [Function.comp_apply]; congr 2; ring
  have hsum_rhs : Summable fun m : ℕ ↦ (4 * Real.exp (-16 * c * t)) * (1 / 5 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11)
      ≤ ∑' m : ℕ, (4 * Real.exp (-16 * c * t)) * (1 / 5 : ℝ) ^ m :=
        hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = 4 * Real.exp (-16 * c * t) * (1 - 1 / 5 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 5 * Real.exp (-7 * c * t) * Real.exp (-9 * c * t) := by
        rw [mul_assoc 5, ← Real.exp_add]
        have h16 : -7 * c * t + -9 * c * t = -16 * c * t := by ring
        rw [h16]; ring
    _ ≤ 1 * Real.exp (-9 * c * t) := by
        have h5 : 5 * Real.exp (-7 * c * t) ≤ 1 := by
          rw [show -7 * c * t = -(7 * c * t) by ring, Real.exp_neg]
          have hinv : (Real.exp (7 * c * t))⁻¹ ≤ (1 / 5 : ℝ) := by
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact hexp7
          linarith
        gcongr
    _ = Real.exp (-9 * c * t) := one_mul _

private lemma theta11_bounds_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    0 < Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) ∧
    Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) ≤ theta11 t ∧
    theta11 t ≤ Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) + 4 * Real.exp (-9 * (π / 11) * t) ∧
    theta11 t ≤ Real.exp (-(π / 11) * t) := by
  let c : ℝ := π / 11
  have hc_lo : (31415 / 110000 : ℝ) < c := c1_bounds.1
  have hsum := summable_theta11 (by linarith : 0 < t)
  have hsplit := hsum.sum_add_tsum_nat_add 4
  have hhead : ∑ n ∈ Finset.range 4, (chi11 n).re * (n : ℝ) * Real.exp (-π * (n : ℝ) ^ 2 * t / 11) =
      Real.exp (-c * t) - 2 * Real.exp (-4 * c * t) + 3 * Real.exp (-9 * c * t) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, chi11_apply, intCast_re,
      chi11Z_apply_nat, Nat.mod]
    dsimp only [c]
    norm_num
    ring_nf
  have htail_abs : |∑' m : ℕ, (chi11 (m + 4 : ℕ)).re * ((m + 4 : ℕ) : ℝ) *
      Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11)| ≤ Real.exp (-9 * c * t) := by
    have hsum_abs : Summable fun m : ℕ ↦ ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) :=
      ((summable_nat_mul_exp_sq (c := π * t / 11) (by positivity)).comp_injective
        (show Function.Injective (fun m : ℕ ↦ m + 4) from fun a b h ↦ by dsimp only at h; omega)).congr fun m ↦ by
          dsimp only [Function.comp_apply]; congr 2; ring
    have hsum_shift : Summable fun m : ℕ ↦ (chi11 (m + 4 : ℕ)).re * ((m + 4 : ℕ) : ℝ) *
        Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) :=
      hsum.comp_injective (show Function.Injective (fun m : ℕ ↦ m + 4) from fun a b h ↦ by dsimp only at h; omega)
    have hnorm := norm_tsum_le_tsum_norm hsum_shift.norm
    have hnorm_le : (∑' m : ℕ, ‖(chi11 (m + 4 : ℕ)).re * ((m + 4 : ℕ) : ℝ) *
        Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11)‖) ≤
        ∑' m : ℕ, ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) := by
      refine Summable.tsum_le_tsum (fun m ↦ ?_) hsum_shift.norm hsum_abs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (Real.exp_pos _).le]
      calc |(chi11 (m + 4 : ℕ)).re| * ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11)
          ≤ 1 * ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) := by
            gcongr; exact abs_chi11_re_le_one _
        _ = ((m + 4 : ℕ) : ℝ) * Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) := by ring
    exact (hnorm.trans hnorm_le).trans (theta11_tail4_le ht)
  have htheta_eq : theta11 t =
      Real.exp (-c * t) - 2 * Real.exp (-4 * c * t) + 3 * Real.exp (-9 * c * t) +
      ∑' m : ℕ, (chi11 (m + 4 : ℕ)).re * ((m + 4 : ℕ) : ℝ) *
        Real.exp (-π * ((m + 4 : ℕ) : ℝ) ^ 2 * t / 11) := by
    rw [theta11, ← hsplit, hhead]
  have hpos_diff : 0 < Real.exp (-c * t) - 2 * Real.exp (-4 * c * t) := by
    have hexp3 : 2 < Real.exp (3 * c * t) := by
      have harg : (85 / 100 : ℝ) ≤ 3 * c * t := by nlinarith
      have h4 := exp_ge_poly4 (y := (85 / 100 : ℝ)) (by norm_num)
      have hmono := Real.exp_le_exp.mpr harg
      linarith [show (2 : ℝ) < 1 + (85 / 100) + (85 / 100) ^ 2 / 2 + (85 / 100) ^ 3 / 6 +
        (85 / 100) ^ 4 / 24 by norm_num]
    have hmul : 2 * Real.exp (-4 * c * t) < Real.exp (3 * c * t) * Real.exp (-4 * c * t) :=
      mul_lt_mul_of_pos_right hexp3 (Real.exp_pos _)
    rw [← Real.exp_add, show 3 * c * t + -4 * c * t = -c * t by ring] at hmul
    linarith
  have h4le2 : 4 * Real.exp (-9 * c * t) ≤ 2 * Real.exp (-4 * c * t) := by
    have hexp5 : 2 ≤ Real.exp (5 * c * t) := by
      have harg : (14 / 10 : ℝ) ≤ 5 * c * t := by nlinarith
      have h1 := Real.add_one_le_exp (14 / 10 : ℝ)
      have hmono := Real.exp_le_exp.mpr harg
      linarith
    have hmul : 2 * Real.exp (-9 * c * t) ≤ Real.exp (5 * c * t) * Real.exp (-9 * c * t) :=
      mul_le_mul_of_nonneg_right hexp5 (Real.exp_pos _).le
    rw [← Real.exp_add, show 5 * c * t + -9 * c * t = -4 * c * t by ring] at hmul
    linarith
  have habs := abs_le.mp htail_abs
  have hexp9_nn : 0 ≤ Real.exp (-9 * c * t) := (Real.exp_pos _).le
  refine ⟨hpos_diff, by linarith, by linarith, by linarith⟩

private lemma integral_exp_Ioo {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ t in Ioo a b, Real.exp (-c * t) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ ↦ -Real.exp (-c * t) / c) (Real.exp (-c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := (h1.exp.neg).div_const c
    convert h2 using 1
    field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-c * t)).intervalIntegrable a b)]
  ring

private lemma integral_exp_Ioi {c a : ℝ} (hc : 0 < c) :
    ∫ t in Ioi a, Real.exp (-c * t) = Real.exp (-c * a) / c := by
  rw [integral_exp_mul_Ioi (by linarith : -c < 0) a]
  ring

private lemma rpow_neg_quarter_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (h : 1 ≤ C ^ 4 * a) :
    a ^ (-(1 / 4 : ℝ)) ≤ C := by
  have hCpos : 0 < C := lt_of_le_of_ne hC (fun h0 ↦ by rw [← h0] at h; norm_num at h)
  have hpow4 : (a ^ (-(1 / 4 : ℝ))) ^ 4 ≤ C ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one, inv_le_comm₀ ha (pow_pos hCpos 4), inv_le_iff_one_le_mul₀ (pow_pos hCpos 4)]
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hC hpow4

private lemma le_rpow_neg_quarter {b c : ℝ} (hb : 0 < b) (_hc : 0 ≤ c) (h : c ^ 4 * b ≤ 1) :
    c ≤ b ^ (-(1 / 4 : ℝ)) := by
  have hpow4 : c ^ 4 ≤ (b ^ (-(1 / 4 : ℝ))) ^ 4 := by
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
    rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ hb]
    exact h
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Real.rpow_nonneg hb.le _) hpow4

private lemma xi11_exp_lo_bounds :
    (601 / 1000 : ℝ) ≤ Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 2) ∧
    (253 / 500 : ℝ) ≤ Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 3) ∧
    (101 / 250 : ℝ) ≤ Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 4) ∧
    (299 / 1000 : ℝ) ≤ Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 5) ∧
    (23 / 200 : ℝ) ≤ Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 7) ∧
    (159 / 500 : ℝ) ≤ Real.exp (-4 * (π / 11) * 1) ∧
    (16 / 125 : ℝ) ≤ Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) ∧
    (9 / 1000 : ℝ) ≤ Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) := by
  have hc_hi : π / 11 < (31416 / 110000 : ℝ) := c1_bounds.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 2 = -((π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_ge_of_pow4 (h := 127 / 1000) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 3 = -((π / 11) * (4 / 3 : ℝ) ^ 3) by ring]
    exact exp_neg_ge_of_pow4 (h := 17 / 100) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 4 = -((π / 11) * (4 / 3 : ℝ) ^ 4) by ring]
    exact exp_neg_ge_of_pow4 (h := 113 / 500) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 5 = -((π / 11) * (4 / 3 : ℝ) ^ 5) by ring]
    exact exp_neg_ge_of_pow4 (h := 301 / 1000) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 7 = -((π / 11) * (4 / 3 : ℝ) ^ 7) by ring]
    exact exp_neg_ge_of_pow4 (h := 107 / 200) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -4 * (π / 11) * 1 = -(4 * (π / 11)) by ring]
    exact exp_neg_ge_of_pow4 (h := 143 / 500) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 2 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_ge_of_pow4 (h := 127 / 250) (by norm_num) (by linarith) (by norm_num) (by norm_num)
  · rw [show -9 * (π / 11) * (4 / 3 : ℝ) ^ 2 = -(9 * (π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_ge_of_pow8 (h := 143 / 250) (by norm_num) (by linarith) (by norm_num) (by norm_num)

private lemma xi11_exp_hi_bounds1 :
    Real.exp (-(π / 11) * 1) ≤ (753 / 1000 : ℝ) ∧
    Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 2) ≤ (121 / 200 : ℝ) ∧
    Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 5) ≤ (151 / 500 : ℝ) ∧
    Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 7) ≤ (119 / 1000 : ℝ) ∧
    Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 8) ≤ (29 / 500 : ℝ) ∧
    Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 9) ≤ (23 / 1000 : ℝ) := by
  have hc_lo : (31415 / 110000 : ℝ) < π / 11 := c1_bounds.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -(π / 11) * 1 = -(π / 11) by ring]
    exact exp_neg_le_of_pow4 (h := 71 / 1000) (by norm_num) (by linarith) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 2 = -((π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_le_of_pow4 (h := 63 / 500) (by norm_num) (by linarith) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 5 = -((π / 11) * (4 / 3 : ℝ) ^ 5) by ring]
    exact exp_neg_le_of_pow4 (h := 3 / 10) (by norm_num) (by linarith) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 7 = -((π / 11) * (4 / 3 : ℝ) ^ 7) by ring]
    exact exp_neg_le_of_pow4 (h := 267 / 500) (by norm_num) (by linarith) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 8 = -((π / 11) * (4 / 3 : ℝ) ^ 8) by ring]
    exact exp_neg_le_of_pow4 (h := 713 / 1000) (by norm_num) (by linarith) (by norm_num)
  · rw [show -(π / 11) * (4 / 3 : ℝ) ^ 9 = -((π / 11) * (4 / 3 : ℝ) ^ 9) by ring]
    exact exp_neg_le_of_pow4 (h := 19 / 20) (by norm_num) (by linarith) (by norm_num)

private lemma xi11_exp_hi_bounds2 :
    Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) ≤ (33 / 250 : ℝ) ∧
    Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 3) ≤ (17 / 250 : ℝ) ∧
    Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 4) ≤ (7 / 250 : ℝ) ∧
    Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5) ≤ (9 / 1000 : ℝ) ∧
    Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7) ≤ (1 / 1000 : ℝ) ∧
    Real.exp (-9 * (π / 11) * 1) ≤ (77 / 1000 : ℝ) ∧
    Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) ≤ (11 / 1000 : ℝ) := by
  have hc_lo : (31415 / 110000 : ℝ) < π / 11 := c1_bounds.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 2 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_le_of_pow4 (h := 507 / 1000) (by norm_num) (by linarith) (by norm_num)
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 3 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 3) by ring]
    exact exp_neg_le_of_pow4 (h := 169 / 250) (by norm_num) (by linarith) (by norm_num)
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 4 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 4) by ring]
    exact exp_neg_le_of_pow4 (h := 451 / 500) (by norm_num) (by linarith) (by norm_num)
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 5 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 5) by ring]
    exact exp_neg_le_of_pow4 (h := 1203 / 1000) (by norm_num) (by linarith) (by norm_num)
  · rw [show -4 * (π / 11) * (4 / 3 : ℝ) ^ 7 = -(4 * (π / 11) * (4 / 3 : ℝ) ^ 7) by ring]
    exact exp_neg_le_of_pow4 (h := 2139 / 1000) (by norm_num) (by linarith) (by norm_num)
  · rw [show -9 * (π / 11) * 1 = -(9 * (π / 11)) by ring]
    exact exp_neg_le_of_pow4 (h := 321 / 500) (by norm_num) (by linarith) (by norm_num)
  · rw [show -9 * (π / 11) * (4 / 3 : ℝ) ^ 2 = -(9 * (π / 11) * (4 / 3 : ℝ) ^ 2) by ring]
    exact exp_neg_le_of_pow4 (h := 571 / 500) (by norm_num) (by linarith) (by norm_num)

private lemma theta11_integrableOn_cos (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦ theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)) (Ioi 1) := by
  let c : ℝ := π / 11
  have hc_pos : 0 < c := div_pos Real.pi_pos (by norm_num)
  have hcont : ContinuousOn theta11 (Ioi 0) := by
    have hsum_eq : EqOn theta11 (fun t ↦ (11 / 2 : ℝ) *
        ∑ j : ZMod 11, (chi11 j).re * oddKernel (ZMod.toAddCircle j) (11 * t)) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      have h := sum_chi11_oddKernel (x := 11 * t) (by positivity)
      rw [show (11 * t) / 11 = t by ring] at h
      linarith
    refine ContinuousOn.congr ?_ hsum_eq
    have hfin_cont : ∀ s : Finset (ZMod 11),
        ContinuousOn (fun t ↦ ∑ j ∈ s, (chi11 j).re * oddKernel (ZMod.toAddCircle j) (11 * t)) (Ioi 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        refine (continuousOn_const.mul ?_).add ih
        exact (continuousOn_oddKernel (ZMod.toAddCircle a)).comp
          (continuous_const.mul continuous_id).continuousOn (fun t ht ↦ by
            have ht0 : 0 < t := ht; show 0 < 11 * t; positivity)
    exact continuousOn_const.mul (hfin_cont Finset.univ)
  have hF_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)) (volume.restrict (Ioi 1)) := by
    have hFc : ContinuousOn (fun t : ℝ ↦ theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)) (Ioi 1) := by
      refine ((hcont.mono (fun t ht ↦ show 0 < t from zero_lt_one.trans ht)).mul ?_).mul ?_
      · exact continuousOn_id.rpow_const fun t ht ↦ Or.inl (zero_lt_one.trans ht).ne'
      · exact Real.continuous_cos.comp_continuousOn
          (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans ht).ne'))
    exact hFc.aestronglyMeasurable measurableSet_Ioi
  refine (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 1).mono' hF_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t := ht.out.le
  have htb := theta11_bounds_of_one_le ht1
  have hth_nn : 0 ≤ theta11 t := le_trans htb.1.le htb.2.1
  have htpow : t ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hth_nn,
    abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _)]
  calc theta11 t * t ^ (-(1 / 4 : ℝ)) * |Real.cos (ω * Real.log t)|
      ≤ Real.exp (-c * t) * 1 * 1 := by
        have h1 : theta11 t * t ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-c * t) * 1 :=
          mul_le_mul htb.2.2.2 htpow (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Real.exp_pos _).le
        exact mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    _ = Real.exp (-c * t) := by ring

private lemma xi11_int_pos_reg {ω a b u C : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hu : 0 < u) (_hC : 0 ≤ C)
    (hcos : ∀ t ∈ Ioo a b, Real.cos (ω * Real.log t) ≤ u) (hpowC : a ^ (-(1 / 4 : ℝ)) ≤ C) :
    ∫ t in Ioo a b, theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t) ≤ u * C *
      ((Real.exp (-(π / 11) * a) - Real.exp (-(π / 11) * b)) / (π / 11) -
       2 * ((Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11))) +
       4 * ((Real.exp (-9 * (π / 11) * a) - Real.exp (-9 * (π / 11) * b)) / (9 * (π / 11)))) := by
  have hc_pos : 0 < π / 11 := div_pos Real.pi_pos (by norm_num)
  have hRHS_eq : u * C *
      ((Real.exp (-(π / 11) * a) - Real.exp (-(π / 11) * b)) / (π / 11) -
       2 * ((Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11))) +
       4 * ((Real.exp (-9 * (π / 11) * a) - Real.exp (-9 * (π / 11) * b)) / (9 * (π / 11)))) =
      ∫ t in Ioo a b, (u * C) *
        (Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) + 4 * Real.exp (-9 * (π / 11) * t)) := by
    have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(π / 11) * t)) (Ioo a b) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi4 : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-4 * (π / 11) * t)) (Ioo a b) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi9 : IntegrableOn (fun t : ℝ ↦ 4 * Real.exp (-9 * (π / 11) * t)) (Ioo a b) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h14 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t)) (Ioo a b) :=
      hi1.sub hi4
    have he4 : ∫ t in Ioo a b, Real.exp (-4 * (π / 11) * t) =
        (Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11)) := by
      simpa [neg_mul] using integral_exp_Ioo (c := 4 * (π / 11)) (by positivity) hab
    have he9 : ∫ t in Ioo a b, Real.exp (-9 * (π / 11) * t) =
        (Real.exp (-9 * (π / 11) * a) - Real.exp (-9 * (π / 11) * b)) / (9 * (π / 11)) := by
      simpa [neg_mul] using integral_exp_Ioo (c := 9 * (π / 11)) (by positivity) hab
    rw [integral_const_mul, integral_add h14 hi9, integral_sub hi1 hi4,
      integral_const_mul, integral_const_mul, integral_exp_Ioo hc_pos hab, he4, he9]
  rw [hRHS_eq]
  refine setIntegral_mono_on ((theta11_integrableOn_cos ω).mono_set (fun t ht ↦ lt_of_le_of_lt ha ht.1))
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun t ht ↦ ?_
  have ht1 : 1 ≤ t := ha.trans ht.1.le
  have htb := theta11_bounds_of_one_le ht1
  have hth_nn : 0 ≤ theta11 t := le_trans htb.1.le htb.2.1
  have htpow : t ^ (-(1 / 4 : ℝ)) ≤ C :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) ht.1.le (by norm_num)).trans hpowC
  calc theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)
      ≤ theta11 t * t ^ (-(1 / 4 : ℝ)) * u :=
        mul_le_mul_of_nonneg_left (hcos t ht)
          (mul_nonneg hth_nn (Real.rpow_nonneg (by linarith) _))
    _ = u * (theta11 t * t ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ u * ((Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) + 4 * Real.exp (-9 * (π / 11) * t)) * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul htb.2.2.1 htpow
          (Real.rpow_nonneg (by linarith) _) (le_trans hth_nn htb.2.2.1)) hu.le
    _ = (u * C) * (Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t) + 4 * Real.exp (-9 * (π / 11) * t)) := by
        ring

private lemma xi11_int_neg_reg {ω a b u C : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hu : 0 < u) (hC : 0 ≤ C)
    (hcos : ∀ t ∈ Ioo a b, Real.cos (ω * Real.log t) ≤ -u) (hpowC : C ≤ b ^ (-(1 / 4 : ℝ))) :
    ∫ t in Ioo a b, theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t) ≤ (-u) * C *
      ((Real.exp (-(π / 11) * a) - Real.exp (-(π / 11) * b)) / (π / 11) -
       2 * ((Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11)))) := by
  have hc_pos : 0 < π / 11 := div_pos Real.pi_pos (by norm_num)
  have hRHS_eq : (-u) * C *
      ((Real.exp (-(π / 11) * a) - Real.exp (-(π / 11) * b)) / (π / 11) -
       2 * ((Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11)))) =
      ∫ t in Ioo a b, ((-u) * C) * (Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t)) := by
    have hi1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(π / 11) * t)) (Ioo a b) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi4 : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-4 * (π / 11) * t)) (Ioo a b) :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have he4 : ∫ t in Ioo a b, Real.exp (-4 * (π / 11) * t) =
        (Real.exp (-4 * (π / 11) * a) - Real.exp (-4 * (π / 11) * b)) / (4 * (π / 11)) := by
      simpa [neg_mul] using integral_exp_Ioo (c := 4 * (π / 11)) (by positivity) hab
    rw [integral_const_mul, integral_sub hi1 hi4, integral_const_mul,
      integral_exp_Ioo hc_pos hab, he4]
  rw [hRHS_eq]
  refine setIntegral_mono_on ((theta11_integrableOn_cos ω).mono_set (fun t ht ↦ lt_of_le_of_lt ha ht.1))
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun t ht ↦ ?_
  have ht1 : 1 ≤ t := ha.trans ht.1.le
  have htb := theta11_bounds_of_one_le ht1
  have hth_nn : 0 ≤ theta11 t := le_trans htb.1.le htb.2.1
  have htpow : C ≤ t ^ (-(1 / 4 : ℝ)) :=
    hpowC.trans (Real.rpow_le_rpow_of_nonpos (by linarith) ht.2.le (by norm_num))
  calc theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)
      ≤ theta11 t * t ^ (-(1 / 4 : ℝ)) * (-u) :=
        mul_le_mul_of_nonneg_left (hcos t ht)
          (mul_nonneg hth_nn (Real.rpow_nonneg (by linarith) _))
    _ = -(u * (theta11 t * t ^ (-(1 / 4 : ℝ)))) := by ring
    _ ≤ -(u * ((Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t)) * C)) := by
        refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hu.le)
        exact mul_le_mul htb.2.1 htpow hC hth_nn
    _ = ((-u) * C) * (Real.exp (-(π / 11) * t) - 2 * Real.exp (-4 * (π / 11) * t)) := by ring

private lemma xi11_int_nonpos_reg {ω a b : ℝ} (ha : 1 ≤ a)
    (hcos : ∀ t ∈ Ioo a b, Real.cos (ω * Real.log t) ≤ 0) :
    ∫ t in Ioo a b, theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t) ≤ 0 := by
  refine setIntegral_nonpos measurableSet_Ioo fun t ht ↦ ?_
  have htb := theta11_bounds_of_one_le (ha.trans ht.1.le)
  have hth_nn : 0 ≤ theta11 t := le_trans htb.1.le htb.2.1
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hth_nn (Real.rpow_nonneg (by linarith [ht.1]) _)) (hcos t ht)

private lemma xi11_int_tail_reg {ω a C : ℝ} (ha : 1 ≤ a) (_hC : 0 ≤ C) (hpowC : a ^ (-(1 / 4 : ℝ)) ≤ C) :
    ∫ t in Ioi a, theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t) ≤
      C * (Real.exp (-(π / 11) * a) / (π / 11)) := by
  have hc_pos : 0 < π / 11 := div_pos Real.pi_pos (by norm_num)
  have hRHS : C * (Real.exp (-(π / 11) * a) / (π / 11)) = ∫ t in Ioi a, C * Real.exp (-(π / 11) * t) := by
    rw [integral_const_mul, integral_exp_Ioi hc_pos]
  rw [hRHS]
  refine setIntegral_mono_on ((theta11_integrableOn_cos ω).mono_set (Ioi_subset_Ioi ha))
    ((integrableOn_exp_mul_Ioi (by linarith : -(π / 11) < 0) a).const_mul C) measurableSet_Ioi fun t ht ↦ ?_
  have htb := theta11_bounds_of_one_le (ha.trans ht.out.le)
  have hth_nn : 0 ≤ theta11 t := le_trans htb.1.le htb.2.1
  have htpow : t ^ (-(1 / 4 : ℝ)) ≤ C :=
    (Real.rpow_le_rpow_of_nonpos (by linarith) ht.out.le (by norm_num)).trans hpowC
  calc theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)
      ≤ theta11 t * t ^ (-(1 / 4 : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _)
          (mul_nonneg hth_nn (Real.rpow_nonneg (by linarith [ht.out]) _))
    _ = theta11 t * t ^ (-(1 / 4 : ℝ)) := mul_one _
    _ ≤ Real.exp (-(π / 11) * t) * C :=
        mul_le_mul htb.2.2.2 htpow (Real.rpow_nonneg (by linarith [ht.out]) _) (Real.exp_pos _).le
    _ = C * Real.exp (-(π / 11) * t) := mul_comm _ _

private lemma xi11_num_sum_neg :
    (((753 / 1000 - 601 / 1000) / (31415 / 110000) -
     (159 / 500 - 33 / 250) / (2 * (31416 / 110000)) +
     4 * (77 / 1000 - 9 / 1000) / (9 * (31415 / 110000))) +
    (1 / 2 : ℝ) * (87 / 100) *
    ((121 / 200 - 253 / 500) / (31415 / 110000) -
     (16 / 125 - 17 / 250) / (2 * (31416 / 110000)) +
     4 * (11 / 1000) / (9 * (31415 / 110000))) +
    (-(1 / 2 : ℝ)) * (69 / 100) *
    ((101 / 250 - 151 / 500) / (31416 / 110000) -
     (7 / 250) / (2 * (31415 / 110000))) +
    (-(86 / 100 : ℝ)) * (3 / 5) *
    ((299 / 1000 - 119 / 1000) / (31416 / 110000) -
     (9 / 1000) / (2 * (31415 / 110000))) +
    (-(1 / 2 : ℝ)) * (14 / 25) *
    ((23 / 200 - 29 / 500) / (31416 / 110000) -
     (1 / 1000) / (2 * (31415 / 110000))) +
    (53 / 100 : ℝ) * ((23 / 1000) / (31415 / 110000))) < 0 := by norm_num

private lemma Xi11_neg_at_y0 :
    (Xi11 (π / (3 * Real.log (4 / 3)))).re < 0 := by
  let r : ℝ := 4 / 3
  have hr_gt1 : 1 < r := by dsimp [r]; norm_num
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
  let y0 : ℝ := π / (3 * Real.log r)
  let ω : ℝ := y0 / 2
  have hω : ω = π / (6 * Real.log r) := by dsimp only [ω, y0]; ring
  rw [Xi11_eq_real_integral y0, ofReal_re]
  refine mul_neg_of_pos_of_neg (div_pos two_pos (Real.sqrt_pos.mpr (by norm_num))) ?_
  have hc_pos : 0 < π / 11 := div_pos Real.pi_pos (by norm_num)
  have hc_lo : (31415 / 110000 : ℝ) < π / 11 := c1_bounds.1
  have hc_hi : π / 11 < (31416 / 110000 : ℝ) := c1_bounds.2
  let F (t : ℝ) : ℝ := theta11 t * t ^ (-(1 / 4 : ℝ)) * Real.cos (ω * Real.log t)
  have hF_int : IntegrableOn F (Ioi 1) := theta11_integrableOn_cos ω
  have hsplit_Ioi : ∀ a b : ℝ, 1 ≤ a → a < b →
      ∫ t in Ioi a, F t = (∫ t in Ioo a b, F t) + ∫ t in Ioi b, F t := by
    intro a b ha hab
    have hi : IntegrableOn F (Ioi a) := hF_int.mono_set (Ioi_subset_Ioi ha)
    have hIoo : ∫ t in Ioo a b, F t = ∫ t in Ioc a b, F t :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    rw [hIoo, ← setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hab.le)),
      Ioc_union_Ioi_eq_Ioi hab.le]
  have hω_pow : ∀ k : ℕ, ω * Real.log (r ^ k) = (k : ℝ) * π / 6 := by
    intro k
    rw [hω, Real.log_pow]
    field_simp [hlogr_pos.ne']
  have hrp : ∀ k : ℕ, 1 ≤ r ^ k := fun k ↦ one_le_pow₀ hr_gt1.le
  have hrlt : ∀ {j k : ℕ}, j < k → r ^ j < r ^ k := fun h ↦ pow_lt_pow_right₀ hr_gt1 h
  have hsplit_all : ∫ t in Ioi (1 : ℝ), F t =
      (∫ t in Ioo 1 (r ^ 2), F t) + (∫ t in Ioo (r ^ 2) (r ^ 3), F t) +
      (∫ t in Ioo (r ^ 3) (r ^ 4), F t) + (∫ t in Ioo (r ^ 4) (r ^ 5), F t) +
      (∫ t in Ioo (r ^ 5) (r ^ 7), F t) + (∫ t in Ioo (r ^ 7) (r ^ 8), F t) +
      (∫ t in Ioo (r ^ 8) (r ^ 9), F t) + (∫ t in Ioi (r ^ 9), F t) := by
    rw [hsplit_Ioi 1 (r ^ 2) le_rfl (by simpa using hrlt (by decide : 0 < 2)),
      hsplit_Ioi (r ^ 2) (r ^ 3) (hrp 2) (hrlt (by decide)),
      hsplit_Ioi (r ^ 3) (r ^ 4) (hrp 3) (hrlt (by decide)),
      hsplit_Ioi (r ^ 4) (r ^ 5) (hrp 4) (hrlt (by decide)),
      hsplit_Ioi (r ^ 5) (r ^ 7) (hrp 5) (hrlt (by decide)),
      hsplit_Ioi (r ^ 7) (r ^ 8) (hrp 7) (hrlt (by decide)),
      hsplit_Ioi (r ^ 8) (r ^ 9) (hrp 8) (hrlt (by decide))]
    ring
  have hω_mono : ∀ {a b t : ℝ}, 0 < a → a < t → t < b → ω * Real.log a < ω * Real.log t ∧ ω * Real.log t < ω * Real.log b := by
    intro a b t ha hat htb
    have hω_pos : 0 < ω := by rw [hω]; positivity
    exact ⟨mul_lt_mul_of_pos_left (Real.log_lt_log ha hat) hω_pos,
      mul_lt_mul_of_pos_left (Real.log_lt_log (ha.trans hat) htb) hω_pos⟩
  have hcos_p2 : ∀ t ∈ Ioo (r ^ 2) (r ^ 3), Real.cos (ω * Real.log t) ≤ 1 / 2 := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 2, hω_pow 3] at h1
    have hle := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : π / 3 ∈ Icc 0 π)
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : ω * Real.log t ∈ Icc 0 π)
      (by linarith)
    simpa [Real.cos_pi_div_three] using hle
  have hcos_34 : ∀ t ∈ Ioo (r ^ 3) (r ^ 4), Real.cos (ω * Real.log t) ≤ 0 := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 3, hω_pow 4] at h1
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos_n1 : ∀ t ∈ Ioo (r ^ 4) (r ^ 5), Real.cos (ω * Real.log t) ≤ -(1 / 2 : ℝ) := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 4, hω_pow 5] at h1
    have hle := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 2 * π / 3 ∈ Icc 0 π)
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : ω * Real.log t ∈ Icc 0 π)
      (by linarith)
    have hval : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rwa [hval] at hle
  have hcos_n2 : ∀ t ∈ Ioo (r ^ 5) (r ^ 7), Real.cos (ω * Real.log t) ≤ -(86 / 100 : ℝ) := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 5, hω_pow 7] at h1
    have hsq3 : (86 / 100 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have : (86 / 50 : ℝ) ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hval5 : Real.cos (5 * π / 6) = -(Real.sqrt 3 / 2) := by
      rw [show (5 * π / 6 : ℝ) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    rcases le_total (ω * Real.log t) π with hleπ | hgeπ
    · have hle := Real.strictAntiOn_cos.antitoneOn
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 5 * π / 6 ∈ Icc 0 π)
        (⟨by linarith [Real.pi_pos], hleπ⟩ : ω * Real.log t ∈ Icc 0 π) (by linarith)
      linarith
    · have hsym : Real.cos (ω * Real.log t) = Real.cos (2 * π - ω * Real.log t) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym]
      have hle := Real.strictAntiOn_cos.antitoneOn
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 5 * π / 6 ∈ Icc 0 π)
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 2 * π - ω * Real.log t ∈ Icc 0 π)
        (by linarith)
      linarith
  have hcos_n3 : ∀ t ∈ Ioo (r ^ 7) (r ^ 8), Real.cos (ω * Real.log t) ≤ -(1 / 2 : ℝ) := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 7, hω_pow 8] at h1
    have hsym : Real.cos (ω * Real.log t) = Real.cos (2 * π - ω * Real.log t) := by
      rw [Real.cos_two_pi_sub]
    rw [hsym]
    have hle := Real.strictAntiOn_cos.antitoneOn
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 2 * π / 3 ∈ Icc 0 π)
      (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : 2 * π - ω * Real.log t ∈ Icc 0 π)
      (by linarith)
    have hval : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rwa [hval] at hle
  have hcos_89 : ∀ t ∈ Ioo (r ^ 8) (r ^ 9), Real.cos (ω * Real.log t) ≤ 0 := by
    intro t ht
    have h1 := hω_mono (by positivity) ht.1 ht.2
    rw [hω_pow 8, hω_pow 9] at h1
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hp1 := xi11_int_pos_reg (ω := ω) le_rfl (hrp 2) one_pos zero_le_one (fun t _ ↦ Real.cos_le_one _) (by simp)
  have hp2 := xi11_int_pos_reg (ω := ω) (hrp 2) (hrlt (by decide : 2 < 3)).le (by norm_num) (by norm_num) hcos_p2
    (rpow_neg_quarter_le (by positivity) (by norm_num) (by dsimp [r]; norm_num : 1 ≤ (87 / 100 : ℝ) ^ 4 * r ^ 2))
  have h34 := xi11_int_nonpos_reg (ω := ω) (hrp 3) hcos_34
  have hn1 := xi11_int_neg_reg (ω := ω) (hrp 4) (hrlt (by decide : 4 < 5)).le (by norm_num) (by norm_num) hcos_n1
    (le_rpow_neg_quarter (by positivity) (by norm_num) (by dsimp [r]; norm_num : (69 / 100 : ℝ) ^ 4 * r ^ 5 ≤ 1))
  have hn2 := xi11_int_neg_reg (ω := ω) (hrp 5) (hrlt (by decide : 5 < 7)).le (by norm_num) (by norm_num) hcos_n2
    (le_rpow_neg_quarter (by positivity) (by norm_num) (by dsimp [r]; norm_num : (3 / 5 : ℝ) ^ 4 * r ^ 7 ≤ 1))
  have hn3 := xi11_int_neg_reg (ω := ω) (hrp 7) (hrlt (by decide : 7 < 8)).le (by norm_num) (by norm_num) hcos_n3
    (le_rpow_neg_quarter (by positivity) (by norm_num) (by dsimp [r]; norm_num : (14 / 25 : ℝ) ^ 4 * r ^ 8 ≤ 1))
  have h89 := xi11_int_nonpos_reg (ω := ω) (hrp 8) hcos_89
  have hpt := xi11_int_tail_reg (ω := ω) (hrp 9) (by norm_num)
    (rpow_neg_quarter_le (by positivity) (by norm_num) (by dsimp [r]; norm_num : 1 ≤ (53 / 100 : ℝ) ^ 4 * r ^ 9))
  obtain ⟨he1_r2_lo, he1_r3_lo, he1_r4_lo, he1_r5_lo, he1_r7_lo, he4_1_lo, he4_r2_lo, he9_r2_lo⟩ :=
    xi11_exp_lo_bounds
  obtain ⟨he1_1_hi, he1_r2_hi, he1_r5_hi, he1_r7_hi, he1_r8_hi, he1_r9_hi⟩ := xi11_exp_hi_bounds1
  obtain ⟨he4_r2_hi, he4_r3_hi, he4_r4_hi, he4_r5_hi, he4_r7_hi, he9_1_hi, he9_r2_hi⟩ := xi11_exp_hi_bounds2
  have hdiv_hi : ∀ A B : ℝ, 0 ≤ B → A ≤ B → A / (π / 11) ≤ B / (31415 / 110000 : ℝ) := by
    intro A B hB hAB
    calc A / (π / 11) ≤ B / (π / 11) := div_le_div_of_nonneg_right hAB hc_pos.le
      _ ≤ B / (31415 / 110000 : ℝ) := div_le_div_of_nonneg_left hB (by norm_num) hc_lo.le
  have hdiv_lo : ∀ A B : ℝ, 0 ≤ A → A ≤ B → A / (31416 / 110000 : ℝ) ≤ B / (π / 11) := by
    intro A B hA hAB
    calc A / (31416 / 110000 : ℝ) ≤ A / (π / 11) := div_le_div_of_nonneg_left hA hc_pos hc_hi.le
      _ ≤ B / (π / 11) := div_le_div_of_nonneg_right hAB hc_pos.le
  have hp1_num : ∫ t in Ioo 1 (r ^ 2), F t ≤
      ((753 / 1000 - 601 / 1000) / (31415 / 110000) -
       (159 / 500 - 33 / 250) / (2 * (31416 / 110000)) +
       4 * (77 / 1000 - 9 / 1000) / (9 * (31415 / 110000)) : ℝ) := by
    dsimp only [F, r] at hp1 ⊢
    have h1 := hdiv_hi (Real.exp (-(π / 11) * 1) - Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 2))
      (753 / 1000 - 601 / 1000) (by norm_num) (by linarith only [he1_1_hi, he1_r2_lo])
    have h4 := hdiv_lo (159 / 500 - 33 / 250)
      (Real.exp (-4 * (π / 11) * 1) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2))
      (by norm_num) (by linarith only [he4_1_lo, he4_r2_hi])
    have h9 := hdiv_hi (Real.exp (-9 * (π / 11) * 1) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2))
      (77 / 1000 - 9 / 1000) (by norm_num) (by linarith only [he9_1_hi, he9_r2_lo])
    have h4' : (159 / 500 - 33 / 250 : ℝ) / (2 * (31416 / 110000)) ≤
        2 * ((Real.exp (-4 * (π / 11) * 1) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (4 * (π / 11))) := by
      have : 2 * ((Real.exp (-4 * (π / 11) * 1) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (4 * (π / 11))) =
          ((Real.exp (-4 * (π / 11) * 1) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (π / 11)) / 2 := by ring
      rw [this]; linarith only [h4]
    have h9' : 4 * ((Real.exp (-9 * (π / 11) * 1) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (9 * (π / 11))) ≤
        4 * (77 / 1000 - 9 / 1000 : ℝ) / (9 * (31415 / 110000)) := by
      have : 4 * ((Real.exp (-9 * (π / 11) * 1) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (9 * (π / 11))) =
          (4 / 9) * ((Real.exp (-9 * (π / 11) * 1) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2)) / (π / 11)) := by ring
      rw [this]; linarith only [h9]
    linarith only [hp1, h1, h4', h9']
  have hp2_num : ∫ t in Ioo (r ^ 2) (r ^ 3), F t ≤
      (1 / 2 : ℝ) * (87 / 100) *
      ((121 / 200 - 253 / 500) / (31415 / 110000) -
       (16 / 125 - 17 / 250) / (2 * (31416 / 110000)) +
       4 * (11 / 1000) / (9 * (31415 / 110000))) := by
    dsimp only [F, r] at hp2 ⊢
    have h1 := hdiv_hi (Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 3))
      (121 / 200 - 253 / 500) (by norm_num) (by linarith only [he1_r2_hi, he1_r3_lo])
    have h4 := hdiv_lo (16 / 125 - 17 / 250)
      (Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 3))
      (by norm_num) (by linarith only [he4_r2_lo, he4_r3_hi])
    have h9 := hdiv_hi (Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 3))
      (11 / 1000) (by norm_num) (by linarith only [he9_r2_hi, Real.exp_pos (-9 * (π / 11) * (4 / 3 : ℝ) ^ 3)])
    have h4' : (16 / 125 - 17 / 250 : ℝ) / (2 * (31416 / 110000)) ≤
        2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (4 * (π / 11))) := by
      have : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (4 * (π / 11))) =
          ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (π / 11)) / 2 := by ring
      rw [this]; linarith only [h4]
    have h9' : 4 * ((Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (9 * (π / 11))) ≤
        4 * (11 / 1000 : ℝ) / (9 * (31415 / 110000)) := by
      have : 4 * ((Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (9 * (π / 11))) =
          (4 / 9) * ((Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 2) - Real.exp (-9 * (π / 11) * (4 / 3 : ℝ) ^ 3)) / (π / 11)) := by ring
      rw [this]; linarith only [h9]
    linarith only [hp2, h1, h4', h9']
  have hn1_num : ∫ t in Ioo (r ^ 4) (r ^ 5), F t ≤
      (-(1 / 2 : ℝ)) * (69 / 100) *
      ((101 / 250 - 151 / 500) / (31416 / 110000) -
       (7 / 250) / (2 * (31415 / 110000))) := by
    dsimp only [F, r] at hn1 ⊢
    have h1 := hdiv_lo (101 / 250 - 151 / 500)
      (Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 4) - Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 5))
      (by norm_num) (by linarith only [he1_r4_lo, he1_r5_hi])
    have h4 := hdiv_hi (Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 4) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5))
      (7 / 250) (by norm_num) (by linarith only [he4_r4_hi, Real.exp_pos (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5)])
    have h4' : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 4) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5)) / (4 * (π / 11))) ≤
        (7 / 250 : ℝ) / (2 * (31415 / 110000)) := by
      have : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 4) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5)) / (4 * (π / 11))) =
          ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 4) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5)) / (π / 11)) / 2 := by ring
      rw [this]; linarith only [h4]
    linarith only [hn1, h1, h4']
  have hn2_num : ∫ t in Ioo (r ^ 5) (r ^ 7), F t ≤
      (-(86 / 100 : ℝ)) * (3 / 5) *
      ((299 / 1000 - 119 / 1000) / (31416 / 110000) -
       (9 / 1000) / (2 * (31415 / 110000))) := by
    dsimp only [F, r] at hn2 ⊢
    have h1 := hdiv_lo (299 / 1000 - 119 / 1000)
      (Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 5) - Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 7))
      (by norm_num) (by linarith only [he1_r5_lo, he1_r7_hi])
    have h4 := hdiv_hi (Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7))
      (9 / 1000) (by norm_num) (by linarith only [he4_r5_hi, Real.exp_pos (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7)])
    have h4' : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7)) / (4 * (π / 11))) ≤
        (9 / 1000 : ℝ) / (2 * (31415 / 110000)) := by
      have : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7)) / (4 * (π / 11))) =
          ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 5) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7)) / (π / 11)) / 2 := by ring
      rw [this]; linarith only [h4]
    linarith only [hn2, h1, h4']
  have hn3_num : ∫ t in Ioo (r ^ 7) (r ^ 8), F t ≤
      (-(1 / 2 : ℝ)) * (14 / 25) *
      ((23 / 200 - 29 / 500) / (31416 / 110000) -
       (1 / 1000) / (2 * (31415 / 110000))) := by
    dsimp only [F, r] at hn3 ⊢
    have h1 := hdiv_lo (23 / 200 - 29 / 500)
      (Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 7) - Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 8))
      (by norm_num) (by linarith only [he1_r7_lo, he1_r8_hi])
    have h4 := hdiv_hi (Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 8))
      (1 / 1000) (by norm_num) (by linarith only [he4_r7_hi, Real.exp_pos (-4 * (π / 11) * (4 / 3 : ℝ) ^ 8)])
    have h4' : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 8)) / (4 * (π / 11))) ≤
        (1 / 1000 : ℝ) / (2 * (31415 / 110000)) := by
      have : 2 * ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 8)) / (4 * (π / 11))) =
          ((Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 7) - Real.exp (-4 * (π / 11) * (4 / 3 : ℝ) ^ 8)) / (π / 11)) / 2 := by ring
      rw [this]; linarith only [h4]
    linarith only [hn3, h1, h4']
  have hpt_num : ∫ t in Ioi (r ^ 9), F t ≤
      (53 / 100 : ℝ) * ((23 / 1000) / (31415 / 110000)) := by
    dsimp only [F, r] at hpt ⊢
    have h1 := hdiv_hi (Real.exp (-(π / 11) * (4 / 3 : ℝ) ^ 9)) (23 / 1000) (by norm_num) he1_r9_hi
    linarith only [hpt, h1]
  change ∫ t in Ioo (r ^ 3) (r ^ 4), F t ≤ 0 at h34
  change ∫ t in Ioo (r ^ 8) (r ^ 9), F t ≤ 0 at h89
  change ∫ t in Ioi (1 : ℝ), F t < 0
  calc ∫ t in Ioi (1 : ℝ), F t
      = (∫ t in Ioo 1 (r ^ 2), F t) + (∫ t in Ioo (r ^ 2) (r ^ 3), F t) +
        (∫ t in Ioo (r ^ 3) (r ^ 4), F t) + (∫ t in Ioo (r ^ 4) (r ^ 5), F t) +
        (∫ t in Ioo (r ^ 5) (r ^ 7), F t) + (∫ t in Ioo (r ^ 7) (r ^ 8), F t) +
        (∫ t in Ioo (r ^ 8) (r ^ 9), F t) + (∫ t in Ioi (r ^ 9), F t) := hsplit_all
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hp1_num hp2_num) h34) hn1_num) hn2_num) hn3_num) h89) hpt_num
    _ < 0 := by simpa only [add_zero] using xi11_num_sum_neg

private lemma Xi11_continuous_re : Continuous fun y : ℝ ↦ (Xi11 y).re := by
  refine Complex.continuous_re.comp ?_
  unfold Xi11
  have hlin : Continuous fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have h1 : Continuous fun y : ℝ ↦ (11 : ℂ) ^ (((1 / 2 : ℂ) + (y : ℂ) * I) / 2) :=
    Continuous.const_cpow (hlin.div_const 2) (Or.inl (by norm_num))
  have h2 : Continuous fun y : ℝ ↦ completedLFunction chi11 ((1 / 2 : ℂ) + (y : ℂ) * I) :=
    (differentiable_completedLFunction chi11_ne_one).continuous.comp hlin
  exact h1.mul h2

private lemma Xi11_pos_at_zero : 0 < (Xi11 0).re := by
  have h0 : Xi11 0 = Complex.ofReal ((11 : ℝ) ^ (1 / 4 : ℝ)) * completedLFunction chi11 ((1 / 2 : ℝ) : ℂ) := by
    unfold Xi11
    have hpow : (11 : ℂ) ^ (((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I) / 2) = Complex.ofReal ((11 : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 11)]
      have h11 : ((11 : ℝ) : ℂ) = (11 : ℂ) := by norm_num
      have hexp : (((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I) / 2) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h11, hexp]
    have harg : (1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * I = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hpow, harg]
  rw [h0, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) completedLFunction_chi11_half_re_pos

private lemma exists_zero_LFunction_chi11 :
    ∃ ρ : ℂ, (1 / 4 : ℝ) < ρ.re ∧ LFunction chi11 ρ = 0 := by
  let y0 : ℝ := π / (3 * Real.log (4 / 3))
  have hy0_pos : 0 < y0 := div_pos Real.pi_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hmem : (0 : ℝ) ∈ Icc ((Xi11 y0).re) ((Xi11 0).re) := ⟨Xi11_neg_at_y0.le, Xi11_pos_at_zero.le⟩
  obtain ⟨y, _, hy0⟩ := intermediate_value_Icc' hy0_pos.le Xi11_continuous_re.continuousOn hmem
  have hre_gt : (1 / 4 : ℝ) < ((1 / 2 : ℂ) + (y : ℂ) * I).re := by
    rw [add_re, mul_I_re, ofReal_im, neg_zero, add_zero]
    norm_num
  refine ⟨(1 / 2 : ℂ) + (y : ℂ) * I, hre_gt, ?_⟩
  have hXi_zero : Xi11 y = 0 := by
    dsimp only at hy0
    have hreal := Xi11_eq_real_integral y
    have him : (Xi11 y).im = 0 := by rw [hreal, ofReal_im]
    exact Complex.ext (hy0.trans Complex.zero_re.symm) (him.trans Complex.zero_im.symm)
  have hpow_ne : (11 : ℂ) ^ (((1 / 2 : ℂ) + (y : ℂ) * I) / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero (by norm_num : (11 : ℂ) ≠ 0)]
    exact Complex.exp_ne_zero _
  have hcomp_zero : completedLFunction chi11 ((1 / 2 : ℂ) + (y : ℂ) * I) = 0 := by
    unfold Xi11 at hXi_zero
    exact (mul_eq_zero.mp hXi_zero).resolve_left hpow_ne
  rw [LFunction_eq_completed_div_gammaFactor chi11 _ (Or.inr (by norm_num : (11 : ℕ) ≠ 1)),
    hcomp_zero, zero_div]

/-! ### Part 5: Shared Landau contradiction from one-sided bound on E0 -/

private lemma refute_of_one_sided_E0 {σ : ℝ} (hσ : σ ≠ 0)
    (hw : ∀ᶠ v in atTop, σ * E0 v ≤ Real.exp (((1 / 4 : ℝ) - 1) * v)) : False := by
  have hpol : IsPolar (fun v ↦ σ * E0 v) (fun ρ ↦ (σ : ℂ) * res0 ρ) := isPolar_E0.const_mul σ
  have hzeta1_diff : Differentiable ℂ (LFunctionTrivChar₁ 1) := differentiable_LFunctionTrivChar₁ 1
  have hchi11_diff : Differentiable ℂ (LFunction chi11) := differentiable_LFunction chi11_ne_one
  have hres_real : ∀ x : ℝ, (1 / 4 : ℝ) < x → 0 ≤ ((σ : ℂ) * res0 (x : ℂ)).re := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have hz1_ne : LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
      by_cases hx1 : x = 1
      · subst hx1; simp
      · have hxc : (x : ℂ) ≠ 1 := by simpa [Complex.ext_iff] using hx1
        rw [LFunctionTrivChar₁, Function.update_of_ne hxc, LFunctionTrivChar, LFunction_modOne_eq]
        exact mul_ne_zero (sub_ne_zero.mpr hxc) (riemannZeta_ne_zero_of_real_pos hx_pos hx1)
    have hchi_ne : LFunction chi11 (x : ℂ) ≠ 0 := LFunction_chi11_ne_zero_of_real_pos hx_pos
    have hord1 : analyticOrderNatAt (LFunctionTrivChar₁ 1) (x : ℂ) = 0 :=
      (tendsto_sub_mul_logDeriv_entire hzeta1_diff
        ⟨1, LFunctionTrivChar₁_apply_one_ne_zero 1⟩ (x : ℂ)).1.mpr hz1_ne
    have hord2 : analyticOrderNatAt (LFunction chi11) (x : ℂ) = 0 :=
      (tendsto_sub_mul_logDeriv_entire hchi11_diff
        ⟨1, LFunction_apply_one_ne_zero chi11_ne_one⟩ (x : ℂ)).1.mpr hchi_ne
    simp [res0, hord1, hord2]
  obtain ⟨ρ, hρ_re, hρ_zero⟩ := exists_zero_LFunction_chi11
  have hzero_res := hpol.landau (by norm_num : (0 : ℝ) < 1 / 4) hres_real hw hρ_re
  have hres0_zero : res0 ρ = 0 :=
    (mul_eq_zero.mp hzero_res).resolve_left (ofReal_ne_zero.mpr hσ)
  have hρ_ne0 : ρ ≠ 0 := by intro h; rw [h, zero_re] at hρ_re; linarith
  unfold res0 at hres0_zero
  rw [div_eq_zero_iff] at hres0_zero
  have hsum_zero : ((analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ : ℂ) +
      (analyticOrderNatAt (LFunction chi11) ρ : ℂ)) = 0 := by
    have h := hres0_zero.resolve_right hρ_ne0
    linear_combination -h
  have hnat_zero : analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ +
      analyticOrderNatAt (LFunction chi11) ρ = 0 := by
    exact_mod_cast hsum_zero
  have hord_chi : analyticOrderNatAt (LFunction chi11) ρ = 0 := by omega
  have hchi_ne := (tendsto_sub_mul_logDeriv_entire hchi11_diff
    ⟨1, LFunction_apply_one_ne_zero chi11_ne_one⟩ ρ).1.mp hord_chi
  exact hchi_ne hρ_zero

private lemma psiW_le_sum_qr_add_log {N : ℕ} (hN : 1 ≤ N) :
    psiW (N : ℝ) ≤
      2 * ∑ a ∈ ({1, 3, 4, 5, 9} : Finset ℕ),
        ∑ x8 ∈ Finset.range (N + 1) with x8 % 11 = a % 11, Λ x8 +
      Real.log (N : ℝ) := by
  have hpsi_eq : psiW (N : ℝ) = ∑ x8 ∈ Finset.range (N + 1), w11 x8 := by
    unfold psiW
    rw [Nat.floor_natCast]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), w11, ArithmeticFunction.map_zero, mul_zero, zero_add]
  rw [hpsi_eq]
  have hQR : 2 * ∑ a ∈ ({1, 3, 4, 5, 9} : Finset ℕ),
      ∑ x8 ∈ Finset.range (N + 1) with x8 % 11 = a % 11, Λ x8 =
      ∑ x8 ∈ Finset.range (N + 1),
        (if x8 % 11 = 1 ∨ x8 % 11 = 3 ∨ x8 % 11 = 4 ∨
            x8 % 11 = 5 ∨ x8 % 11 = 9 then 2 * Λ x8 else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true]
    norm_num only
    have hlt : n % 11 < 11 := Nat.mod_lt n (by decide)
    have hcases : n % 11 = 0 ∨ n % 11 = 1 ∨ n % 11 = 2 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨
        n % 11 = 5 ∨ n % 11 = 6 ∨ n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  have hdiv11 : ∑ n ∈ Finset.range (N + 1) with n % 11 = 0, Λ n ≤ Real.log (N : ℝ) := by
    have h11p : Nat.Prime 11 := by decide
    have hsub : (Finset.range (N + 1)).filter (fun n ↦ n % 11 = 0 ∧ Λ n ≠ 0) ⊆
        (Finset.Icc 1 (Nat.log 11 N)).image (fun k ↦ 11 ^ k) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc] at hn ⊢
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2
      obtain ⟨p, k, hp, hk, rfl⟩ := hpp
      have hp_nat : Nat.Prime p := Nat.prime_iff.mpr hp
      have hdvd : 11 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hn.2.1
      have h11_dvd_p : 11 ∣ p := h11p.dvd_of_dvd_pow hdvd
      have hp11 : p = 11 := ((Nat.prime_dvd_prime_iff_eq h11p hp_nat).mp h11_dvd_p).symm
      subst hp11
      refine ⟨k, ⟨hk, Nat.le_log_of_pow_le (by decide : 1 < 11) (by omega)⟩, rfl⟩
    calc ∑ n ∈ Finset.range (N + 1) with n % 11 = 0, Λ n
        = ∑ n ∈ (Finset.range (N + 1)).filter (fun n ↦ n % 11 = 0 ∧ Λ n ≠ 0), Λ n := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            by_cases h1 : n % 11 = 0 <;> by_cases h2 : Λ n = 0 <;> simp [h1, h2]
      _ ≤ ∑ n ∈ (Finset.Icc 1 (Nat.log 11 N)).image (fun k ↦ 11 ^ k), Λ n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ vonMangoldt_nonneg
      _ = ∑ k ∈ Finset.Icc 1 (Nat.log 11 N), Λ (11 ^ k) :=
            Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective (by decide : 2 ≤ 11) hab
      _ = ∑ k ∈ Finset.Icc 1 (Nat.log 11 N), Real.log (11 : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime h11p]
            norm_num
      _ = (Nat.log 11 N : ℝ) * Real.log (11 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = Real.log ((11 ^ Nat.log 11 N : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]; norm_num
      _ ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (by positivity) ?_
            exact_mod_cast Nat.pow_log_le_self 11 (by omega : N ≠ 0)
  have hpt : ∑ x8 ∈ Finset.range (N + 1), w11 x8 ≤
      ∑ x8 ∈ Finset.range (N + 1),
        (if x8 % 11 = 1 ∨ x8 % 11 = 3 ∨ x8 % 11 = 4 ∨
            x8 % 11 = 5 ∨ x8 % 11 = 9 then 2 * Λ x8 else 0) +
      ∑ x8 ∈ Finset.range (N + 1) with x8 % 11 = 0, Λ x8 := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    unfold w11
    rw [chi11_apply, intCast_re, chi11Z_apply_nat]
    have hmod_eq : Nat.mod n 11 = n % 11 := rfl
    rw [hmod_eq]
    by_cases h0 : n % 11 = 0
    · simp [h0]
    · by_cases hqr : n % 11 = 1 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9
      · simp only [h0, hqr, ↓reduceIte, Int.cast_one]; linarith
      · simp only [h0, hqr, ↓reduceIte, Int.cast_neg, Int.cast_one]; linarith
  rw [hQR]
  linarith

end Refute4471943a

theorem Conjectures.Cuts.Refute9ae1e492e89134cbe2121031 :
    ¬ (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → x2 < x1 → x2.Coprime x1 → ∑ x8 ∈ Finset.range ((8000000000 : ℕ) + (175000 : ℕ) * x1.totient * x3 + (1 : ℕ)) with x8 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x8 - ↑((8000000000 : ℕ) + (175000 : ℕ) * x1.totient * x3) / ↑x1.totient ≤ (180000 : ℝ)) := by
  intro h
  have htot : Nat.totient 11 = 10 := by decide
  have hM : ∀ x3 : ℕ,
      Refute4471943a.psiW ((8000000000 + 1750000 * x3 : ℕ) : ℝ) -
        ((8000000000 + 1750000 * x3 : ℕ) : ℝ) ≤
      1800000 + Real.log ((8000000000 + 1750000 * x3 : ℕ) : ℝ) := by
    intro x3
    have ha_bnd : ∀ a ∈ ({1, 3, 4, 5, 9} : Finset ℕ),
        ∑ x8 ∈ Finset.range (8000000000 + 1750000 * x3 + 1) with x8 % 11 = a % 11,
            ArithmeticFunction.vonMangoldt x8 -
          ((8000000000 + 1750000 * x3 : ℕ) : ℝ) / 10 ≤ 180000 := by
      intro a ha
      have ha_lt : a < 11 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
      have ha_cop : a.Coprime 11 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide
      have hinst := h 11 a x3 (by decide) (by decide) ha_lt ha_cop
      rw [htot] at hinst
      simpa [show (175000 : ℕ) * 10 = 1750000 by norm_num] using hinst
    have hsum_le := Finset.sum_le_sum ha_bnd
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const] at hsum_le
    have hcard : ({1, 3, 4, 5, 9} : Finset ℕ).card = 5 := by decide
    rw [hcard] at hsum_le
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at hsum_le
    have hpsi := Refute4471943a.psiW_le_sum_qr_add_log (N := 8000000000 + 1750000 * x3) (by omega)
    linarith
  have hreal_bnd : ∀ x : ℝ, (8000000000 : ℝ) ≤ x →
      Refute4471943a.psiW x - x ≤ 5300000 + Real.log (2 * x) := by
    intro x hx
    have hfl_ge : 8000000000 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hx)
    let x3 : ℕ := (⌊x⌋₊ - 8000000000) / 1750000 + 1
    let M : ℕ := 8000000000 + 1750000 * x3
    have hfl_le_M : ⌊x⌋₊ ≤ M := by
      dsimp only [M, x3]
      have hdm := Nat.div_add_mod (⌊x⌋₊ - 8000000000) 1750000
      have hml := Nat.mod_lt (⌊x⌋₊ - 8000000000) (by decide : 0 < 1750000)
      omega
    have hM_le_fl : M ≤ ⌊x⌋₊ + 1750000 := by
      dsimp only [M, x3]
      rw [mul_add, mul_one, ← add_assoc]
      have h1 : 8000000000 + 1750000 * ((⌊x⌋₊ - 8000000000) / 1750000) ≤ ⌊x⌋₊ := by
        calc 8000000000 + 1750000 * ((⌊x⌋₊ - 8000000000) / 1750000)
            ≤ 8000000000 + (⌊x⌋₊ - 8000000000) := Nat.add_le_add_left (Nat.mul_div_le _ _) _
          _ = ⌊x⌋₊ := Nat.add_sub_of_le hfl_ge
      exact Nat.add_le_add_right h1 1750000
    have hM_le_real : (M : ℝ) ≤ x + 3500000 := by
      have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h2 : (M : ℝ) ≤ (⌊x⌋₊ : ℝ) + 1750000 := by exact_mod_cast hM_le_fl
      linarith
    have hM_le_2x : (M : ℝ) ≤ 2 * x := by linarith
    have hlog_le : Real.log (M : ℝ) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) hM_le_2x
    have hpsi_mono : Refute4471943a.psiW x ≤ Refute4471943a.psiW (M : ℝ) := by
      unfold Refute4471943a.psiW
      rw [Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hfl_le_M)
        fun n _ _ ↦ Refute4471943a.w11_nonneg n
    have hMx3 := hM x3
    linarith
  refine Refute4471943a.refute_of_one_sided_E0 (σ := 1) one_ne_zero ?_
  rw [Filter.eventually_atTop]
  refine ⟨100, fun v hv ↦ ?_⟩
  have hexp_ge : (8000000000 : ℝ) ≤ Real.exp v := by
    have h1 : (25 : ℝ) ≤ v / 4 := by linarith
    have h4 := Refute4471943a.exp_ge_poly4 (y := (25 : ℝ)) (by norm_num)
    have h2 : (25 : ℝ) ^ 4 / 24 ≤ Real.exp (v / 4) := by
      linarith [Real.exp_le_exp.mpr h1]
    have h3 : ((25 : ℝ) ^ 4 / 24) ^ 4 ≤ Real.exp v := by
      calc ((25 : ℝ) ^ 4 / 24) ^ 4 ≤ (Real.exp (v / 4)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) h2 4
        _ = Real.exp v := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith [show (8000000000 : ℝ) ≤ ((25 : ℝ) ^ 4 / 24) ^ 4 by norm_num]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_quarter : (5300000 : ℝ) + Real.log (2 * Real.exp v) ≤ Real.exp (v / 4) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos v).ne', Real.log_exp]
    have h25 : (140000000 : ℝ) ≤ Real.exp 25 := by
      have h4 := Refute4471943a.exp_ge_poly4 (y := (25 / 4 : ℝ)) (by norm_num)
      have h3 : (1 + (25 / 4 : ℝ) + (25 / 4) ^ 2 / 2 + (25 / 4) ^ 3 / 6 + (25 / 4) ^ 4 / 24) ^ 4 ≤
          Real.exp 25 := by
        calc _ ≤ (Real.exp (25 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
          _ = Real.exp 25 := by rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [show (140000000 : ℝ) ≤ (1 + (25 / 4 : ℝ) + (25 / 4) ^ 2 / 2 + (25 / 4) ^ 3 / 6 +
        (25 / 4) ^ 4 / 24) ^ 4 by norm_num]
    have hrest : 1 + (v / 4 - 25) ≤ Real.exp (v / 4 - 25) := by
      linarith [Real.add_one_le_exp (v / 4 - 25)]
    have hprod : (1 + (v / 4 - 25)) * 140000000 ≤ Real.exp (v / 4) := by
      calc (1 + (v / 4 - 25)) * 140000000
          ≤ Real.exp (v / 4 - 25) * Real.exp 25 :=
            mul_le_mul hrest h25 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp (v / 4) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  have hb := hreal_bnd (Real.exp v) hexp_ge
  have hexp_pos : 0 < Real.exp v := Real.exp_pos v
  dsimp only [Refute4471943a.E0]
  rw [one_mul]
  calc (Refute4471943a.psiW (Real.exp v) - Real.exp v) / Real.exp v
      ≤ (5300000 + Real.log (2 * Real.exp v)) / Real.exp v :=
        div_le_div_of_nonneg_right hb hexp_pos.le
    _ ≤ Real.exp (v / 4) / Real.exp v := div_le_div_of_nonneg_right hexp_quarter hexp_pos.le
    _ = Real.exp (((1 / 4 : ℝ) - 1) * v) := by rw [← Real.exp_sub]; congr 1; ring
