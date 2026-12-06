import Goldbach.DoubleSieve5Defs
import Goldbach.ModelMajorAux2
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Double Poisson summation for a compactly supported smooth weight with two real variables. -/

namespace Goldbach.DoubleSieve5Poisson

open MeasureTheory Set Function Filter Asymptotics
open scoped FourierTransform Convolution RealInnerProductSpace ContDiff SchwartzMap
open DS5Plan (ft2)

noncomputable section

private theorem contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  exact Complex.contDiff_exp.comp
    (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const) :
      ContDiff ℝ ∞ (fun x : ℝ => (2 * (Real.pi : ℂ)) * (x : ℂ) * Complex.I))

private theorem fourier_e (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, f x * e (-(s * x)) := by
  rw [Real.fourier_eq']
  congr 1
  funext x
  simp only [Real.inner_apply, smul_eq_mul, e]
  rw [mul_comm (Complex.exp _) (f x)]
  congr 2
  push_cast
  ring

private theorem partial_fourier_smooth {W : ℝ → ℝ → ℂ}
    (hW : ContDiff ℝ ∞ (uncurry W)) (hs : HasCompactSupport (uncurry W)) (t : ℝ) :
    ContDiff ℝ ∞ (fun u => ∫ v, W u v * e (-(t * v))) := by
  let K := Prod.snd '' tsupport (uncurry W)
  have hK : IsCompact K := hs.isCompact.image continuous_snd
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ => e (t * p.2)) := by
    exact contDiff_e.comp (by fun_prop)
  have hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => W p.1 (-p.2) * e (t * p.2)) := by
    exact (hW.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, -p.2)))).mul he
  have hzero (u v : ℝ) (hv : v ∉ -K) : W u (-v) = 0 := by
    by_contra! h
    exact hv (Set.mem_neg.mpr ⟨(u, -v), subset_tsupport _ h, rfl⟩)
  have h := contDiffOn_convolution_right_with_param_comp
    (ContinuousLinearMap.mul ℝ ℂ) (μ := (volume : Measure ℝ))
    (n := ⊤) (s := (Set.univ : Set ℝ)) (k := -K) (v := fun _ => 0)
    (g := fun p v => W p (-v) * e (t * v)) (f := fun _ => 1)
    contDiffOn_const isOpen_univ hK.neg
    (fun p v _ hv => by rw [hzero p v hv, zero_mul]) (locallyIntegrable_const 1) hg.contDiffOn
  simpa only [contDiffOn_univ, convolution, zero_sub, neg_neg, ContinuousLinearMap.mul_apply',
    one_mul, mul_neg] using h

private theorem partial_fourier_support {W : ℝ → ℝ → ℂ}
    (hs : HasCompactSupport (uncurry W)) (t : ℝ) :
    HasCompactSupport (fun u => ∫ v, W u v * e (-(t * v))) := by
  refine HasCompactSupport.intro (hs.isCompact.image continuous_fst) fun u hu => ?_
  apply integral_eq_zero_of_ae
  filter_upwards with v
  rw [show W u v = 0 from by
    by_contra! h
    exact hu ⟨(u, v), subset_tsupport _ h, rfl⟩, zero_mul, Pi.zero_apply]

theorem ft2_eq_fourier {W : ℝ → ℝ → ℂ}
    (hW : Continuous (uncurry W)) (hs : HasCompactSupport (uncurry W)) (s t : ℝ) :
    ft2 W s t = 𝓕 (fun p : WithLp 2 (ℝ × ℝ) => W p.ofLp.1 p.ofLp.2)
      (WithLp.toLp 2 (s, t)) := by
  rw [Real.fourier_eq', ← (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding]
  have he : Continuous (fun p : ℝ × ℝ => e (-(s * p.1 + t * p.2))) :=
    contDiff_e.continuous.comp (by fun_prop)
  have hi : Integrable (fun p : ℝ × ℝ => W p.1 p.2 * e (-(s * p.1 + t * p.2))) :=
    (hW.mul he).integrable_of_hasCompactSupport hs.mul_right
  rw [ft2, ← integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with p
  simp only [WithLp.prod_inner_apply, Real.inner_apply, smul_eq_mul, e]
  rw [mul_comm (Complex.exp _) (W p.1 p.2)]
  congr 2
  push_cast
  ring

/-- Joint rapid decay in the two transform variables. -/
theorem ft2_decay {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hs : HasCompactSupport (uncurry W)) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ,
      (1 + |s|) ^ m * (1 + |t|) ^ n * ‖ft2 W s t‖ ≤ C := by
  let E := WithLp 2 (ℝ × ℝ)
  let L : E ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let f : 𝓢(E, ℂ) := (hs.comp_homeomorph L.toHomeomorph).toSchwartzMap (hW.comp L.contDiff)
  let F : 𝓢(E, ℂ) := 𝓕 f
  let C : ℝ := 2 ^ (m + n) * (Finset.Iic (m + n, 0)).sup
      (fun p => SchwartzMap.seminorm ℝ p.1 p.2) F
  refine ⟨C, by positivity, fun s t => ?_⟩
  let p : E := WithLp.toLp 2 (s, t)
  have hp : F p = ft2 W s t := (ft2_eq_fourier hW.continuous hs s t).symm
  have hC := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m + n, 0))
    (k := m + n) (n := 0) le_rfl le_rfl F p
  rw [norm_iteratedFDeriv_zero, hp] at hC
  calc
    _ ≤ (1 + ‖p‖) ^ m * (1 + ‖p‖) ^ n * ‖ft2 W s t‖ := by
      gcongr
      · exact WithLp.norm_fst_le ℝ (p := 2) p
      · exact WithLp.norm_snd_le ℝ (p := 2) p
    _ ≤ C := by rwa [← pow_add]

theorem summable_int_weight : Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  refine (summable_congr_cofinite (f := fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ)))
    (g := fun n => if n = 0 then 1 else |(n : ℝ)| ^ (-(2 : ℝ))) ?_).mp
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) |>.of_nonneg_of_le
      (fun _ => by positivity) ?_
  · have h : ∀ᶠ n : ℤ in cofinite, n ∈ ({0} : Set ℤ)ᶜ :=
      (Set.finite_singleton 0).compl_mem_cofinite
    exact h.mono fun n hn => (if_neg hn).symm
  · intro n
    split_ifs with hn
    · simp [hn]
    · rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]
      gcongr
      exact le_add_of_nonneg_left zero_le_one

private theorem summable_norm_ft2 {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hs : HasCompactSupport (uncurry W)) :
    Summable (fun p : ℤ × ℤ => ‖ft2 W p.1 p.2‖) := by
  obtain ⟨C, hC, h⟩ := ft2_decay hW hs 2 2
  have hsum := summable_int_weight.mul_of_nonneg summable_int_weight
    (fun _ => by positivity) (fun _ => by positivity)
  refine (hsum.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro p
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [mul_comm ‖ft2 W _ _‖] using h p.1 p.2

private theorem finite_shifted_int (R a : ℝ) : {j : ℤ | |(j : ℝ) + a| ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (R + |a|)
  refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun j hj => ?_
  have h : |(j : ℝ)| ≤ (N : ℝ) := calc
    |(j : ℝ)| = |((j : ℝ) + a) + -a| := by ring_nf
    _ ≤ |(j : ℝ) + a| + |-a| := abs_add_le _ _
    _ ≤ (N : ℝ) := by rw [abs_neg]; exact (add_le_add hj le_rfl).trans hN.le
  exact ⟨by exact_mod_cast (abs_le.mp h).1, by exact_mod_cast (abs_le.mp h).2⟩

private theorem compactSupport_rectangle {W : ℝ → ℝ → ℂ}
    (hW : HasCompactSupport (uncurry W)) :
    ∃ R : ℝ, ∀ u v, W u v ≠ 0 → |u| ≤ R ∧ |v| ≤ R := by
  obtain ⟨R, hR⟩ := hW.isCompact.isBounded.exists_norm_le
  refine ⟨R, fun u v h => ?_⟩
  have hp := hR (u, v) (subset_tsupport _ h)
  simpa only [Prod.norm_def, Prod.fst, Prod.snd, Real.norm_eq_abs, max_le_iff] using hp

/-- Absolute summability of lattice samples of a compactly supported amplitude. -/
theorem summable_lattice {W : ℝ → ℝ → ℂ} (hW : HasCompactSupport (uncurry W))
    (a b : ℝ) : Summable (fun p : ℤ × ℤ => ‖W ((p.1 : ℝ) + a) ((p.2 : ℝ) + b)‖) := by
  obtain ⟨R, hR⟩ := compactSupport_rectangle hW
  refine summable_of_hasFiniteSupport (((finite_shifted_int R a).prod
    (finite_shifted_int R b)).subset ?_)
  intro p hp
  exact hR _ _ (by simpa only [mem_support, norm_ne_zero_iff] using hp)

private theorem slice_support {W : ℝ → ℝ → ℂ} (hs : HasCompactSupport (uncurry W)) (u : ℝ) :
    HasCompactSupport (W u) := by
  refine HasCompactSupport.intro (hs.isCompact.image continuous_snd) fun v hv => ?_
  by_contra! h
  exact hv ⟨(u, v), subset_tsupport _ h, rfl⟩

private theorem fourier_circle (n : ℤ) (a : ℝ) : fourier n (a : UnitAddCircle) = e ((n : ℝ) * a) := by
  rw [fourier_coe_apply]
  unfold e
  simp only [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

private theorem poisson_one {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (a : ℝ) :
    (∑' n : ℤ, f (a + n)) = ∑' n : ℤ, (∫ x, f x * e (-((n : ℝ) * x))) * e ((n : ℝ) * a) := by
  let F : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hf
  have hF : ⇑F = f := rfl
  simpa only [fourier_circle, SchwartzMap.fourier_coe, hF, fourier_e] using F.tsum_eq_tsum_fourier a

private theorem summable_partial_fourier {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : Summable (fun n : ℤ => ‖∫ x, f x * e (-((n : ℝ) * x))‖) := by
  let G : 𝓢(ℝ, ℂ) := hs.toSchwartzMap hf
  have hG : ⇑G = f := rfl
  let F : 𝓢(ℝ, ℂ) := 𝓕 G
  have h := ((F.isBigO_cocompact_rpow (-2)).norm_left.comp_tendsto Int.tendsto_coe_cofinite)
  refine (summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)) h).congr ?_
  intro j
  change ‖F (j : ℝ)‖ = _
  change ‖(𝓕 G) (j : ℝ)‖ = _
  rw [SchwartzMap.fourier_coe, hG, fourier_e]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Double Poisson on a translate of the unit lattice, with a joint amplitude. -/
theorem lattice_poisson {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hs : HasCompactSupport (uncurry W)) (a b : ℝ) :
    (∑' p : ℤ × ℤ, W ((p.1 : ℝ) + a) ((p.2 : ℝ) + b)) =
      ∑' p : ℤ × ℤ, ft2 W p.1 p.2 * e ((p.1 : ℝ) * a + (p.2 : ℝ) * b) := by
  let P (k : ℤ) (u : ℝ) := ∫ v, W u v * e (-((k : ℝ) * v))
  have hslice (u : ℝ) : ContDiff ℝ ∞ (W u) :=
    hW.comp (by fun_prop : ContDiff ℝ ∞ (fun v : ℝ => (u, v)))
  have horig := (summable_lattice hs a b).of_norm
  have hfourier : Summable (fun p : ℤ × ℤ => ft2 W p.1 p.2 * e ((p.1 : ℝ) * a + (p.2 : ℝ) * b)) := by
    apply Summable.of_norm
    simpa only [norm_mul, ModelMajor.norm_e, mul_one] using summable_norm_ft2 hW hs
  have hmiddle : Summable (fun p : ℤ × ℤ => P p.2 ((p.1 : ℝ) + a) * e ((p.2 : ℝ) * b)) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).2
    refine ⟨fun j => ?_, ?_⟩
    · simpa only [P, norm_mul, ModelMajor.norm_e, mul_one] using
        summable_partial_fourier (hslice ((j : ℝ) + a)) (slice_support hs ((j : ℝ) + a))
    · obtain ⟨R, hR⟩ := compactSupport_rectangle hs
      refine summable_of_hasFiniteSupport ((finite_shifted_int R a).subset ?_)
      intro j hj
      by_contra! h
      apply hj
      have hz (v : ℝ) : W ((j : ℝ) + a) v = 0 := by
        by_contra! hd
        exact h (hR _ _ hd).1
      simp [P, hz]
  calc
    _ = ∑' j : ℤ, ∑' k : ℤ, W ((j : ℝ) + a) ((k : ℝ) + b) := horig.tsum_prod
    _ = ∑' j : ℤ, ∑' k : ℤ, P k ((j : ℝ) + a) * e ((k : ℝ) * b) := by
      apply tsum_congr
      intro j
      simpa only [add_comm b] using poisson_one (hslice ((j : ℝ) + a))
        (slice_support hs ((j : ℝ) + a)) b
    _ = ∑' k : ℤ, ∑' j : ℤ, P k ((j : ℝ) + a) * e ((k : ℝ) * b) :=
      (Summable.tsum_comm (f := fun (j k : ℤ) => P k ((j : ℝ) + a) * e ((k : ℝ) * b)) hmiddle).symm
    _ = ∑' k : ℤ, ∑' j : ℤ, ft2 W j k * e ((j : ℝ) * a + (k : ℝ) * b) := by
      apply tsum_congr
      intro k
      rw [tsum_mul_right]
      rw [show (∑' j : ℤ, P k ((j : ℝ) + a)) =
          ∑' j : ℤ, ft2 W j k * e ((j : ℝ) * a) from ?_, ← tsum_mul_right]
      · apply tsum_congr
        intro j
        rw [ModelMajor.e_add, mul_assoc]
      · have hp (s : ℝ) : (∫ u, P k u * e (-(s * u))) = ft2 W s k := by
          unfold ft2 P
          apply integral_congr_ae
          filter_upwards with u
          rw [← integral_mul_const]
          congr 1
          funext v
          rw [mul_assoc, ← ModelMajor.e_add]
          congr 2
          ring
        simpa only [add_comm a, hp] using poisson_one (f := P k) (partial_fourier_smooth hW hs k)
          (partial_fourier_support hs k) a
    _ = _ := by
      have hswap : (∑' k : ℤ, ∑' j : ℤ, ft2 W j k * e ((j : ℝ) * a + (k : ℝ) * b)) =
          ∑' j : ℤ, ∑' k : ℤ, ft2 W j k * e ((j : ℝ) * a + (k : ℝ) * b) := hfourier.tsum_comm
      exact hswap.trans hfourier.tsum_prod.symm

private theorem scaled_support {W : ℝ → ℝ → ℂ} (hs : HasCompactSupport (uncurry W))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasCompactSupport (uncurry (fun x y => W (x / a) (y / b))) := by
  let L := (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne')).prodCongr
    (Homeomorph.mulLeft₀ b⁻¹ (inv_ne_zero hb.ne'))
  convert hs.comp_homeomorph L using 1
  funext p
  change W (p.1 / a) (p.2 / b) = W (a⁻¹ * p.1) (b⁻¹ * p.2)
  rw [div_eq_inv_mul, div_eq_inv_mul]

private theorem ft2_scaled (W : ℝ → ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s t : ℝ) :
    ft2 (fun u v => W (u / a) (v / b)) s t = ((a * b : ℝ) : ℂ) * ft2 W (s * a) (t * b) := by
  have h1 (u : ℝ) : (∫ v, W (u / a) (v / b) * e (-(s * u + t * v))) =
      (b : ℂ) * ∫ v, W (u / a) v * e (-(s * u + (t * b) * v)) := by
    let f : ℝ → ℂ := fun v => W (u / a) v * e (-(s * u + (t * b) * v))
    calc
      _ = ∫ v, f (b⁻¹ * v) := by
        congr 1
        funext v
        dsimp [f]
        rw [show v / b = b⁻¹ * v from div_eq_inv_mul _ _,
          mul_assoc t b, ← mul_assoc b, mul_inv_cancel₀ hb.ne', one_mul]
      _ = _ := by rw [Measure.integral_comp_inv_mul_left, abs_of_pos hb, Complex.real_smul]
  unfold ft2
  simp_rw [h1, integral_const_mul]
  have h2 : (∫ u, ∫ v, W (u / a) v * e (-(s * u + (t * b) * v))) =
      (a : ℂ) * ∫ u, ∫ v, W u v * e (-((s * a) * u + (t * b) * v)) := by
    let f : ℝ → ℂ := fun u => ∫ v, W u v * e (-((s * a) * u + (t * b) * v))
    calc
      _ = ∫ u, f (a⁻¹ * u) := by
        congr 1
        funext u
        dsimp [f]
        rw [show u / a = a⁻¹ * u from div_eq_inv_mul _ _,
          mul_assoc s a, ← mul_assoc a, mul_inv_cancel₀ ha.ne', one_mul]
      _ = _ := by rw [Measure.integral_comp_inv_mul_left, abs_of_pos ha, Complex.real_smul]
  rw [h2, Complex.ofReal_mul]
  ring

/-- Double Poisson with two positive lattice spacings and arbitrary shifts. -/
theorem lattice_poisson_scaled {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hs : HasCompactSupport (uncurry W)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    (∑' p : ℤ × ℤ, W (((p.1 : ℝ) + u) / a) (((p.2 : ℝ) + v) / b)) =
      ((a * b : ℝ) : ℂ) * ∑' p : ℤ × ℤ, ft2 W ((p.1 : ℝ) * a) ((p.2 : ℝ) * b) *
        e ((p.1 : ℝ) * u + (p.2 : ℝ) * v) := by
  have hc : ContDiff ℝ ∞ (uncurry (fun x y => W (x / a) (y / b))) :=
    hW.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 / a, p.2 / b)))
  simpa only [ft2_scaled W ha hb, mul_assoc, tsum_mul_left] using
    lattice_poisson hc (scaled_support hs ha hb) u v

/-- The absolute convergence needed to move a finite sum over residue classes across Poisson. -/
theorem summable_scaled_ft2 {W : ℝ → ℝ → ℂ} (hW : ContDiff ℝ ∞ (uncurry W))
    (hs : HasCompactSupport (uncurry W)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Summable (fun p : ℤ × ℤ => ‖ft2 W ((p.1 : ℝ) * a) ((p.2 : ℝ) * b)‖) := by
  have hc : ContDiff ℝ ∞ (uncurry (fun x y => W (x / a) (y / b))) :=
    hW.comp (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 / a, p.2 / b)))
  have H := summable_norm_ft2 hc (scaled_support hs ha hb)
  simp only [ft2_scaled W ha hb, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, abs_of_pos hb] at H
  exact (summable_mul_left_iff (mul_pos ha hb).ne').mp H

theorem summable_scaled_lattice {W : ℝ → ℝ → ℂ} (hs : HasCompactSupport (uncurry W))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    Summable (fun p : ℤ × ℤ => ‖W (((p.1 : ℝ) + u) / a) (((p.2 : ℝ) + v) / b)‖) :=
  summable_lattice (scaled_support hs ha hb) u v

end

end Goldbach.DoubleSieve5Poisson
