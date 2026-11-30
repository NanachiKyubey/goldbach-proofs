import GBLinnikWeilOrdinate
import Mathlib.Analysis.Convex.Slope
open Set
namespace GBLinnikWeilOptimizer
open GBLinnikWeilEndpoint GBLinnikWeilJointShape

noncomputable def F (T u : ℝ) := 2*T*Real.tanh (T*Real.arctan u)-u
noncomputable def D (T u : ℝ) := (1+u^2)*(Real.cosh (T*Real.arctan u))^2

theorem F_zero (T : ℝ) : F T 0 = 0 := by simp [F]

theorem tanh_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1/(Real.cosh x)^2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  simp only [← pow_two, Real.cosh_sq_sub_sinh_sq] at h
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  exact h

theorem F_deriv (T u : ℝ) :
    HasDerivAt (F T) (2*T^2/D T u - 1) u := by
  have h := (((tanh_deriv (T*Real.arctan u)).comp u
    ((Real.hasDerivAt_arctan u).const_mul T)).const_mul (2*T)).sub (hasDerivAt_id u)
  convert h using 1
  · funext x; rfl
  · unfold D
    field_simp [(Real.cosh_pos (T*Real.arctan u)).ne',
      (show (1+u^2:ℝ) ≠ 0 by positivity)]

theorem D_pos (T u : ℝ) : 0 < D T u := by
  unfold D
  exact mul_pos (by positivity) (sq_pos_of_pos (Real.cosh_pos _))

theorem D_strictMonoOn {T : ℝ} (hT : 0 ≤ T) : StrictMonoOn (D T) (Ici 0) := by
  intro u hu v hv huv
  have hu₀ : 0 ≤ u := hu
  have hv₀ : 0 ≤ v := hv
  have hsq := (sq_lt_sq₀ hu₀ hv₀).2 huv
  have huA : 0 ≤ T*Real.arctan u := mul_nonneg hT (Real.arctan_nonneg.mpr hu₀)
  have hvA : 0 ≤ T*Real.arctan v := mul_nonneg hT (Real.arctan_nonneg.mpr hv₀)
  have hC : Real.cosh (T*Real.arctan u) ≤ Real.cosh (T*Real.arctan v) := by
    apply Real.cosh_le_cosh.2
    rw [abs_of_nonneg huA,abs_of_nonneg hvA]
    exact mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.2 huv.le) hT
  have hC' := pow_le_pow_left₀ (Real.cosh_pos _).le hC 2
  unfold D
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 1+u^2 < 1+v^2 by linarith)
    (sq_pos_of_pos (Real.cosh_pos (T*Real.arctan u))))
  exact mul_le_mul_of_nonneg_left hC' (by positivity)

theorem F_strictConcave {T : ℝ} (hT : 0 < T) : StrictConcaveOn ℝ (Ici 0) (F T) := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _)
    (fun x _ => (F_deriv T x).continuousAt.continuousWithinAt)
  intro x hx y hy hxy
  rw [(F_deriv T x).deriv,(F_deriv T y).deriv]
  apply sub_lt_sub_right
  exact div_lt_div_of_pos_left (by positivity) (D_pos _ _) (D_strictMonoOn hT.le
    (interior_subset hx) (interior_subset hy) hxy)

theorem sign_left {T a u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) (hua : u ≤ a)
    (ha : 0 ≤ F T a) : 0 ≤ F T u := by
  rcases eq_or_lt_of_le hu with hu|hu
  · simp [← hu,F_zero]
  rcases eq_or_lt_of_le hua with h|h
  · simpa [h] using ha
  have hab : 0 < a := hu.trans h
  have h := (F_strictConcave hT).secant_strict_mono (a:=0) (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hu.le) (mem_Ici.mpr hab.le) hu.ne' hab.ne' h
  simp only [F_zero,sub_zero] at h
  exact (div_nonneg ha hab.le).trans h.le |> fun h => by simpa using (le_div_iff₀ hu).mp h

theorem sign_right {T b u : ℝ} (hT : 0 < T) (hb : 0 < b) (hbu : b ≤ u)
    (h : F T b ≤ 0) : F T u ≤ 0 := by
  rcases eq_or_lt_of_le hbu with hh|hh
  · simpa [← hh] using h
  have hu := hb.trans hh
  have h' := (F_strictConcave hT).secant_strict_mono (a:=0) (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hb.le) (mem_Ici.mpr hu.le) hb.ne' hu.ne' hh
  simp only [F_zero,sub_zero] at h'
  simpa using (div_le_iff₀ hu).mp (h'.le.trans (div_nonpos_of_nonpos_of_nonneg h hb.le))

theorem joint_cont (T : ℝ) : Continuous (joint T) := by
  unfold joint
  have h : Continuous (jointLog T) := continuous_iff_continuousAt.mpr
    (fun u => (jointLog_deriv T u).continuousAt)
  exact continuous_const.mul (Real.continuous_exp.comp h)

theorem joint_mono_of_sign {T a b : ℝ} (h : ∀ u ∈ Icc a b, 0 ≤ F T u) :
    MonotoneOn (joint T) (Icc a b) := by
  have hh : MonotoneOn (jointLog T) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (jointLog_deriv T x).continuousAt.continuousWithinAt)
      (fun x _ => (jointLog_deriv T x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(jointLog_deriv T x).deriv]
    exact div_nonneg (h x (interior_subset hx)) (by positivity)
  intro x hx y hy hxy
  unfold joint
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh hx hy hxy)) (Real.sqrt_nonneg _)

theorem joint_anti_of_sign {T a b : ℝ} (h : ∀ u ∈ Icc a b, F T u ≤ 0) :
    AntitoneOn (joint T) (Icc a b) := by
  have hh : AntitoneOn (jointLog T) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (jointLog_deriv T x).continuousAt.continuousWithinAt)
      (fun x _ => (jointLog_deriv T x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(jointLog_deriv T x).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (h x (interior_subset hx)) (by positivity)
  intro x hx y hy hxy
  unfold joint
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh hx hy hxy)) (Real.sqrt_nonneg _)

/-- Actual script bracket: the left test may start at zero; the upper
edge may be the original constraint U, for which no sign test is needed.
Certifying F(a)≥0 and F(b)≤0 otherwise traps a genuine global maximum. -/
theorem maximizing_bracket {U T a b : ℝ} (hT : 0 < T)
    (ha₀ : 0 ≤ a) (hab : a ≤ b) (hbU : b ≤ U) (ha : 0 ≤ F T a)
    (hb : b = U ∨ (0 < b ∧ F T b ≤ 0)) :
    ∃ u ∈ Icc a b, maxJoint U T = joint T u := by
  obtain ⟨v,hv,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab) (joint_cont T).continuousOn
  have hupper : ∀ u ∈ Icc 0 U, joint T u ≤ joint T v := by
    intro u hu
    by_cases hl : u < a
    · have hmon : MonotoneOn (joint T) (Icc 0 a) :=
        joint_mono_of_sign (fun t ht => sign_left hT ht.1 ht.2 ha)
      have hh := hmon ⟨hu.1,hl.le⟩ ⟨ha₀,le_rfl⟩ hl.le
      exact hh.trans (hmax (show a ∈ Icc a b from ⟨le_rfl,hab⟩))
    by_cases hr : b < u
    · have hb' : 0 < b ∧ F T b ≤ 0 := hb.resolve_left (ne_of_lt (hr.trans_le hu.2))
      have ham : AntitoneOn (joint T) (Icc b U) :=
        joint_anti_of_sign (fun t ht => sign_right hT hb'.1 ht.1 hb'.2)
      have hh := ham ⟨le_rfl,hbU⟩ ⟨hr.le,hu.2⟩ hr.le
      exact hh.trans (hmax (show b ∈ Icc a b from ⟨hab,le_rfl⟩))
    exact hmax ⟨le_of_not_gt hl,le_of_not_gt hr⟩
  refine ⟨v,hv,?_⟩
  apply le_antisymm
  · apply csSup_le (s := joint T '' Icc 0 U)
      ⟨joint T v, ⟨v,⟨ha₀.trans hv.1,hv.2.trans hbU⟩,rfl⟩⟩
    rintro z ⟨u,hu,rfl⟩
    exact hupper u hu
  · exact joint_le_maxJoint (ha₀.trans hv.1) (hv.2.trans hbU)

theorem small_T_zero_max {T U : ℝ} (hT : 0 ≤ T) (hT₂ : 2*T^2 ≤ 1) (hU : 0 ≤ U) :
    maxJoint U T = joint T 0 := by
  have hfanti : AntitoneOn (F T) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ => (F_deriv T x).continuousAt.continuousWithinAt)
      (fun x _ => (F_deriv T x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(F_deriv T x).deriv]
    apply sub_nonpos.mpr
    apply (div_le_one (D_pos _ _)).2
    have hD : D T 0 ≤ D T x := (D_strictMonoOn hT).monotoneOn (mem_Ici.mpr le_rfl)
      (interior_subset hx) (interior_subset hx)
    have he : D T 0 = 1 := by simp [D]
    rw [he] at hD
    exact hT₂.trans hD
  have ha : AntitoneOn (joint T) (Icc 0 U) := joint_anti_of_sign (fun x hx => by
    have h := hfanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.1) hx.1
    rwa [F_zero] at h)
  apply IsGreatest.csSup_eq
  refine ⟨⟨0,⟨le_rfl,hU⟩,rfl⟩,?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact ha ⟨le_rfl,hU⟩ hu hu.1

theorem tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [tanh_exp_form]
  apply (div_lt_one (by positivity)).2
  linarith

theorem bracket_initial_upper {T U : ℝ} (hT : 0 < T) :
    min (2*T) U = U ∨ (0 < min (2*T) U ∧ F T (min (2*T) U) ≤ 0) := by
  by_cases h : U ≤ 2*T
  · exact Or.inl (min_eq_right h)
  · rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
    right
    constructor
    · positivity
    · unfold F
      have hh := mul_lt_mul_of_pos_left (tanh_lt_one (T*Real.arctan (2*T)))
        (show 0 < 2*T by positivity)
      linarith

theorem bracket_contains_endpoint_after_positive_sign {T U : ℝ} (hT : 0 < T)
    (hU : 0 ≤ U) (hF : 0 ≤ F T U) : maxJoint U T = joint T U := by
  obtain ⟨u,hu,h⟩ := maximizing_bracket hT hU le_rfl le_rfl hF (Or.inl rfl)
  have he : u = U := le_antisymm hu.2 hu.1
  simpa [he] using h

#print axioms bracket_initial_upper
#print axioms bracket_contains_endpoint_after_positive_sign
#print axioms maximizing_bracket
#print axioms small_T_zero_max
#print axioms F_strictConcave
#print axioms sign_left
#print axioms sign_right
end GBLinnikWeilOptimizer
