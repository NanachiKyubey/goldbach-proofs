import GBLinnikWeilJointShape

open Set
namespace GBLinnikWeilOrdinate
open GBLinnikWeilEndpoint GBLinnikWeilJointShape

theorem tanh_monotone : Monotone Real.tanh := by
  intro x y h
  rw [tanh_exp_form,tanh_exp_form]
  have he : Real.exp (2*x) ≤ Real.exp (2*y) := Real.exp_le_exp.mpr (by linarith)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [he]

noncomputable def logOrd (u T : ℝ) :=
    jointLog T u + (Real.log 2-Real.log (Real.cosh (Real.pi*T)))/2

theorem logOrd_deriv (u T : ℝ) :
    HasDerivAt (logOrd u) (Real.arctan u*Real.tanh (T*Real.arctan u) -
       Real.pi/2*Real.tanh (Real.pi*T)) T := by
  have h₁ : HasDerivAt (fun T => Real.log (Real.cosh (T*Real.arctan u)))
      (Real.sinh (T*Real.arctan u)*Real.arctan u/Real.cosh (T*Real.arctan u)) T := by
    have h := ((((hasDerivAt_id T).mul_const (Real.arctan u)).cosh).log (Real.cosh_pos _).ne')
    simpa only [Function.comp_def,id,one_mul] using h
  have h₂ : HasDerivAt (fun T => Real.log (Real.cosh (Real.pi*T)))
      (Real.sinh (Real.pi*T)*Real.pi/Real.cosh (Real.pi*T)) T := by
    have h := ((((hasDerivAt_id T).const_mul Real.pi).cosh).log (Real.cosh_pos _).ne')
    simpa only [Function.comp_def,id,mul_one] using h
  have h := (h₁.sub_const (1/4*Real.log (1+u^2))).add
    ((h₂.const_sub (Real.log 2)).div_const 2)
  convert h using 1
  · funext x; rfl
  · simp only [Real.tanh_eq_sinh_div_cosh]
    ring

theorem logOrd_antitone {u : ℝ} (hu : 0≤u) : AntitoneOn (logOrd u) (Ici 0) := by
  have hD (t : ℝ) := (logOrd_deriv u t).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun t _ => (hD t).continuousAt.continuousWithinAt) (fun t _ => (hD t).differentiableWithinAt)
  intro t ht
  have ht₀ : 0 ≤ t := interior_subset ht
  have hu₀ : 0≤Real.arctan u := Real.arctan_nonneg.mpr hu
  have hu₁ : Real.arctan u ≤ Real.pi/2 := (Real.arctan_lt_pi_div_two _).le
  rw [(logOrd_deriv u t).deriv]
  have ht₁ : t*Real.arctan u ≤ Real.pi*t := by
    have ht' := mul_le_mul_of_nonneg_left (show Real.arctan u ≤ Real.pi by linarith [Real.pi_pos]) ht₀
    linarith only [ht']
  have hN : 0 ≤ Real.tanh (t*Real.arctan u) := by
    simpa using tanh_monotone (show 0 ≤ t*Real.arctan u by positivity)
  exact sub_nonpos.mpr (mul_le_mul hu₁ (tanh_monotone ht₁) hN (by positivity))

theorem exp_logOrd (u T : ℝ) : Real.exp (logOrd u T) = joint T u := by
  unfold logOrd joint
  rw [Real.exp_add]
  have h : (Real.log 2-Real.log (Real.cosh (Real.pi*T)))/2 =
      Real.log (2/Real.cosh (Real.pi*T))*(1/2) := by
    rw [Real.log_div (by norm_num) (Real.cosh_pos _).ne']
    ring
  rw [h,← Real.rpow_def_of_pos (div_pos (by norm_num) (Real.cosh_pos _)),← Real.sqrt_eq_rpow]
  ring

theorem joint_antitone {u : ℝ} (hu : 0≤u) : AntitoneOn (fun T => joint T u) (Ici 0) := by
  intro T hT T' hT' hh
  change joint T' u ≤ joint T u
  rw [← exp_logOrd, ← exp_logOrd]
  exact Real.exp_le_exp.mpr (logOrd_antitone hu hT hT' hh)

theorem maxJoint_antitone {U : ℝ} (hU : 0≤U) : AntitoneOn (maxJoint U) (Ici 0) := by
  intro T hT T' hT' hTT
  change sSup (joint T' '' Icc 0 U) ≤ maxJoint U T
  have hn : (joint T' '' Icc 0 U).Nonempty := ⟨joint T' U, ⟨U,⟨hU,le_rfl⟩,rfl⟩⟩
  apply csSup_le hn
  rintro a ⟨u,hu,rfl⟩
  exact (joint_antitone hu.1 hT hT' hTT).trans (joint_le_maxJoint hu.1 hu.2)

#print axioms maxJoint_antitone
#print axioms joint_antitone
end GBLinnikWeilOrdinate
