import GBLinnikWeilEndpoint

open MeasureTheory Set
namespace GBLinnikWeilJointShape
open GBLinnikWeilEndpoint GBLinnikWeilExponentialTail GBLinnikWeilLogWeight

noncomputable def shape (u : ℝ) := Real.exp (-(1/4)*Real.log (1+u^2))

theorem sqrt_cosh_factor (T : ℝ) :
    Real.sqrt (2 / Real.cosh (Real.pi*T)) =
      2*Real.exp (-(Real.pi*T)/2)/den T := by
  have hP : 0 ≤ 2 / Real.cosh (Real.pi*T) := div_nonneg (by norm_num) (Real.cosh_pos _).le
  have hD : 0 ≤ 1+Real.exp (-2*Real.pi*T) := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by unfold den; positivity)).1
  rw [Real.sq_sqrt hP,div_pow,mul_pow]
  unfold den
  rw [Real.sq_sqrt hD]
  have h0 : 2 * (-(Real.pi*T)/2) = -(Real.pi*T) := by ring
  rw [← Real.exp_nat_mul, show (2:ℕ)* (-(Real.pi*T)/2) = -(Real.pi*T) by simpa using h0,
    Real.cosh_eq]
  rw [show -2*Real.pi*T = -(Real.pi*T)+ -(Real.pi*T) by ring,
    Real.exp_add,Real.exp_neg]
  field_simp

theorem exp_jointLog_factor (T u : ℝ) :
    Real.exp (jointLog T u) = Real.cosh (T*Real.arctan u)*shape u := by
  unfold jointLog shape
  rw [Real.exp_sub,Real.exp_log (Real.cosh_pos _),show -(1/4:ℝ)*Real.log (1+u^2) =
    -((1/4)*Real.log (1+u^2)) by ring, Real.exp_neg,div_eq_mul_inv]

theorem joint_eq_shape_envelope (T u : ℝ) :
    joint T u = shape u * envelope (Real.pi/2-Real.arctan u) T := by
  unfold joint
  rw [sqrt_cosh_factor,exp_jointLog_factor]
  unfold envelope num
  rw [Real.cosh_eq]
  have hn : Real.exp (-(Real.pi*T)/2) * Real.exp (T*Real.arctan u) =
      Real.exp (-(Real.pi/2-Real.arctan u)*T) := by rw [← Real.exp_add]; congr 1; ring
  have hp : Real.exp (-(Real.pi*T)/2) * Real.exp (-(T*Real.arctan u)) =
      Real.exp (-(Real.pi-(Real.pi/2-Real.arctan u))*T) := by
        rw [← Real.exp_add]; congr 1; ring
  rw [← hn,← hp]
  ring

theorem joint_endpoint_upper_tail {U b c logY T : ℝ}
    (hU : 0 ≤ U) (hT : 0<T) (hTA : 1 ≤ T*Real.arctan U) (hc : 0≤c) (hY : 0<logY) :
    let δ := Real.pi/2-Real.arctan U
    (∫ s in Ioi (0:ℝ), joint (T+s) U*weight b c logY (T+s)) ≤
       joint T U * (weight b c logY T/δ+1/(T*logY*δ^2)) := by
  dsimp only
  simp_rw [joint_eq_shape_envelope]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have h := GBLinnikWeilTailCombined.endpoint_upper_tail
    (Real.arctan_nonneg.mpr hU) (Real.arctan_lt_pi_div_two U) hT hTA hc hY (b:=b)
  simpa only [mul_assoc,shape] using mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)

noncomputable def maxJoint (U T : ℝ) := sSup (joint T '' Icc 0 U)

theorem tail_maxJoint_eq {U T : ℝ} (hU : 0≤U) (hT : 2≤T) (hT' : 16*U≤T) :
    maxJoint U T = joint T U := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨U,⟨hU,le_rfl⟩,rfl⟩,?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact endpoint_maximizer hT hT' hu.1 hu.2

theorem max_joint_upper_tail {U b c logY T : ℝ}
    (hU : 0≤U) (hT : 2≤T) (hTU : 16*U≤T)
    (hTA : 1≤T*Real.arctan U) (hc : 0≤c) (hY : 0<logY) :
    let δ := Real.pi/2-Real.arctan U
    (∫ s in Ioi (0:ℝ), maxJoint U (T+s)*weight b c logY (T+s)) ≤
       maxJoint U T * (weight b c logY T/δ+1/(T*logY*δ^2)) := by
  dsimp only
  rw [tail_maxJoint_eq hU hT hTU]
  have hh := joint_endpoint_upper_tail (b:=b) hU (by linarith : 0<T) hTA hc hY
  refine le_trans ?_ hh
  apply le_of_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : (0:ℝ)<s := hs
  change maxJoint U (T+s)*weight b c logY (T+s) = joint (T+s) U*weight b c logY (T+s)
  rw [tail_maxJoint_eq hU (by linarith) (by linarith)]

theorem max_joint_lower_tail {U T u : ℝ} (hU : 0≤U) (hu : 0≤u)
    (hT : 2≤T-u) (hTU : 16*U≤T-u) :
    let δ := Real.pi/2-Real.arctan U
    (2*Real.cosh (δ*u)/1.001)*maxJoint U T ≤
      maxJoint U (T+u)+maxJoint U (T-u) := by
  dsimp only
  rw [tail_maxJoint_eq hU (by linarith : 2≤T) (by linarith : 16*U≤T),
    tail_maxJoint_eq hU (by linarith : 2≤T+u) (by linarith : 16*U≤T+u),
    tail_maxJoint_eq hU hT hTU]
  simp_rw [joint_eq_shape_envelope]
  have hd : 0 ≤ Real.pi/2-Real.arctan U := sub_nonneg.mpr (Real.arctan_lt_pi_div_two U).le
  have ha := Real.arctan_nonneg.mpr hU
  have hd' : Real.pi/2-Real.arctan U ≤ Real.pi-(Real.pi/2-Real.arctan U) := by linarith
  have h := symmetric_pair_lower hd hd' hu (by linarith : 1≤T-u)
  have h' := mul_le_mul_of_nonneg_left h (show 0≤shape U by unfold shape; positivity)
  linarith only [h']

theorem verifier_maxJoint_eq {U T : ℝ} (hU : 0≤U) (hT : 4≤T) (hTU : U/2+2≤T) :
    maxJoint U T = joint T U := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨U,⟨hU,le_rfl⟩,rfl⟩,?_⟩
  rintro z ⟨u,hu,rfl⟩
  exact verifier_endpoint_maximizer hT hTU hu.1 hu.2

theorem joint_le_maxJoint {U u T : ℝ} (hu : 0≤u) (huU : u≤U) :
    joint T u ≤ maxJoint U T := by
  have hC : Continuous (joint T) := by
    unfold joint jointLog
    have h₁ : Continuous (fun u : ℝ => Real.cosh (T*Real.arctan u)) := by fun_prop
    have h₂ : Continuous (fun u : ℝ => 1+u^2) := by fun_prop
    have hLog : Continuous (fun u : ℝ => Real.log (Real.cosh (T*Real.arctan u)) -
        (1/4:ℝ)*Real.log (1+u^2)) :=
      (h₁.log (fun _ => (Real.cosh_pos _).ne')).sub
        (continuous_const.mul (h₂.log (fun u => by positivity)))
    exact continuous_const.mul (Real.continuous_exp.comp hLog)
  exact le_csSup (isCompact_Icc.image hC).bddAbove ⟨u,⟨hu,huU⟩,rfl⟩

/-- The actual verifier lower-convolution tail. Only the central ordinate needs
to attain its maximum at U; the shifted ordinates use lower endpoint witnesses. -/
theorem verifier_max_joint_lower_tail {U T u : ℝ} (hU : 0≤U) (hu : 0≤u)
    (hT : 4≤T) (hTU : U/2+2≤T) (hsep : 1≤T-u) :
    let δ := Real.pi/2-Real.arctan U
    (2*Real.cosh (δ*u)/1.001)*maxJoint U T ≤
      maxJoint U (T+u)+maxJoint U (T-u) := by
  dsimp only
  rw [verifier_maxJoint_eq hU hT hTU]
  refine le_trans ?_ (add_le_add (joint_le_maxJoint hU le_rfl) (joint_le_maxJoint hU le_rfl))
  simp_rw [joint_eq_shape_envelope]
  have hd : 0 ≤ Real.pi/2-Real.arctan U := sub_nonneg.mpr (Real.arctan_lt_pi_div_two U).le
  have ha := Real.arctan_nonneg.mpr hU
  have hd' : Real.pi/2-Real.arctan U ≤ Real.pi-(Real.pi/2-Real.arctan U) := by linarith
  have h := symmetric_pair_lower hd hd' hu hsep
  have h' := mul_le_mul_of_nonneg_left h (show 0≤shape U by unfold shape; positivity)
  linarith only [h']

#print axioms verifier_max_joint_lower_tail
#print axioms max_joint_lower_tail
#print axioms max_joint_upper_tail
#print axioms joint_eq_shape_envelope
#print axioms joint_endpoint_upper_tail
end GBLinnikWeilJointShape
