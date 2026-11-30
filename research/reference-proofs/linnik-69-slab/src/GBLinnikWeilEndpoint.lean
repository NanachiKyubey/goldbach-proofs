import GBLinnikWeilTailCombined
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Set
namespace GBLinnikWeilEndpoint

theorem arctan_lower {x : ℝ} (hx : 0 ≤ x) : x/(1+x) ≤ Real.arctan x := by
  let f (x : ℝ) := Real.arctan x-x/(1+x)
  have hd (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt f (1/(1+y^2)-1/(1+y)^2) y := by
    have hn : (1:ℝ)+y ≠ 0 := by positivity
    have hf := (Real.hasDerivAt_arctan y).sub
      ((hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) hn)
    convert hf using 1
    · funext z; rfl
    · simp only [id,one_mul,mul_one,add_sub_cancel_right]
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    · intro y hy
      have hy₀ : 0 ≤ y := interior_subset hy
      exact (hd y hy₀).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy₀ : 0 ≤ y := interior_subset hy
      rw [(hd y hy₀).deriv]
      apply sub_nonneg.mpr
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
  have hh := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simpa [f, sub_nonneg] using hh

theorem tanh_lower {x : ℝ} (hx : 0 ≤ x) : x/(1+x) ≤ Real.tanh x := by
  have hE : 1+2*x ≤ Real.exp (2*x) := by linarith [Real.add_one_le_exp (2*x)]
  have hE' : Real.tanh x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
    rw [Real.tanh_eq,show 2*x = x+x by ring,Real.exp_add,Real.exp_neg]
    have h0 : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have h2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    field_simp [h0,h1,h2] <;> ring
  rw [hE']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hE]

theorem quotient_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    a/(1+a) ≤ b/(1+b) := by
  have hb : 0≤b := ha.trans hab
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hab]

theorem endpoint_deriv_num {T U u : ℝ} (hT : 2≤T) (hbound : 16*U ≤ T)
    (hu : 0≤u) (huU : u≤U) :
    u ≤ 2*T * Real.tanh (T * Real.arctan u) := by
  have hTu : 0 ≤ T := by linarith
  have ha := arctan_lower hu
  have hx : 0 ≤ T*Real.arctan u := by
    have h0 : 0 ≤ u/(1+u) := by positivity
    exact mul_nonneg hTu (h0.trans ha)
  have hh := quotient_mono (show 0 ≤ T*(u/(1+u)) by positivity)
    (mul_le_mul_of_nonneg_left ha hTu)
  have ht := hh.trans (tanh_lower hx)
  have he : (T*(u/(1+u)))/(1+T*(u/(1+u))) = T*u/(1+(1+T)*u) := by
    have h1 : 0 < 1+u := by positivity
    have h2 : 0 < 1+T*(u/(1+u)) := by positivity
    have h3 : 0 < 1+(1+T)*u := by positivity
    field_simp [h1.ne',h2.ne',h3.ne'] <;> ring
  rw [he] at ht
  have hfast : 1+(1+T)*u ≤ 2*T^2 := by
    have h' : u ≤ T/16 := by linarith
    have hh := mul_le_mul_of_nonneg_left h' (show 0 ≤ 1+T by positivity)
    nlinarith only [hh, hT, mul_nonneg (show 0 ≤ T by linarith) (show 0 ≤ T-2 by linarith)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0<1+(1+T)*u)).mpr
  have hh := mul_le_mul_of_nonneg_left hfast hu
  nlinarith only [hh]

theorem tanh_exp_form (x : ℝ) :
    Real.tanh x = (Real.exp (2*x)-1)/(Real.exp (2*x)+1) := by
    rw [Real.tanh_eq,show 2*x = x+x by ring,Real.exp_add,Real.exp_neg]
    have h0 : Real.exp x ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    have h2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
    field_simp [h0,h1,h2]

theorem verifier_endpoint_deriv_num {T U u : ℝ} (hT : 4≤T) (hTU : U/2+2≤T)
    (hu : 0≤u) (huU : u≤U) :
    u ≤ 2*T*Real.tanh (T*Real.arctan u) := by
  have hT₀ : 0 ≤ T := by linarith
  have ha := arctan_lower hu
  by_cases hsmall : u≤1
  · have h1 : u/2 ≤ u/(1+u) := div_le_div_of_nonneg_left hu (by positivity) (by linarith)
    have hx := mul_le_mul_of_nonneg_left (h1.trans ha) hT₀
    have hPos : 0 ≤ T*(u/2) := by positivity
    have hh := (quotient_mono hPos hx).trans (tanh_lower (hPos.trans hx))
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    have hTu := mul_le_mul_of_nonneg_left hsmall hT₀
    have hA : 1+T*(u/2) ≤ T^2 := by
      have hs := mul_nonneg hT₀ (show 0 ≤ T-4 by linarith)
      nlinarith only [hTu,hT,hs]
    have hB := mul_le_mul_of_nonneg_left hA hu
    nlinarith only [hB]
  · have h₁ : 1/2 ≤ u/(1+u) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans ha) hT₀
    have hTexp : T ≤ 1+Real.exp (2*(T*Real.arctan u)) := by
      have hX := Real.exp_le_exp.mpr (show T ≤ 2*(T*Real.arctan u) by linarith)
      linarith [Real.add_one_le_exp T]
    have hhave : 2*T-4 ≤ 2*T*Real.tanh (T*Real.arctan u) := by
      rw [tanh_exp_form,← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hTexp]
    exact (show u≤2*T-4 by linarith).trans hhave

noncomputable def jointLog (T u : ℝ) :=
  Real.log (Real.cosh (T*Real.arctan u)) - 1/4 * Real.log (1+u^2)

theorem jointLog_deriv (T u : ℝ) :
    HasDerivAt (jointLog T)
      ((2*T*Real.tanh (T*Real.arctan u)-u)/(2*(1+u^2))) u := by
  have h₁ := (((Real.hasDerivAt_arctan u).const_mul T).cosh).log
    (Real.cosh_pos _).ne'
  have h₂ := (((hasDerivAt_id u).pow 2).const_add 1).log (by change (1:ℝ)+u^2 ≠ 0; positivity)
  have h := h₁.sub (h₂.const_mul (1/4))
  convert h using 1
  · funext z; rfl
  · rw [Real.tanh_eq_sinh_div_cosh]
    simp only [Pi.pow_apply,id,Nat.cast_ofNat,mul_one]
    field_simp [(Real.cosh_pos (T*Real.arctan u)).ne',
      (show (1:ℝ)+u^2 ≠ 0 by positivity)] <;> ring

theorem jointLog_monotone {T U : ℝ} (hT : 2≤T) (hU : 16*U≤T) :
    MonotoneOn (jointLog T) (Icc 0 U) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (jointLog_deriv T x).continuousAt.continuousWithinAt)
    (fun x _ => (jointLog_deriv T x).differentiableAt.differentiableWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(jointLog_deriv T x).deriv]
  exact div_nonneg (sub_nonneg.mpr (endpoint_deriv_num hT hU h.1 h.2))
    (by positivity)

noncomputable def joint (T u : ℝ) :=
  Real.sqrt (2 / Real.cosh (Real.pi*T))*Real.exp (jointLog T u)

theorem endpoint_maximizer {T U u : ℝ} (hT : 2≤T) (hU : 16*U≤T)
    (hu : 0≤u) (huU : u≤U) : joint T u ≤ joint T U := by
  unfold joint
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.exp_le_exp.mpr
  exact jointLog_monotone hT hU ⟨hu,huU⟩ ⟨hu.trans huU,le_rfl⟩ huU

theorem verifier_endpoint_maximizer {T U u : ℝ} (hT : 4≤T) (hU : U/2+2≤T)
    (hu : 0≤u) (huU : u≤U) : joint T u ≤ joint T U := by
  have hc : MonotoneOn (jointLog T) (Icc 0 U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x _ => (jointLog_deriv T x).continuousAt.continuousWithinAt)
      (fun x _ => (jointLog_deriv T x).differentiableAt.differentiableWithinAt)
    intro x hx
    have h := interior_subset hx
    rw [(jointLog_deriv T x).deriv]
    exact div_nonneg (sub_nonneg.mpr (verifier_endpoint_deriv_num hT hU h.1 h.2))
      (by positivity)
  unfold joint
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (hc ⟨hu,huU⟩ ⟨hu.trans huU,le_rfl⟩ huU)) (Real.sqrt_nonneg _)

#print axioms verifier_endpoint_maximizer
#print axioms endpoint_maximizer
#print axioms endpoint_deriv_num
end GBLinnikWeilEndpoint
