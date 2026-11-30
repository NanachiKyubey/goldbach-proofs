import GBLinnikTransferWeights
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace GBLinnikTransfer

noncomputable def dirProj (p q x : ℝ) := p*Real.cos x + q*Real.sin x

theorem dirProj_abs {p q : ℝ} (h : p^2+q^2=1) (x : ℝ) :
    |dirProj p q x| ≤ 1 := by
  rw [abs_le]
  have he : (dirProj p q x)^2+(p*Real.sin x-q*Real.cos x)^2 = 1 := by
    unfold dirProj
    calc
      _ = (p^2+q^2)*(Real.sin x^2+Real.cos x^2) := by ring
      _ = 1 := by rw [h,Real.sin_sq_add_cos_sq,one_mul]
  constructor
  · by_contra! hh
    nlinarith only [he,sq_nonneg (p*Real.sin x-q*Real.cos x),
      mul_pos (sub_pos.mpr hh) (show 0 < 1-dirProj p q x by linarith)]
  · by_contra! hh
    nlinarith only [he,sq_nonneg (p*Real.sin x-q*Real.cos x),
      mul_pos (sub_pos.mpr hh) (show 0 < dirProj p q x+1 by linarith)]

private theorem dirProj_convex {p q : ℝ} (hpq : p^2+q^2=1) :
    ConvexOn ℝ Set.univ (fun x => dirProj p q x+x^2/2) := by
  let F : ℝ → ℝ := fun x => dirProj p q x+x^2/2
  let G : ℝ → ℝ := fun x => p*(-Real.sin x)+q*Real.cos x+x
  have hF (x : ℝ) : HasDerivAt F (G x) x := by
    have h := (((Real.hasDerivAt_cos x).const_mul p).add
      ((Real.hasDerivAt_sin x).const_mul q)).add (((hasDerivAt_pow 2 x)).div_const 2)
    convert h using 1
    all_goals first | rfl | (funext y; rfl) | (simp [G])
  have hG (x : ℝ) : HasDerivAt G (1-dirProj p q x) x := by
    have h := ((((Real.hasDerivAt_sin x).neg).const_mul p).add
      ((Real.hasDerivAt_cos x).const_mul q)).add (hasDerivAt_id x)
    convert h using 1
    all_goals first | rfl | (funext y; rfl) | (simp [dirProj]; ring)
  have hderiv : deriv F = G := funext (fun x => (hF x).deriv)
  refine convexOn_of_deriv2_nonneg' convex_univ (fun x _ => (hF x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [hderiv]
    exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv F) x
    rw [hderiv,(hG x).deriv]
    exact sub_nonneg.mpr ((abs_le.mp (dirProj_abs hpq x)).2)

/-- A certified common window cap for all rational unit directions. Endpoint
Taylor enclosures plus a quadratic remainder avoid atan and avoid O(2^-B)
Lipschitz loss when optimizing the manuscript thresholds. -/
theorem dirProj_endpoint_cap {p q : ℝ} (hpq : p^2+q^2=1)
    {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    dirProj p q x ≤ max (dirProj p q a) (dirProj p q b) + (b-a)^2/8 := by
  by_cases he : a=b
  · have hx := le_antisymm (hb.trans he.ge) ha
    simp [hx,he]
  have hab : a<b := (ha.trans hb).lt_of_ne he
  let t : ℝ := (x-a)/(b-a)
  have hden : 0 < b-a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hb a)
  have hxt : (1-t)*a+t*b = x := by
    have h := (div_mul_cancel₀ (x-a) hden.ne' : t*(b-a)=x-a)
    nlinarith only [h]
  have h := (dirProj_convex hpq).2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr ht1) ht0 (by ring : 1-t+t=1)
  simp only [smul_eq_mul,hxt] at h
  have hw : (1-t)*a^2/2+t*b^2/2 = x^2/2+(t*(1-t))*(b-a)^2/2 := by
    rw [← hxt]
    ring
  have hmax : (1-t)*dirProj p q a+t*dirProj p q b ≤ max (dirProj p q a) (dirProj p q b) := by
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (dirProj p q a) (dirProj p q b)) (sub_nonneg.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (dirProj p q a) (dirProj p q b)) ht0
    nlinarith only [h₁,h₂]
  have hq : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hs := mul_le_mul_of_nonneg_right hq (show 0 ≤ (b-a)^2/2 by positivity)
  nlinarith only [h,hw,hmax,hs]

#print axioms dirProj_endpoint_cap
end GBLinnikTransfer
