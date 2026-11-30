import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open Set MeasureTheory
noncomputable section
namespace GBLinnikSelbergMellinIBP

def f (δ u : ℝ) : ℂ :=
  (Real.sin (Real.pi * u)^2 * Real.sin (Real.pi * (u+δ))^2 : ℝ)

def f1 (δ u : ℝ) : ℂ :=
  (Real.pi * Real.sin (2*Real.pi*u) * Real.sin (Real.pi*(u+δ))^2 +
    Real.pi * Real.sin (2*Real.pi*(u+δ)) * Real.sin (Real.pi*u)^2 : ℝ)

lemma f_deriv (δ u : ℝ) : HasDerivAt (f δ) (f1 δ u) u := by
  have h (v : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (Real.pi*(t+v))^2)
      (Real.pi*Real.sin (2*Real.pi*(u+v))) u := by
    have he := (((hasDerivAt_id u).add_const v).const_mul Real.pi).sin.pow 2
    simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at he
    convert he using 1
    rw [show 2*Real.pi*(u+v) = 2*(Real.pi*(u+v)) by ring, Real.sin_two_mul]
    ring
  have h0 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi*t)^2)
      (Real.pi*Real.sin (2*Real.pi*u)) u := by simpa using h 0
  convert ((h0.mul (h δ)).ofReal_comp) using 1
  · rfl
  · unfold f1
    push_cast
    ring

lemma endpoints (δ : ℝ) : f δ 0 = 0 ∧ f δ (1-δ) = 0 ∧
    f1 δ 0 = 0 ∧ f1 δ (1-δ) = 0 := by
  have e : 1-δ+δ=1 := by ring
  have h : Real.sin (2*Real.pi) = 0 := by rw [Real.sin_two_mul, Real.sin_pi]; ring
  simp [f,f1,e,Real.sin_pi,h]

def pw (s : ℂ) (u : ℝ) : ℂ := (u:ℂ)^s

theorem truncated_ibp {a b : ℝ} (ha : 0<a) (hab : a≤b) {s : ℂ} (hs : s≠0)
    {g g' : ℝ → ℂ} (hg : ContinuousOn g (Icc a b))
    (hd : ∀ u ∈ Icc a b, HasDerivAt g (g' u) u)
    (hgi : IntervalIntegrable g' volume a b) :
    s * (∫ u in a..b, g u * pw (s-1) u) =
      g b * pw s b - g a * pw s a - ∫ u in a..b, g' u * pw s u := by
  have hP (t : ℂ) : ContinuousOn (pw t) (Icc a b) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    by_cases ht : t = 0
    · subst t
      have hz : pw 0 = fun _ => 1 := funext fun x => Complex.cpow_zero (x:ℂ)
      rw [hz]
      exact continuousAt_const
    · exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (ha.trans_le hu.1)) ht).continuousAt
  have hmem (u : ℝ) (hu : u ∈ Ioo (min a b) (max a b)) : u ∈ Icc a b := by
    have hv : u ∈ Ioo a b := by simpa [min_eq_left hab,max_eq_right hab] using hu
    exact ⟨hv.1.le,hv.2.le⟩
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=a) (b:=b) (v:=pw s) (by rwa [uIcc_of_le hab]) (by simpa [uIcc_of_le hab] using hP s)
    (fun u hu => hd u (hmem u hu))
    (fun u hu => hasDerivAt_ofReal_cpow_const
      (ne_of_gt (ha.trans_le (hmem u hu).1)) hs)
    hgi ((continuousOn_const.mul (hP (s-1))).intervalIntegrable_of_Icc hab)
  have eqn (u : ℝ) : g u * (s * (u:ℂ)^(s-1)) = s * (g u * pw (s-1) u) := by unfold pw; ring
  simpa only [eqn, intervalIntegral.integral_const_mul] using hi
def f2 (δ u : ℝ) : ℂ :=
  (2*Real.pi^2*(Real.cos (2*Real.pi*u)*Real.sin (Real.pi*(u+δ))^2 +
    Real.sin (2*Real.pi*u)*Real.sin (2*Real.pi*(u+δ)) +
    Real.cos (2*Real.pi*(u+δ))*Real.sin (Real.pi*u)^2) : ℝ)

lemma f1_deriv (δ u : ℝ) : HasDerivAt (f1 δ) (f2 δ u) u := by
  have h (v : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (Real.pi*(t+v))^2)
      (Real.pi*Real.sin (2*Real.pi*(u+v))) u := by
    have he := (((hasDerivAt_id u).add_const v).const_mul Real.pi).sin.pow 2
    simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one] at he
    convert he using 1
    rw [show 2*Real.pi*(u+v) = 2*(Real.pi*(u+v)) by ring, Real.sin_two_mul]
    ring
  have h0 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi*t)^2)
      (Real.pi*Real.sin (2*Real.pi*u)) u := by simpa using h 0
  have k (v : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (2*Real.pi*(t+v)))
      (2*Real.pi*Real.cos (2*Real.pi*(u+v))) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).add_const v).const_mul (2*Real.pi)).sin
  have k0 : HasDerivAt (fun t : ℝ => Real.sin (2*Real.pi*t))
      (2*Real.pi*Real.cos (2*Real.pi*u)) u := by simpa using k 0
  convert ((((k0.const_mul Real.pi).mul (h δ)).add (( (k δ).const_mul Real.pi).mul h0)).ofReal_comp) using 1
  · rfl
  · unfold f2
    push_cast
    ring

theorem two_truncated_ibp {a δ : ℝ} (ha : 0<a) (hab : a≤1-δ)
    {s : ℂ} (hs : s≠0) (hs1 : s+1≠0) :
    (s*(s+1)) * (∫ u in a..(1-δ), f δ u * pw (s-1) u) =
      (∫ u in a..(1-δ), f2 δ u * pw (s+1) u) -
        (s+1) * f δ a * pw s a + f1 δ a * pw (s+1) a := by
  have h0 : Continuous (f δ) := by unfold f; fun_prop
  have h1 : Continuous (f1 δ) := by unfold f1; fun_prop
  have h2 : Continuous (f2 δ) := by unfold f2; fun_prop
  have hfirst := truncated_ibp ha hab hs h0.continuousOn (fun u _ => f_deriv δ u)
    (h1.intervalIntegrable a (1-δ))
  have hsecond := truncated_ibp ha hab hs1 h1.continuousOn (fun u _ => f1_deriv δ u)
    (h2.intervalIntegrable a (1-δ))
  rw [show s+1-1=s by ring] at hsecond
  obtain ⟨_, hf, _, hf1⟩ := endpoints δ
  simp only [hf, hf1, zero_mul, zero_sub] at hfirst hsecond
  linear_combination (s+1)*hfirst - hsecond

theorem ibp_zero {b : ℝ} (hb : 0≤b) {s : ℂ} (hs : 0<s.re)
    {g g' : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 b))
    (hd : ∀ u ∈ Icc 0 b, HasDerivAt g (g' u) u)
    (hgi : IntervalIntegrable g' volume 0 b) :
    s * (∫ u in (0:ℝ)..b, g u * pw (s-1) u) =
      g b * pw s b - ∫ u in (0:ℝ)..b, g' u * pw s u := by
  have hsn : s ≠ 0 := by rintro rfl; simp at hs
  have hcont : Continuous (pw s) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      Complex.continuousAt_ofReal_cpow_const x s (.inl hs)
  have hpow : IntervalIntegrable (pw (s-1)) volume 0 b := by
    apply intervalIntegral.intervalIntegrable_cpow'
    simpa [Complex.sub_re] using (show -1 < s.re - 1 by linarith)
  have hmem (u : ℝ) (hu : u ∈ Ioo (min 0 b) (max 0 b)) : u ∈ Ioo 0 b := by
    simpa [min_eq_left hb, max_eq_right hb] using hu
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(0:ℝ)) (b:=b) (v:=pw s) (by rwa [uIcc_of_le hb]) hcont.continuousOn
    (fun u hu => hd u ⟨(hmem u hu).1.le,(hmem u hu).2.le⟩)
    (fun u hu => hasDerivAt_ofReal_cpow_const (ne_of_gt (hmem u hu).1) hsn)
    hgi (hpow.const_mul s)
  have eqn (u : ℝ) : g u * (s * (u:ℂ)^(s-1)) = s * (g u * pw (s-1) u) := by unfold pw; ring
  have hz : pw s 0 = 0 := by simpa [pw] using Complex.zero_cpow hsn
  simpa only [eqn, intervalIntegral.integral_const_mul, hz, mul_zero, sub_zero] using hi

theorem two_ibp {δ : ℝ} (hδ : δ≤1) {s : ℂ} (hs : 0<s.re) :
    (s*(s+1)) * (∫ u in (0:ℝ)..(1-δ), f δ u * pw (s-1) u) =
      (∫ u in (0:ℝ)..(1-δ), f2 δ u * pw (s+1) u) := by
  have hb : 0≤1-δ := by linarith
  have hsp : 0 < (s+1).re := by simp [Complex.add_re]; linarith
  have h0 : Continuous (f δ) := by unfold f; fun_prop
  have h1 : Continuous (f1 δ) := by unfold f1; fun_prop
  have h2 : Continuous (f2 δ) := by unfold f2; fun_prop
  have hfirst := ibp_zero hb hs h0.continuousOn (fun u _ => f_deriv δ u)
    (h1.intervalIntegrable 0 (1-δ))
  have hsecond := ibp_zero hb hsp h1.continuousOn (fun u _ => f1_deriv δ u)
    (h2.intervalIntegrable 0 (1-δ))
  rw [show s+1-1=s by ring] at hsecond
  obtain ⟨_, hf, _, hf1⟩ := endpoints δ
  simp only [hf, hf1, zero_mul, zero_sub] at hfirst hsecond
  linear_combination (s+1)*hfirst - hsecond

def mellin (δ : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (0:ℝ)..(1-δ), f δ u * pw (s-1) u

def moment (δ : ℝ) (g : ℝ → ℂ) (σ : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..(1-δ), ‖g u‖ * u^σ

lemma norm_integral_le_moment {δ : ℝ} (hδ : δ≤1) (g : ℝ → ℂ) (s : ℂ) :
    ‖∫ u in (0:ℝ)..(1-δ), g u * pw s u‖ ≤ moment δ g s.re := by
  have hb : 0≤1-δ := by linarith
  refine (intervalIntegral.norm_integral_le_integral_norm hb).trans_eq ?_
  apply intervalIntegral.integral_congr_Ioo_of_le hb
  intro u hu
  dsimp only
  rw [norm_mul, pw, Complex.norm_cpow_eq_rpow_re_of_pos hu.1]

theorem mellin_envelope {δ : ℝ} (hδ : δ≤1) {s : ℂ} (hs : 0<s.re) :
    ‖mellin δ s‖ ≤
      min (moment δ (f δ) (s.re-1))
      (min (moment δ (f1 δ) s.re / ‖s‖)
        (moment δ (f2 δ) (s.re+1) / (‖s‖*‖s+1‖))) := by
  have hb : 0≤1-δ := by linarith
  have hsn : s ≠ 0 := by rintro rfl; simp at hs
  have hsp : 0<(s+1).re := by simp [Complex.add_re]; linarith
  have hspn : s+1 ≠ 0 := by intro h; rw [h] at hsp; simp at hsp
  have h0 : Continuous (f δ) := by unfold f; fun_prop
  have h1 : Continuous (f1 δ) := by unfold f1; fun_prop
  have he1 := ibp_zero hb hs h0.continuousOn (fun u _ => f_deriv δ u)
    (h1.intervalIntegrable 0 (1-δ))
  obtain ⟨_, hf, _⟩ := endpoints δ
  simp only [hf, zero_mul, zero_sub] at he1
  change s * mellin δ s = _ at he1
  have he2 := two_ibp hδ hs
  change (s*(s+1))*mellin δ s = _ at he2
  apply le_min
  · simpa [mellin, Complex.sub_re] using norm_integral_le_moment hδ (f δ) (s-1)
  apply le_min
  · apply (le_div_iff₀ (norm_pos_iff.mpr hsn)).mpr
    rw [mul_comm, ← norm_mul, he1, norm_neg]
    exact norm_integral_le_moment hδ (f1 δ) s
  · apply (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hsn) (norm_pos_iff.mpr hspn))).mpr
    rw [mul_comm, ← norm_mul, ← norm_mul, he2]
    simpa [Complex.add_re] using norm_integral_le_moment hδ (f2 δ) (s+1)

end GBLinnikSelbergMellinIBP
#print axioms GBLinnikSelbergMellinIBP.truncated_ibp

#print axioms GBLinnikSelbergMellinIBP.two_truncated_ibp

#print axioms GBLinnikSelbergMellinIBP.two_ibp

#print axioms GBLinnikSelbergMellinIBP.mellin_envelope
