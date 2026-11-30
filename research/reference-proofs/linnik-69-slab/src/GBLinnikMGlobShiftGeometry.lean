import GBLinnikMGlobSelection

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section

def shiftCut (N : ℕ) : ℝ := (N:ℝ)/(16*Qglob N^2)
def shifted (N : ℕ) (θ v : ℝ) : ℝ := θ+v/(N:ℝ)

lemma physical_positive {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) : 0 < Yof N :=
  (by norm_num : (0:ℝ)<10^22).trans_le (GBLinnikCentralPrincipalGamma.physical_threshold hN)

lemma N_pos_real {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) : 0 < (N:ℝ) := by
  exact_mod_cast (Nat.zero_le _).trans_lt hN

lemma Qglob_pos {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) : 0 < Qglob N := by
  have hY := physical_positive hN
  rw [Qglob_scale hY]
  positivity

theorem shift_abs_bound {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {v : ℝ} (hv : |v| ≤ shiftCut N) :
    |v/(N:ℝ)| ≤ 1/(16*Qglob N^2) := by
  have hn := N_pos_real hN
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  exact hv.trans_eq (by unfold shiftCut; ring)

theorem shifted_center_widen {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ v : ℝ} {r : ℚ} (hv : |v| ≤ shiftCut N) (hr : IsGlobal N (shifted N θ v) r) :
    |θ-(r:ℝ)| ≤ (5/(16*Qglob N))/(r.den:ℝ) := by
  have hq : 0<(r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hQ := Qglob_pos hN
  have hb := shift_abs_bound hN hv
  have hm : 1/(16*Qglob N^2) ≤ 1/(16*(r.den:ℝ)*Qglob N) := by
    apply one_div_le_one_div_of_le (by positivity)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr.1 (show 0≤(16:ℝ) by norm_num)) hQ.le
    simpa only [pow_two,mul_assoc] using h
  have hd := hr.2
  have ht := abs_sub_le θ (shifted N θ v) (r:ℝ)
  have hp : θ-shifted N θ v = -(v/(N:ℝ)) := by unfold shifted; ring
  rw [hp,abs_neg] at ht
  refine (ht.trans (add_le_add (hb.trans hm) hd)).trans_eq ?_
  field_simp
  <;> ring

/-- All active global poles in the full near convolution window use the same
rational center, even if the pole is off the unshifted cutoff at theta. -/
theorem shifted_global_unique {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N)
    {θ v w : ℝ} {r s : ℚ} (hv : |v| ≤ shiftCut N) (hw : |w| ≤ shiftCut N)
    (hr : IsGlobal N (shifted N θ v) r) (hs : IsGlobal N (shifted N θ w) s) : r=s := by
  have hQ := Qglob_pos hN
  apply LinnikArcGeometry.core_nonoverlap hr.1 hs.1
    (show 0 ≤ 5/(16*Qglob N) by positivity) ?_
    (shifted_center_widen hN hv hr) (shifted_center_widen hN hw hs)
  have he : 2*(5/(16*Qglob N))*Qglob N=(5/8:ℝ) := by field_simp <;> norm_num
  rw [he]
  norm_num

lemma pole_abs_le_Y {q : ℕ} [NeZero q] {Y : ℝ} (hY : 0≤Y) (β : ℝ) :
    ‖pole q Y β‖ ≤ Y := by
  have hφ : 1≤(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hb : 1/(q.totient:ℝ) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num) hφ).trans_eq (by norm_num)
  calc
    _ ≤ (1/(q.totient:ℝ))*(Y/‖poleArg Y β‖) := norm_pole_le hY
    _ ≤ 1*(Y/1) := mul_le_mul hb
      (div_le_div_of_nonneg_left hY (by norm_num) (poleArg_real_le _ _)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem global_abs_le_Y {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ : ℝ) :
    ‖globalPole N θ‖ ≤ Yof N := by
  have hY := (physical_positive hN).le
  by_cases h : ∃ r, IsGlobal N θ r
  · obtain ⟨r, hr⟩ := h
    letI : NeZero r.den := ⟨r.pos.ne'⟩
    rw [globalPole_eq hN hr]
    exact pole_abs_le_Y hY _
  · rw [globalPole_zero h,norm_zero]
    exact hY

theorem near_comparison {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (hMax : N≤2^143)
    {θ v w : ℝ} {r : ℚ} (hv : |v| ≤ shiftCut N) (hw : |w| ≤ shiftCut N)
    (hr : IsGlobal N (shifted N θ w) r) :
    ‖globalPole N (shifted N θ v) - centeredPole N (shifted N θ v) r‖ ≤
      (14:ℝ)*Qglob N/π := by
  have hQ := Qglob_pos hN
  by_cases h : ∃ s, IsGlobal N (shifted N θ v) s
  · obtain ⟨s, hs⟩ := h
    have he := shifted_global_unique hN hv hw hs hr
    rw [globalPole_eq hN hs,he,sub_self,norm_zero]
    positivity
  · rw [globalPole_zero h,zero_sub,norm_neg]
    letI : NeZero r.den := ⟨r.pos.ne'⟩
    have hd : 1/((r.den:ℝ)*(4*Qglob N)) ≤ |shifted N θ v-(r:ℝ)| := by
      rw [show (r.den:ℝ)*(4*Qglob N)=4*(r.den:ℝ)*Qglob N by ring]
      by_contra! hh
      exact h ⟨r,hr.1,hh.le⟩
    exact (shoulder_raw (physical_positive hN) (by positivity) hd
      (LinnikTotientBound.ratio_le_seven r.pos (global_modulus_cap hMax hr.1))).trans_eq (by ring)

theorem far_comparison {N : ℕ} (hN : (2^13-2)*2^61+4*10^18<N) (θ v : ℝ) (r : ℚ) :
    ‖globalPole N (shifted N θ v) - centeredPole N (shifted N θ v) r‖ ≤ 2*Yof N := by
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  exact (norm_sub_le _ _).trans ((add_le_add
    (global_abs_le_Y hN _) (pole_abs_le_Y (physical_positive hN).le _)).trans_eq (by ring))

#print axioms shifted_global_unique
#print axioms near_comparison
#print axioms far_comparison
end
end GBLinnikMGlobPointwise
