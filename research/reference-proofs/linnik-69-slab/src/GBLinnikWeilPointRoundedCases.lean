import GBLinnikWeilPointCases

open Set
namespace GBLinnikWeilPointRoundedCases
open GBLinnikWeilPointData GBLinnikWeilTanhCertificate GBLinnikWeilAtanCertificate
open GBLinnikWeilJointShape GBLinnikWeilEndpoint GBLinnikWeilOptimizer GBLinnikWeilFastExp

def angleLo (u : ℚ) : ℚ := down ((GBLinnikWeilAtanCertificate.bounds piLo piHi 12 u).1)
def angleHi (u : ℚ) : ℚ := up ((GBLinnikWeilAtanCertificate.bounds piLo piHi 12 u).2)
def sxl (T u : ℚ) : ℚ := -2*(T*angleHi u)
def sxh (T u : ℚ) : ℚ := -2*(T*angleLo u)
def sL (T u : ℚ) : ℚ := down (PointUpper.lower (sxl T u))
def sH (T u : ℚ) : ℚ := up (PointUpper.upper (sxh T u))
def fLo (T u : ℚ) : ℚ := 2*T*((1-sH T u)/(1+sH T u))-u
def fHi (T u : ℚ) : ℚ := 2*T*((1-sL T u)/(1+sL T u))-u
def fastSign (T u : ℚ) : Prop :=
  0 ≤ T ∧ 0 ≤ u ∧ sxl T u ≤ 32 ∧ sxh T u ≤ 32 ∧ 0 ≤ sL T u
instance (T u : ℚ) : Decidable (fastSign T u) := by unfold fastSign; infer_instance

theorem rounded_sign {T u : ℚ} (h : fastSign T u) :
    (fLo T u:ℝ) ≤ F (T:ℝ) (u:ℝ) ∧ F (T:ℝ) (u:ℝ) ≤ (fHi T u:ℝ) := by
  obtain ⟨hT,hu,hxl,hxu,hl⟩ := h
  have h := grid_point_bound (x:=u) (l:=angleLo u) (h:=angleHi u) hu 12 (down_le _) (le_up _)
  have hL := exp_lower_wide hxl (show sL T u ≤ _ from down_le _)
  have hH := exp_upper_wide hxu (show _ ≤ sH T u from le_up _)
  have ht : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  have hl' : 0 ≤ (sL T u:ℝ) := by exact_mod_cast hl
  have ha := mul_le_mul_of_nonneg_left h.1 ht
  have ha' := mul_le_mul_of_nonneg_left h.2 ht
  have hs := sign_box (u:=(u:ℝ)) ht ha ha' hl'
    (by simpa [sxl] using hL) (by simpa [sxh] using hH)
  simpa only [F,fLo,fHi,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,
    Rat.cast_ofNat] using hs

def maxCases (U T : ℚ) (p : PointUpper) : Prop :=
  (p.a = 0 ∧ p.b = 0 ∧ 2*T^2 ≤ 1) ∨
  (p.a = U ∧ p.b = U ∧ 4 ≤ T ∧ U/2+2 ≤ T) ∨
  (0 < T ∧ p.b ≤ U ∧
    (p.a = 0 ∨ (fastSign T p.a ∧ 0 ≤ fLo T p.a)) ∧
    (p.b = U ∨ (0 < p.b ∧ fastSign T p.b ∧ fHi T p.b ≤ 0)))

instance (U T : ℚ) (p : PointUpper) : Decidable (maxCases U T p) := by
  unfold maxCases
  infer_instance

theorem checked_upper {U T : ℚ} {p : PointUpper} (hU : 0 ≤ U)
    (hd : PointUpper.checks T p) (hc : maxCases U T p) :
    maxJoint (U:ℝ) (T:ℝ) ≤ (p.output:ℝ) := by
  have hU' : 0 ≤ (U:ℝ) := by exact_mod_cast hU
  have hT' : 0 ≤ (T:ℝ) := by exact_mod_cast hd.1
  have ha : 0 ≤ (p.a:ℝ) := by exact_mod_cast hd.2.1
  have hab : (p.a:ℝ) ≤ (p.b:ℝ) := by exact_mod_cast hd.2.2.1
  apply PointUpper.bound hd
  rcases hc with ⟨a0,b0,hTs⟩ | ⟨aU,bU,hTl,hTu⟩ | ⟨hT,hb,hF,hE⟩
  · have h := small_T_zero_max hT' (by exact_mod_cast hTs) hU'
    exact ⟨0,by simp [a0,b0],h⟩
  · have h := verifier_maxJoint_eq (T:=(T:ℝ)) hU' (by exact_mod_cast hTl) (by exact_mod_cast hTu)
    exact ⟨U,by simp [aU,bU],h⟩
  · apply maximizing_bracket (by exact_mod_cast hT) ha hab (by exact_mod_cast hb)
    · rcases hF with h | ⟨h,hf⟩
      · simp [h,F]
      · exact (by exact_mod_cast hf : (0:ℝ) ≤ (fLo T p.a:ℝ)).trans (rounded_sign h).1
    · rcases hE with h | ⟨hp,hs,hf⟩
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr ⟨by exact_mod_cast hp,
          (rounded_sign hs).2.trans (by exact_mod_cast hf)⟩

#print axioms checked_upper
end GBLinnikWeilPointRoundedCases
