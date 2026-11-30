import GBLinnikDir6RoundedRangeLink
import GBLinnikDir6HighNumerics
import GBLinnikPureDir7PowerCap
import GBLinnikShortGateFreeCommon

open Finset MeasureTheory Set
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikWeights
open GBLinnikWeilExpCertificate
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def direction : Fin 28 := ⟨6,by decide⟩
def p : ℚ := 4/5
def q : ℚ := 3/5

lemma prob6_exact : probabilityWeight direction = (3/1411:ℝ) := by
  norm_num [direction,probabilityWeight,probabilityWeightQ,weightNumerators]

private theorem n2eq (w : List ℕ) : w2 w = w.map (powWeight 1) := by
  unfold w2 powWeight
  congr 1
  ext a
  unfold up GBLinnikPureDir7.FP.ceilDiv
  norm_num [pow_two,pow_succ,GBLinnikDir6.scale,GBLinnikGateFree.scale, mul_assoc]

private theorem n3eq (w : List ℕ) : w3 w = w.map (powWeight 2) := by
  rfl

theorem high_moment {t : ℚ} {w caps : List ℕ}
    (ht0 : 0 ≤ t) (ht : t ≤ 16)
    (hw : rawCap 11 p q (t/3) w) (hwL : w.length=4096)
    (hR : rangeCheck 11 82 caps w (w2 w) (w3 w)=true)
    (j : ℕ) (hj : j<caps.length) :
    moment p q t (82+j) ≤ (caps[j]:ℝ) := by
  have h1 : cap 11 p q (t/3) w :=
    cap_fp_sound (by decide) (by norm_num [p,q]) (by linarith) (by linarith) hw
  have h2 := cap_pow h1 hwL 1
  have h3 := cap_pow h1 hwL 2
  have ha : ((1+1:ℕ):ℚ)*(t/3)=2*t/3 := by push_cast; ring
  have hb : ((2+1:ℕ):ℚ)*(t/3)=t := by push_cast; ring
  rw [ha,←n2eq] at h2
  rw [hb,←n3eq] at h3
  apply rounded_moment ⟨h1,hwL⟩ ⟨h2,by simp [w2,hwL]⟩ ⟨h3,by simp [w3,hwL]⟩
  exact rounded_range_check hR hj

def cmp (U A : ℕ) (x e : ℚ) : Prop :=
  0 ≤ x ∧ (A:ℚ)/10^11 ≤ qSum (x/128) 24 ∧
  (U:ℚ)*1411*(10^11:ℚ)^128 ≤ 3*e*(A:ℚ)^128

instance (U A : ℕ) (x e : ℚ) : Decidable (cmp U A x e) := by unfold cmp; infer_instance

private lemma coefficient_algebra {U E A D : ℝ} (hD : 0<D)
    (h : U*1411*D ≤ 3*E*A) : U ≤ E*(3/1411)*(A/D) := by
  rw [←mul_div_assoc]
  apply (le_div_iff₀ hD).mpr
  calc
    U*D = (U*1411*D)/1411 := by ring
    _ ≤ (3*E*A)/1411 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

theorem coefficient {U A : ℕ} {x e : ℚ} (he : 0≤e) (h : cmp U A x e) :
    (U:ℝ)*Real.exp (-(x:ℝ)) ≤ (e:ℝ)*probabilityWeight direction := by
  rw [prob6_exact]
  obtain ⟨hx,hA,hC⟩ := h
  have hz : 0≤(x:ℝ)/128 := by exact_mod_cast (div_nonneg hx (by positivity))
  have hR : (A:ℝ)/10^11 ≤ Real.exp ((x:ℝ)/128) := by
    have ha : (A:ℝ)/10^11 ≤ (qSum (x/128) 24:ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hA
    exact ha.trans (by
      rw [sum_cast]
      push_cast
      exact Real.sum_le_exp_of_nonneg hz 24)
  have hP := pow_le_pow_left₀ (by positivity : 0≤(A:ℝ)/10^11) hR 128
  rw [←Real.exp_nat_mul] at hP
  rw [show ((128:ℕ):ℝ)*((x:ℝ)/128)=(x:ℝ) by norm_num <;> ring] at hP
  have hF : (U:ℝ) ≤ (e:ℝ)*(3/1411)*((A:ℝ)/10^11)^128 := by
    rw [div_pow]
    apply coefficient_algebra (by positivity)
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hC
  have hG := hF.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have hh := mul_le_mul_of_nonneg_right hG (Real.exp_pos (-(x:ℝ))).le
  rwa [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hh

theorem high_probability {N K U A : ℕ} {t e : ℚ} (r : Layer) (R : ℝ) (M : Set ℝ)
    (hK : 4 ≤ K) (hL : slab N=K) (ht : 0<t) (he : 0≤e)
    (hPhase : GBLinnikShortDirection.coeffs t (K-4) =
      List.ofFn (fun i : Fin K => t*GBLinnikShortDirection.wfQ K (i.val+1)))
    (hM : moment p q t (K-4) ≤ (U:ℝ))
    (hC : cmp U A (t*((K-2:ℕ):ℚ)*(r.hs direction).c) e) :
    (volume ((Ioc (-R) (1-R) \ M) ∩ directionBad N r direction)).toReal ≤
      (e:ℝ)*probabilityWeight direction := by
  have hT : 0 < (t:ℝ)*((K-2:ℕ):ℝ) := by
    exact mul_pos (by exact_mod_cast ht) (by exact_mod_cast (show 0<K-2 by omega))
  apply direction_probability_of_moment _ _ _ _ _ _ _ _ hT
  · apply GBLinnikShortDirection.actual_minor_moment p q t direction hPhase N hL hK r R M _ _ hM
    · norm_num [direction,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,p]
    · norm_num [direction,Layer.hs,GBLinnikPolygon.Rational.RH.real,normals,q]
  · have hh := coefficient he hC
    push_cast at hh
    have hc : (((r.hs direction).c:ℚ):ℝ)=(r.hs direction).real.c := rfl
    rw [hc] at hh
    rw [show -((t:ℝ)*((K-2:ℕ):ℝ)*(r.hs direction).real.c) =
      (-((t:ℝ)*((K-2:ℕ):ℝ)))*(r.hs direction).real.c by ring] at hh
    exact hh

end GBLinnikDir6
#print axioms GBLinnikDir6.high_probability
