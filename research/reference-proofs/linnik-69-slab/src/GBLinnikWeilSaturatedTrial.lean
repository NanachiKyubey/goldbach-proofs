import GBLinnikWeilLastTrial
import GBLinnikWeilNatLatticeExp
open Set
namespace GBLinnikWeilSaturatedTrial
open GBLinnikWeilLastTrial (sqrtHi sqrtHi_sq S)
open GBLinnikWeilLatticeExp GBLinnikWeilFastExp GBLinnikWeilNatLatticeExp
open GBLinnikWeilPointData GBLinnikWeilTailMassNumerical
open GBLinnikWeilAtanCertificate GBLinnikWeilBracketEnclosure GBLinnikWeilJointShape
open GBLinnikWeilOrdinate

def U : ℚ := 18/5
def gridScale : ℚ := 2700
def idx (T : ℚ) : ℕ := ⌈T*gridScale⌉₊
def atanL (flag : Bool) : ℚ := if flag then 1.2998494764564 else 0
def atanH (flag : Bool) : ℚ := if flag then 1.2998494764566 else 0
def amplitude (flag : Bool) : ℚ := if flag then 0.51734308 else 1
def uval (flag : Bool) : ℚ := if flag then U else 0
def tPlus (T : ℚ) (b : Bool) := -(piHi/2-atanL b)*T
def tMinus (T : ℚ) (b : Bool) := -(piHi/2+atanH b)*T
def tDen (T : ℚ) := -2*piLo*T
def coeffPlus (b : Bool) := tPlus (1/gridScale) b
def coeffMinus (b : Bool) := tMinus (1/gridScale) b
def coeffDen := tDen (1/gridScale)

theorem atan_both (flag : Bool) :
    (atanL flag:ℝ) ≤ Real.arctan (uval flag:ℝ) ∧ Real.arctan (uval flag:ℝ) ≤ (atanH flag:ℝ) := by
  cases flag
  · simp [atanL,atanH,uval]
  · exact grid_point_bound (x:=U) (l:=1.2998494764564) (h:=1.2998494764566)
      (by decide +kernel) 12 (by decide +kernel) (by decide +kernel)

def basisInt (i : ℕ) : ℕ × ℕ :=
  ([⟨999418392681,999418392881⟩, ⟨999899654249,999899654449⟩, ⟨999418392681,999418392881⟩, ⟨998937362749,998937362949⟩, ⟨997675599841,997675600041⟩] : List (ℕ×ℕ))[i]?.getD (0,0)
def basis (i : ℕ) : ℚ × ℚ := denormal (basisInt i)
def coeff (i : ℕ) : ℚ :=
  [coeffPlus false,coeffPlus true,coeffMinus false,coeffMinus true,coeffDen][i]?.getD 0
def casesOK (i : ℕ) : Prop :=
  let v := coeff i
  let pr := basis i
  0 ≤ pr.1 ∧ |v| ≤ 32 ∧ pr.1 ≤ (GBLinnikWeilFastExp.bounds v).1 ∧
    (GBLinnikWeilFastExp.bounds v).2 ≤ pr.2
instance (i : ℕ) : Decidable (casesOK i) := by unfold casesOK; infer_instance
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked_cases : ∀ i ∈ Finset.range 5, casesOK i := by decide +kernel

theorem powers (i n : ℕ) (hi : i < 5) :
    0 ≤ (denormal (powNat (basisInt i) n)).1 ∧
      ((denormal (powNat (basisInt i) n)).1:ℝ) ≤ Real.exp (n*(coeff i:ℝ)) ∧
      Real.exp (n*(coeff i:ℝ)) ≤ ((denormal (powNat (basisInt i) n)).2:ℝ) := by
  obtain ⟨h0,h,hl,hu⟩ := checked_cases i (Finset.mem_range.mpr hi)
  have H := GBLinnikWeilFastExp.bounds_spec h
  have hL := ((Rat.cast_le (K:=ℝ)).mpr hl).trans H.1
  have hU := H.2.trans ((Rat.cast_le (K:=ℝ)).mpr hu)
  rw [powNat_eq]
  simpa only [Real.exp_nat_mul,basis] using powOut_spec h0 hL hU n

def plus (b : Bool) (n : ℕ) := (denormal (powNat (basisInt (if b then 1 else 0)) n)).1
def minus (b : Bool) (n : ℕ) := (denormal (powNat (basisInt (if b then 3 else 2)) n)).1
def denHi (n : ℕ) := (denormal (powNat (basisInt 4) n)).2
def eval (n : ℕ) (b : Bool) : ℚ :=
  down (amplitude b * (plus b n+minus b n)/sqrtHi (1+denHi n))
def trial (T : ℚ) : ℚ := max 0 (max (eval (idx T) false) (eval (idx T) true))

theorem nth_plus (b : Bool) (n : ℕ) : 0 ≤ plus b n ∧
    (plus b n:ℝ) ≤ Real.exp (-(piHi/2-atanL b:ℚ)*((n:ℝ)/(gridScale:ℝ))) := by
  cases b
  · obtain ⟨h0,h,_⟩ := powers 0 n (by decide)
    refine ⟨h0,h.trans_eq ?_⟩
    congr 1
    simp [coeff,coeffPlus,tPlus]
    ring
  · obtain ⟨h0,h,_⟩ := powers 1 n (by decide)
    refine ⟨h0,h.trans_eq ?_⟩
    congr 1
    simp [coeff,coeffPlus,tPlus]
    ring

theorem nth_minus (b : Bool) (n : ℕ) : 0 ≤ minus b n ∧
    (minus b n:ℝ) ≤ Real.exp (-(piHi/2+atanH b:ℚ)*((n:ℝ)/(gridScale:ℝ))) := by
  cases b
  · obtain ⟨h0,h,_⟩ := powers 2 n (by decide)
    refine ⟨h0,h.trans_eq ?_⟩
    congr 1
    simp [coeff,coeffMinus,tMinus]
    ring
  · obtain ⟨h0,h,_⟩ := powers 3 n (by decide)
    refine ⟨h0,h.trans_eq ?_⟩
    congr 1
    simp [coeff,coeffMinus,tMinus]
    ring

theorem nth_den (n : ℕ) : Real.exp (-2*(piLo:ℝ)*((n:ℝ)/(gridScale:ℝ))) ≤ (denHi n:ℝ) := by
  apply le_trans _ (powers 4 n (by decide)).2.2
  apply le_of_eq
  congr 1
  simp [coeff,coeffDen,tDen]
  ring

theorem eval_bound (n : ℕ) (b : Bool) :
    (eval n b:ℝ) ≤ maxJoint (U:ℝ) ((n:ℝ)/(gridScale:ℝ)) := by
  have ht : 0 ≤ (n:ℝ)/(gridScale:ℝ) := by norm_num [gridScale]; positivity
  have hP := nth_plus b n
  have hM := nth_minus b n
  have hD := nth_den n
  have hn := numerator_lower ht (atan_both b).1 (atan_both b).2 piH (by exact_mod_cast hP.2)
    (by exact_mod_cast hM.2)
  have hden : 0 ≤ denHi n := by exact_mod_cast (Real.exp_nonneg _).trans hD
  have hq : 0 ≤ sqrtHi (1+denHi n) := by unfold sqrtHi; norm_num [S]; positivity
  have hd := denominator_upper (D:=(sqrtHi (1+denHi n):ℝ)) ht piL hD (by exact_mod_cast hq)
    (by exact_mod_cast sqrtHi_sq (add_nonneg (by norm_num : (0:ℚ) ≤ 1) hden))
  have hB : 0 ≤ (uval b:ℝ) := by cases b <;> norm_num [uval,U]
  have hBU : (uval b:ℝ) ≤ (U:ℝ) := by cases b <;> norm_num [uval,U]
  have hA : 0 ≤ (amplitude b:ℝ) := by cases b <;> norm_num [amplitude]
  have hA4 : (amplitude b:ℝ)^4*(1+(uval b:ℝ)^2) ≤ 1 := by
    cases b <;> norm_num [amplitude,uval,U]
  have hF := joint_lower_point hB hBU hA hA4 hn (by exact_mod_cast add_nonneg hP.1 hM.1) hd
  have hh := (Rat.cast_le (K:=ℝ)).mpr (down_le (amplitude b * (plus b n+minus b n)/sqrtHi (1+denHi n)))
  push_cast at hh
  exact hh.trans hF

theorem trial_fast_spec {T : ℚ} (hT : 0 ≤ T) : (trial T:ℝ) ≤ maxJoint (U:ℝ) (T:ℝ) := by
  have ht : (T:ℝ) ≤ (idx T:ℝ)/(gridScale:ℝ) := by
    apply (le_div_iff₀ (by norm_num [gridScale])).2
    exact_mod_cast (Nat.le_ceil (T*gridScale))
  have h0 : 0 ≤ (T:ℝ) := by exact_mod_cast hT
  have hi := maxJoint_antitone (U:=(U:ℝ)) (by norm_num [U])
    (mem_Ici.mpr h0) (mem_Ici.mpr (h0.trans ht)) ht
  unfold trial
  rw [Rat.cast_max,Rat.cast_max,Rat.cast_zero]
  have h := joint_le_maxJoint (U:=(U:ℝ)) (T:=(T:ℝ)) (u:=0) le_rfl (by norm_num [U])
  exact max_le ((show 0 ≤ GBLinnikWeilEndpoint.joint (T:ℝ) 0 by
    unfold GBLinnikWeilEndpoint.joint; positivity).trans h)
    (max_le ((eval_bound _ false).trans hi) ((eval_bound _ true).trans hi))

#print axioms trial_fast_spec
end GBLinnikWeilSaturatedTrial
