import GBLinnikMinorLocalLaplace
import GBLinnikMGlobPoleBridge
import Mathlib.Data.ZMod.Units

open Real
open scoped ArithmeticFunction
noncomputable section
namespace GBLinnikMinorGlobalPointwise
open GBLinnikMinorLocalLaplace GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
open GBLinnikMGlobPointwise GBLinnikMajorAnalyticCompletedZeros
open GBLinnikE2SignedGamma (Z)

def S (Y θ : ℝ) : ℂ :=
  ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n:ℂ) *
    Complex.exp (-((n:ℝ)/Y:ℝ) + 2*(π:ℂ)*Complex.I*(n:ℂ)*(θ:ℂ))

def numerator (r : ℚ) : ℕ := ((r.num:ℤ):ZMod r.den).val

theorem numerator_cast (r : ℚ) :
    (numerator r:ZMod r.den) = ((r.num:ℤ):ZMod r.den) := by
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  exact ZMod.natCast_zmod_val _

theorem numerator_coprime (r : ℚ) : (numerator r).Coprime r.den := by
  rw [← ZMod.isUnit_iff_coprime,numerator_cast,ZMod.isUnit_intCast_iff_isCoprime,
    Int.isCoprime_iff_gcd_eq_one]
  have h : r.num.natAbs.Coprime r.den := r.reduced
  simpa [Int.gcd,Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm] using h

theorem local_eq (r : ℚ) {Y : ℝ} (hY : 0 < Y) (θ : ℝ) :
    letI : NeZero r.den := ⟨r.pos.ne'⟩
    localLaplace (q:=r.den) (numerator r) Y (-2*π*Y*(θ-(r:ℝ))) = S Y θ := by
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  unfold localLaplace S
  apply tsum_congr
  intro n
  rw [addPhase,AddChar.mulShift_apply,numerator_cast]
  rw [show ((r.num:ℤ):ZMod r.den)*(n:ZMod r.den) =
      ((r.num*(n:ℤ):ℤ):ZMod r.den) by push_cast; rfl, ZMod.stdAddChar_coe]
  rw [mul_assoc,← Complex.exp_add]
  congr 2
  unfold Z
  have hd : (r.den:ℂ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hy : (Y:ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  rw [Rat.cast_def]
  push_cast
  field_simp
  <;> ring

theorem unweighted_error (hGRH : rightNonvanishing) {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143) (θ : ℝ) :
    ‖S (Yof N) θ-globalPole N θ‖ ≤
       (0.758051+largeCoef N+shoulderCoef N)*scale N := by
  obtain ⟨r,hr,_,hP⟩ := select_center_pole_error hN hmax θ
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  let Y := Yof N
  let β := θ-(r:ℝ)
  let w := -2*π*Y*β
  have hY₂ := GBLinnikCentralPrincipalGamma.physical_threshold hN
  have hY : 0 < Y := (by norm_num : (0:ℝ)<10^22).trans_le hY₂
  have hq : (r.den:ℝ)≤cD*√Y := hr.1
  have hw : |w| ≤ Umax r.den Y := by
    have h := GBLinnikQuarterArcAveraged.physical_arc_window (q:=r.den) hY
      (β:=β) (by simpa only [QD,mul_assoc] using hr.2)
    have hh : w = -(2*π*Y*β) := by dsimp [w]; ring
    rw [hh,abs_neg]
    exact h
  have h := local_error hGRH hN hq (numerator_coprime r) hw
  have hS : localLaplace (q:=r.den) (numerator r) Y w = S Y θ := local_eq r hY θ
  have hPol : localPole (q:=r.den) (numerator r) Y w = centeredPole N θ r := by
    have hf : w = -(2*π*Y*β) := by dsimp [w]; ring
    rw [hf]
    exact (pole_eq_gauss_K (numerator_coprime r) Y β).symm
  rw [hS,hPol] at h
  have hs : ‖S Y θ-globalPole N θ‖ ≤ ‖S Y θ-centeredPole N θ r‖+
      ‖centeredPole N θ r-globalPole N θ‖ := by
    rw [show S Y θ-globalPole N θ =
      (S Y θ-centeredPole N θ r)+(centeredPole N θ r-globalPole N θ) by ring]
    exact norm_add_le _ _
  refine hs.trans ((add_le_add h hP).trans_eq ?_)
  unfold scaleY scale
  ring

#print axioms unweighted_error
end GBLinnikMinorGlobalPointwise
