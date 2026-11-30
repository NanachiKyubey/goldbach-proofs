import GBLinnikWeilPrimePenaltyBound
import GBLinnikWeilExpCertificate
import GBLinnikWeilTrigCertificate
import GBLinnikWeilAtanCertificate
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Finset
namespace GBLinnikWeilPrimePenaltyCheck

def isPP (n : ℕ) : Prop :=
  n ≠ 1 ∧ n.minFac ^ (n.factorization n.minFac) = n
instance (n : ℕ) : Decidable (isPP n) := by unfold isPP; infer_instance

theorem pp_spec (n : ℕ) : isPP n ↔ IsPrimePow n := by
  by_cases hn : n = 1
  · simp [isPP,hn,not_isPrimePow_one]
  · simp [isPP,hn,isPrimePow_iff_minFac_pow_factorization_eq hn]

open GBLinnikWeilExpCertificate GBLinnikWeilPrimePenaltyBound
open GBLinnikWeilActualDecay GBLinnikWeilAtanCertificate

def V : ℚ := 9/2
def angle (u : ℚ) : ℚ := piLo * u / V
def err (u : ℚ) : ℚ := (piHi-piLo)*u/V
def cosHi (u : ℚ) : ℚ := GBLinnikWeilTrigCertificate.qSum (angle u) 0 15 + err u
def sinHi (u : ℚ) : ℚ := max 0 (GBLinnikWeilTrigCertificate.qSum (angle u) 1 15 + err u)
def Wupper (u : ℚ) : ℚ := (1-u/V)*cosHi u + sinHi u/piLo

theorem pi_lo_real : (piLo:ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
theorem pi_hi_real : Real.pi ≤ (piHi:ℝ) := by simpa [piHi] using Real.pi_lt_d20.le

theorem Wupper_spec {u : ℚ} (hu : 0 ≤ u) (huV : u ≤ V) :
    Wreal (V:ℝ) (u:ℝ) ≤ (Wupper u:ℝ) := by
  have hσ : 0 < (V:ℝ) := by norm_num [V]
  have huR : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have huVR : (u:ℝ) ≤ (V:ℝ) := by exact_mod_cast huV
  have hx : 0 ≤ angle u := by unfold angle piLo V; positivity
  have hx₄ : angle u ≤ 4 := by
    have hh : angle u ≤ piLo := by
      unfold angle
      apply (div_le_iff₀ (show 0 < V by norm_num [V])).2
      gcongr
      norm_num [piLo]
    exact hh.trans (by norm_num [piLo])
  have hcos := (GBLinnikWeilTrigCertificate.cos_bounds hx hx₄ 6).2
  have hsin := (GBLinnikWeilTrigCertificate.sin_bounds hx hx₄ 6).2
  let t := Real.pi/(V:ℝ)*(u:ℝ)
  have heq : t - (angle u:ℝ) = (Real.pi-(piLo:ℝ))*(u:ℝ)/(V:ℝ) := by
    unfold t angle
    push_cast
    ring
  have hnon : 0 ≤ t-(angle u:ℝ) := by
    rw [heq]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr pi_lo_real) huR) hσ.le
  have hdiff : |t-(angle u:ℝ)| ≤ (err u:ℝ) := by
    rw [abs_of_nonneg hnon, heq]
    unfold err
    push_cast
    gcongr
    exact pi_hi_real
  have hC : Real.cos t ≤ (cosHi u:ℝ) := by
    have h := (le_abs_self _).trans ((Real.abs_cos_sub_cos_le t (angle u:ℝ)).trans hdiff)
    unfold cosHi
    push_cast
    linarith only [h,hcos]
  have hS : Real.sin t ≤ (sinHi u:ℝ) := by
    have h := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le t (angle u:ℝ)).trans hdiff)
    have h' : Real.sin t ≤ (GBLinnikWeilTrigCertificate.qSum (angle u) 1 15:ℝ)+(err u:ℝ) := by
      linarith only [h,hsin]
    unfold sinHi
    rw [Rat.cast_max]
    push_cast
    exact h'.trans (le_max_right _ _)
  have hS₀ : (0:ℝ) ≤ (sinHi u:ℝ) := by
    exact_mod_cast le_max_left (0:ℚ) _
  have hπlo : 0 < (piLo:ℝ) := by norm_num [piLo]
  have hC' := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr ((div_le_one hσ).mpr huVR))
  have hS' : Real.sin t/Real.pi ≤ (sinHi u:ℝ)/(piLo:ℝ) :=
    (div_le_div_of_nonneg_right hS Real.pi_pos.le).trans
      (div_le_div_of_nonneg_left hS₀ hπlo pi_lo_real)
  unfold Wreal
  rw [Set.indicator_of_mem (show (u:ℝ) ∈ Set.Icc (-(V:ℝ)) (V:ℝ) from ⟨by linarith,huVR⟩),
      abs_of_nonneg huR]
  unfold W0 b Wupper
  push_cast
  exact add_le_add hC' hS'

noncomputable def primeVal (n : ℕ) : ℝ :=
  2*ArithmeticFunction.vonMangoldt n*Wreal (V:ℝ) (Real.log n)*Real.exp (-Real.log n/2)

structure Input where
  uLo : ℚ
  pHi : ℚ
  sqrtLo : ℚ
  charge : ℚ
  deriving Inhabited

def ok (n : ℕ) (d : Input) : Prop :=
  if isPP n then 0 ≤ d.uLo ∧ d.uLo ≤ V ∧
    |d.uLo| ≤ 5 ∧ (GBLinnikWeilExpCertificate.bounds d.uLo 15 5).2 ≤ (n:ℚ) ∧
    |d.pHi| ≤ 5 ∧ (n.minFac:ℚ) ≤ (GBLinnikWeilExpCertificate.bounds d.pHi 15 5).1 ∧
    0 < d.sqrtLo ∧ d.sqrtLo^2 ≤ (n:ℚ) ∧
    2*d.pHi*Wupper d.uLo/d.sqrtLo ≤ d.charge
  else 0 ≤ d.charge
instance (n : ℕ) (d : Input) : Decidable (ok n d) := by unfold ok; split <;> infer_instance

theorem row_valid {n : ℕ} (hn : 0 < n) {d : Input} (h : ok n d) :
    primeVal n ≤ (d.charge:ℝ) := by
  by_cases hp : isPP n
  · have hP : IsPrimePow n := (pp_spec n).mp hp
    obtain ⟨hu,huV,hue,hule,hpe,hple,hs,hss,hcharge⟩ := by simpa only [ok, hp, ite_true] using h
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
    have hpPos : 0 < (n.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos n
    have hlogL : (d.uLo:ℝ) ≤ Real.log n := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hnr]
      have hh := (bounds_spec (m := 5) (n := 15) (by decide) hue (by decide)).2
      exact hh.trans ((Rat.cast_le (K := ℝ)).mpr hule)
    have hlogH : Real.log n.minFac ≤ (d.pHi:ℝ) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log hpPos]
      have hh := (bounds_spec (m := 5) (n := 15) (by decide) hpe (by decide)).1
      exact ((Rat.cast_le (K := ℝ)).mpr hple).trans hh
    have huR : 0 ≤ (d.uLo:ℝ) := by exact_mod_cast hu
    have hW : Wreal (V:ℝ) (Real.log n) ≤ (Wupper d.uLo:ℝ) :=
      (Wreal_antitone _ (by norm_num [V]) huR (huR.trans hlogL) hlogL).trans (Wupper_spec hu huV)
    have hWn := Wreal_nonneg (V:ℝ) (by norm_num [V]) (Real.log n)
    have hlogn : 0 ≤ Real.log n.minFac := Real.log_nonneg (by exact_mod_cast Nat.minFac_pos n)
    have hsr : 0 < (d.sqrtLo:ℝ) := by exact_mod_cast hs
    have hssr : (d.sqrtLo:ℝ)^2 ≤ (n:ℝ) := by exact_mod_cast hss
    have hexpSq : (Real.exp (Real.log n/2))^2 = (n:ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
      rw [show (2:ℝ)*(Real.log n/2) = Real.log n by ring, Real.exp_log hnr]
    have hExp : Real.exp (-Real.log n/2) ≤ (d.sqrtLo:ℝ)⁻¹ := by
      rw [show -Real.log n/2 = -(Real.log n/2) by ring, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) hsr).2
        ((sq_le_sq₀ hsr.le (Real.exp_pos _).le).1 (by rw [hexpSq]; exact hssr))
    unfold primeVal
    rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left hP]
    have hh : 2*Real.log n.minFac*Wreal (V:ℝ) (Real.log n)*Real.exp (-Real.log n/2) ≤
        2*(d.pHi:ℝ)*(Wupper d.uLo:ℝ)*(d.sqrtLo:ℝ)⁻¹ := by
      apply mul_le_mul _ hExp (Real.exp_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (hlogn.trans hlogH)) (hWn.trans hW))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlogH (by norm_num)) hW hWn
        (mul_nonneg (by norm_num) (hlogn.trans hlogH))
    apply hh.trans
    have hc := (Rat.cast_le (K := ℝ)).mpr hcharge
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_inv,Rat.cast_ofNat,div_eq_mul_inv] using hc
  · have hP : ¬ IsPrimePow n := fun hn => hp ((pp_spec n).mpr hn)
    have hz : 0 ≤ (d.charge:ℝ) := by
      have hz : 0 ≤ d.charge := by simpa only [ok,hp,ite_false] using h
      exact_mod_cast hz
    simpa [primeVal,ArithmeticFunction.vonMangoldt_apply,hP] using hz

#print axioms Wupper_spec
#print axioms row_valid
end GBLinnikWeilPrimePenaltyCheck
