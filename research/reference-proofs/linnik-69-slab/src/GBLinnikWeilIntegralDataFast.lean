import GBLinnikWeilPointRoundedCases
import Mathlib.Data.List.GetD

open Set MeasureTheory
namespace GBLinnikWeilIntegralDataFast
open GBLinnikWeilIntegralWeights GBLinnikWeilPointRoundedCases GBLinnikWeilPointData
open GBLinnikWeilAtanCertificate GBLinnikWeilJointShape GBLinnikWeilCentralGrid
open GBLinnikWeilLogWeight

structure Cell where
  t : ℚ
  g : PointUpper
  logHi : ℚ
  rhs : ℚ

structure Row where
  U : ℚ
  b : ℚ
  c : ℚ
  L : ℚ
  finish : ℚ
  atanHi : ℚ
  deltaLo : ℚ
  tail : ℚ
  output : ℚ
  data : List Cell
  last : Cell

namespace Row
def get (r : Row) (i : ℕ) : Cell := r.data.getD i r.last
def t (r : Row) (i : ℕ) : ℚ := (r.get i).t
def g (r : Row) (i : ℕ) : ℚ := (r.get i).g.output
def R (r : Row) (i : ℕ) : ℚ := (r.get i).rhs

def logChecks (r : Row) (t j R : ℚ) : Prop :=
  |j| ≤ 32 ∧ t^2+r.c ≤ (GBLinnikWeilFastExp.bounds j).1 ∧
  1/2+max 0 (r.b+j/2)/r.L ≤ R
instance (r : Row) (t j R : ℚ) : Decidable (logChecks r t j R) := by unfold logChecks; infer_instance

def localChecks (r : Row) (i : ℕ) : Prop :=
  r.t i ≤ r.t (i+1) ∧ PointUpper.checks (r.t i) (r.get i).g ∧
  maxCases r.U (r.t i) (r.get i).g ∧ r.logChecks (r.t (i+1)) (r.get i).logHi (r.R i)
instance (r : Row) (i : ℕ) : Decidable (localChecks r i) := by unfold localChecks; infer_instance

def globalChecks (r : Row) : Prop :=
  1 ≤ r.U ∧ 0 < r.c ∧ 0 < r.L ∧ r.t 0 = 0 ∧ 0 ≤ r.output ∧
  r.finish = max 40 (16*r.U) ∧ r.last.t = r.finish ∧
  (bounds piLo piHi 12 r.U).2 ≤ r.atanHi ∧
  0 < r.deltaLo ∧ r.deltaLo ≤ piLo/2-r.atanHi ∧
  PointUpper.checks r.finish r.last.g ∧ maxCases r.U r.finish r.last.g ∧
  r.logChecks r.finish r.last.logHi r.last.rhs ∧
  r.last.g.output*(r.last.rhs/r.deltaLo+1/(r.finish*r.L*r.deltaLo^2)) ≤ r.tail ∧
  (∑ i ∈ Finset.range r.data.length, r.g i*r.R i*(r.t (i+1)-r.t i)) + r.tail ≤ r.output*piLo
instance (r : Row) : Decidable (globalChecks r) := by unfold globalChecks; infer_instance

theorem weight_checked (r : Row) (hc : 0 < r.c) (hL : 0 < r.L) {t j R : ℚ}
    (h : r.logChecks t j R) : weight (r.b:ℝ) (r.c:ℝ) (r.L:ℝ) (t:ℝ) ≤ (R:ℝ) := by
  obtain ⟨hm,hJ,hR⟩ := h
  have hpos : 0 < t^2+r.c := add_pos_of_nonneg_of_pos (sq_nonneg _) hc
  have h := log_upper_fast hpos hm hJ
  push_cast at h
  have hR' := (Rat.cast_le (K:=ℝ)).mpr hR
  push_cast [Rat.cast_max] at hR'
  exact weight_upper (by exact_mod_cast hL) h hR'

theorem correct (r : Row) (H : r.globalChecks)
    (hloc : ∀ i ∈ Finset.range r.data.length, r.localChecks i) :
    (∫ s in Ioi (0:ℝ), G (r.U:ℝ) s * weight (r.b:ℝ) (r.c:ℝ) (r.L:ℝ) s)/Real.pi
      ≤ (r.output:ℝ) := by
  obtain ⟨hU,hc,hL,h0,hO,hT,hf,hA,hd,hd',hg,hcase,hw,hC,hP⟩ := H
  have hU₀ : 0 ≤ r.U := (by norm_num : (0:ℚ) ≤ 1).trans hU
  have hdefault (i : ℕ) (hi : r.data.length ≤ i) : r.get i = r.last :=
    List.getD_eq_default _ _ hi
  have hmono : Monotone (fun i => (r.t i:ℝ)) := by
    apply monotone_nat_of_le_succ
    intro i
    change (r.t i:ℝ) ≤ (r.t (i+1):ℝ)
    by_cases hi : i < r.data.length
    · exact_mod_cast (hloc i (Finset.mem_range.mpr hi)).1
    · simp only [Row.t, hdefault _ (by omega : r.data.length ≤ i),
        hdefault _ (by omega : r.data.length ≤ i+1),le_rfl]
  have ht : r.t r.data.length = r.finish := by simp [Row.t,hdefault _ le_rfl,hf]
  have hs {i : ℕ} (hi : i < r.data.length) := hloc i (Finset.mem_range.mpr hi)
  have hair := grid_point_bound (x:=r.U)
    (l:=(bounds piLo piHi 12 r.U).1) (h:=r.atanHi) hU₀ 12 le_rfl hA
  have hπ : (piLo:ℝ) ≤ Real.pi := by simpa [piLo] using Real.pi_gt_d20.le
  have hd₀ : (r.deltaLo:ℝ) ≤ (piLo:ℝ)/2-(r.atanHi:ℝ) := by exact_mod_cast hd'
  have hdR : (r.deltaLo:ℝ) ≤ Real.pi/2-Real.arctan (r.U:ℝ) := by linarith [hair.2]
  have hP' : ((∑ i ∈ Finset.range r.data.length,
      (r.g i:ℝ)*(r.R i:ℝ)*((r.t (i+1):ℝ)-(r.t i:ℝ))) + (r.tail:ℝ))
      ≤ (r.output:ℝ)*Real.pi := by
    have hh : ((∑ i ∈ Finset.range r.data.length, r.g i*r.R i*(r.t (i+1)-r.t i))+
      r.tail:ℚ) ≤ r.output*piLo := hP
    have hh' := (Rat.cast_le (K:=ℝ)).mpr hh
    push_cast at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left hπ (by exact_mod_cast hO))
  exact row_integral (by exact_mod_cast hU) le_rfl le_rfl (by exact_mod_cast hc)
    le_rfl (by exact_mod_cast hL) le_rfl
    (fun i => (r.t i:ℝ)) (fun i => (r.g i:ℝ)) (fun i => (r.R i:ℝ))
    (by exact_mod_cast h0) hmono
    (fun i hi => checked_upper hU₀ (hs hi).2.1 (hs hi).2.2.1)
    (fun i hi => r.weight_checked hc hL (hs hi).2.2.2)
    (by rw [ht,hT]; push_cast; rfl)
    (d:=(r.deltaLo:ℝ)) (H:=(r.last.g.output:ℝ)) (R:=(r.last.rhs:ℝ)) (C:=(r.tail:ℝ))
    (by exact_mod_cast hd) hdR
    (by rw [ht]; exact checked_upper hU₀ hg hcase)
    (by rw [ht]; exact r.weight_checked hc hL hw)
    (by rw [ht]; exact_mod_cast hC) hP'
end Row

#print axioms Row.correct
end GBLinnikWeilIntegralDataFast
