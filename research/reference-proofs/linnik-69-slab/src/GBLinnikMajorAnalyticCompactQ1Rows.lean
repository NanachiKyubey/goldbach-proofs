import GBLinnikMajorAnalyticCompactQ1Mean
import GBLinnikTableWitness

namespace GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikTable GBLinnikTableArithmetic GBLinnikPolyTaylor GBLinnikSlabs

def shiftC (r : Record) : ℚ := 2^r.cell.L/(r.cell.lo:ℚ)
def slopeR (d : ℕ) : ℚ := ((12-d:ℕ):ℚ)+(5/4:ℚ)*d
def curvatureR (d : ℕ) : ℚ :=
  let a : ℚ := (12-d:ℕ)
  let b : ℚ := d
  a*(a-1)/2 + b*(b-1)/2*(5/4)^2 + (5/4)*a*b
def piUp : ℚ := 3.14159265358979323847

def shiftLossR (r : Record) : ℚ :=
  slopeR r.degree * ((7:ℚ)*piUp^2*(shiftC r)^2/(18*((r.cell.L-2:ℕ):ℚ))) +
  curvatureR r.degree * ((49:ℚ)*piUp^2*(shiftC r)^2/(27*((r.cell.L-2:ℕ):ℚ)^2))

def shiftExtra : ℚ := 1/10^12

def shiftRowCheck (r : Record) : Prop :=
  2<r.cell.lo ∧ 4≤r.cell.L ∧ shiftLossR r≤r.shiftLoss+shiftExtra
private instance (r : Record) : Decidable (shiftRowCheck r) := by unfold shiftRowCheck; infer_instance
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem shiftBlock0 :
  ((manuscriptTable.drop 0).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock1 :
  ((manuscriptTable.drop 8).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock2 :
  ((manuscriptTable.drop 16).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock3 :
  ((manuscriptTable.drop 24).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock4 :
  ((manuscriptTable.drop 32).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock5 :
  ((manuscriptTable.drop 40).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock6 :
  ((manuscriptTable.drop 48).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock7 :
  ((manuscriptTable.drop 56).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock8 :
  ((manuscriptTable.drop 64).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock9 :
  ((manuscriptTable.drop 72).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock10 :
  ((manuscriptTable.drop 80).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock11 :
  ((manuscriptTable.drop 88).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shiftBlock12 :
  ((manuscriptTable.drop 96).take 8).all (fun i => decide (shiftRowCheck i)) = true := by decide +kernel

theorem shift_caps (i : Record) (hi : i ∈ manuscriptTable) : shiftRowCheck i := by
  have he : manuscriptTable.all (fun i => decide (shiftRowCheck i))=true := by
    have hs : manuscriptTable = ((manuscriptTable.drop 0).take 8) ++ ((manuscriptTable.drop 8).take 8) ++ ((manuscriptTable.drop 16).take 8) ++ ((manuscriptTable.drop 24).take 8) ++ ((manuscriptTable.drop 32).take 8) ++ ((manuscriptTable.drop 40).take 8) ++ ((manuscriptTable.drop 48).take 8) ++ ((manuscriptTable.drop 56).take 8) ++ ((manuscriptTable.drop 64).take 8) ++ ((manuscriptTable.drop 72).take 8) ++ ((manuscriptTable.drop 80).take 8) ++ ((manuscriptTable.drop 88).take 8) ++ ((manuscriptTable.drop 96).take 8) := by rfl
    nth_rw 1 [hs]
    simp only [List.all_append, shiftBlock0, shiftBlock1, shiftBlock2, shiftBlock3, shiftBlock4, shiftBlock5, shiftBlock6, shiftBlock7, shiftBlock8, shiftBlock9, shiftBlock10, shiftBlock11, shiftBlock12, Bool.and_true]
  exact of_decide_eq_true (List.all_eq_true.mp he i hi)
lemma shiftLoss_le_rat (r : Record) :
    shiftLoss r.cell.L r.degree (shiftC r:ℝ) ≤ (shiftLossR r:ℝ) := by
  have hPi : Real.pi^2≤(piUp:ℝ)^2 := by
    apply pow_le_pow_left₀ Real.pi_pos.le _ 2
    unfold piUp
    push_cast
    convert Real.pi_lt_d20.le using 1 <;> norm_num
  have hSlope : (slopeR r.degree:ℝ)=GBLinnikPolyTaylor.slope r.degree := by unfold slopeR GBLinnikPolyTaylor.slope; push_cast; ring
  have hCurve : (curvatureR r.degree:ℝ)=curvature r.degree := by
    unfold curvatureR curvature
    push_cast
    ring
  unfold shiftLoss shiftLossR
  push_cast
  rw [hSlope,hCurve]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (slope_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPi (by norm_num)) (sq_nonneg _)) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (curvature_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPi (by norm_num)) (sq_nonneg _)) (by positivity)

theorem Q1model_record (r : Record) (hr : r∈manuscriptTable) {N : ℕ}
    (hN : r.cell.lo≤N) (hE : Even N) :
    1-((r.shiftLoss+shiftExtra:ℚ):ℝ) ≤
      (completeModel N 1 (circleWeight N r.cell.L r.degree)).re/((3/4:ℝ)*N) := by
  obtain ⟨hNlo,hK,hR⟩ := shift_caps r hr
  have hn : (0:ℝ)<r.cell.lo := by exact_mod_cast (show 0<r.cell.lo by omega)
  have hc : 0≤(shiftC r:ℝ) := by unfold shiftC; push_cast; positivity
  have hC : (2:ℝ)^r.cell.L≤(shiftC r:ℝ)*N := by
    unfold shiftC
    push_cast
    have he : (2:ℝ)^r.cell.L/(r.cell.lo:ℝ)*(r.cell.lo:ℝ)=2^r.cell.L := by
      field_simp [hn.ne']
    calc
      _ = (2:ℝ)^r.cell.L/(r.cell.lo:ℝ)*(r.cell.lo:ℝ) := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
  have h0 := (shiftLoss_le_rat r).trans (by exact_mod_cast hR :
    (shiftLossR r:ℝ)≤((r.shiftLoss+shiftExtra:ℚ):ℝ))
  exact (sub_le_sub_left h0 1).trans (Q1model_lower (hNlo.trans_le hN) hE hK hc hC)

end GBLinnikMajorAnalyticCompactGeometryPull
#print axioms GBLinnikMajorAnalyticCompactGeometryPull.Q1model_record
