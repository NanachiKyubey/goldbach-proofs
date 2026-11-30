import GBLinnikMajorAbsolute
import GBLinnikMajorAnalyticCompactGeometryCompleteModel
import GBLinnikMajorAnalyticCompactQ1Rows
import GBLinnikOddCirclePeriod

open Real Finset MeasureTheory Set
noncomputable section
namespace GBLinnikOuterCoreTail
open LinnikMajorIndex GBLinnikMajorAnalyticCompactGeometryPull
open GBLinnikMajorAnalyticCompactWeightedTail GBLinnikMajorAnalyticCompactTwins

def fullTail (N q : ℕ) (D : ℝ) : ℝ :=
  2*(∑ j : Fin ((q+1)/2), tailModel (N:=N) D (reduced (2*j.val+1)))

def coreTail (N : ℕ) (D : ℝ) : ℝ :=
  2*tailModel (N:=N) D (reduced 1)

theorem tail_nonneg {N q : ℕ} {D : ℝ} (hD : D/(N:ℝ)≤1/2) (s : Finset (ZMod q)) :
    0≤tailModel (N:=N) D s := by
  unfold tailModel
  refine add_nonneg (intervalIntegral.integral_nonneg (by linarith) ?_)
    (intervalIntegral.integral_nonneg hD ?_) <;>
      intro t ht <;> exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem core_le_full {N q : ℕ} {D : ℝ} (hq : 1≤q) (hD : D/(N:ℝ)≤1/2) :
    coreTail N D ≤ fullTail N q D := by
  unfold coreTail fullTail
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let j : Fin ((q+1)/2) := ⟨0,by omega⟩
  have h := Finset.single_le_sum (s:=univ)
    (f:=fun k : Fin ((q+1)/2) => tailModel (N:=N) D (reduced (2*k.val+1)))
    (fun _ _ => tail_nonneg hD _) (mem_univ j)
  exact h

theorem core_lower {N : ℕ} {r : GBLinnikTableArithmetic.Record}
    (hr : r ∈ manuscriptTable) (hN : r.cell.lo≤N) (hE : Even N)
    {D : ℝ} (hL : 0≤D/(N:ℝ)) (hD : D/(N:ℝ)≤1/2) (hS : 8*(D/(N:ℝ))<1)
    (hpos : 0<(3/4:ℝ)*N)
    (hc : Continuous (circleWeight N r.cell.L r.degree))
    (hw : ∀ t, ‖circleWeight N r.cell.L r.degree t‖≤1) :
    let L := D/(N:ℝ)
    let W := circleWeight N r.cell.L r.degree
    let P := (3/4:ℝ)*N
    (1-((r.shiftLoss+shiftExtra:ℚ):ℝ))*P-coreTail N D ≤
      (∫ β in major 1 L, W β*(model N 1 L β)^2).re := by
  intro L W P
  have h0 := Q1model_record r hr hN hE
  change 1-((r.shiftLoss+shiftExtra:ℚ):ℝ) ≤ (completeModel N 1 W).re/P at h0
  have hM := (le_div_iff₀ hpos).1 h0
  have hSS : 8*(D/(N:ℝ))*((1:ℕ):ℝ)^2<1 := by simpa using hS
  have hm := weighted_extension_loss hL hD (q:=1) hSS W hc hw
  have hm' : ‖(∫ β in major 1 L, W β*(model N 1 L β)^2)-completeModel N 1 W‖ ≤
      coreTail N D := by simpa [coreTail] using hm
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hm')).1
  rw [Complex.sub_re] at hh
  dsimp only [P]
  linarith only [hM,hh]

#print axioms core_lower
end GBLinnikOuterCoreTail
