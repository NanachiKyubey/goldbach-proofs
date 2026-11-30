import GBLinnikWeilMiddleLow
import GBLinnikWeilMiddleHigh
import GBLinnikWeilSaturatedRow
import GBLinnikWeilLastRowShort

namespace GBLinnikWeilCentralAllWidths
open GBLinnikWeilCentralGrid

noncomputable def α (U : ℝ) : ℝ :=
  if U ≤ 9/5 then 517/500 else if U ≤ 18/5 then 209/200 else 11/10

theorem all_widths {U : ℝ} (hU : (5/4:ℝ) ≤ U) (T : ℝ) :
    G U T ≤ (14/100:ℝ)*W T + α U*conv U T := by
  by_cases ha : U ≤ 9/5
  · have hlo : (GBLinnikWeilLastTrial.U:ℝ) ≤ U := by
      norm_num [GBLinnikWeilLastTrial.U]
      exact hU
    have hhi : U ≤ (GBLinnikWeilMiddleLow.Uhi:ℝ) := by
      norm_num [GBLinnikWeilMiddleLow.Uhi]
      exact ha
    simpa only [α,ha,ite_true] using GBLinnikWeilMiddleLow.all_widths U hlo hhi T
  · by_cases hb : U ≤ 18/5
    · have hlo : (GBLinnikWeilMiddleHighTrial.U:ℝ) ≤ U := by
        norm_num [GBLinnikWeilMiddleHighTrial.U]
        exact (lt_of_not_ge ha).le
      have hhi : U ≤ (GBLinnikWeilMiddleHigh.Uhi:ℝ) := by
        norm_num [GBLinnikWeilMiddleHigh.Uhi]
        exact hb
      simpa only [α,ha,hb,ite_false,ite_true] using GBLinnikWeilMiddleHigh.all_widths U hlo hhi T
    · simpa only [α,ha,hb,ite_false] using
        GBLinnikWeilSaturatedRow.all_large_width U (lt_of_not_ge hb).le T

#print axioms all_widths
end GBLinnikWeilCentralAllWidths
