import GBLinnikWeilCentralRoute
import GBLinnikWeilCentralAllWidths

open Real
namespace GBLinnikWeilCentralRouteMajors
open GBLinnikWeilPhysicalGroupRecords GBLinnikWeilCentralGrid

theorem all_majorants (i : Fin 7) (t : ℝ) :
    let j := groups i
    G (j.U:ℝ) t ≤ 0.14*W t+(j.α:ℝ)*conv (j.U:ℝ) t := by
  dsimp
  have hb : (5/4:ℝ) ≤ ((groups i).U:ℝ) := by
    fin_cases i <;> norm_num [groups]
  have ha : GBLinnikWeilCentralAllWidths.α ((groups i).U:ℝ) = ((groups i).α:ℝ) := by
    fin_cases i <;> norm_num [groups,GBLinnikWeilCentralAllWidths.α]
  have h := GBLinnikWeilCentralAllWidths.all_widths hb t
  rw [ha] at h
  convert h using 2 <;> norm_num

#print axioms all_majorants
end GBLinnikWeilCentralRouteMajors
