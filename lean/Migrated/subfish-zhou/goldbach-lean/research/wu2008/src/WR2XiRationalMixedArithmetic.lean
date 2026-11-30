import WR2XiRationalMixedCell00
import WR2XiRationalMixedCell01
import WR2XiRationalMixedCell02
import WR2XiRationalMixedCell03
import WR2XiRationalMixedCell04
import WR2XiRationalMixedCell10
import WR2XiRationalMixedCell11
import WR2XiRationalMixedCell12
import WR2XiRationalMixedCell13
import WR2XiRationalMixedCell20
import WR2XiRationalMixedCell21
import WR2XiRationalMixedCell22
import WR2XiRationalMixedCell23
import WR2XiRationalMixedCell30
namespace Xi2RationalMixed
open Xi2RationalTop
private theorem mixed_arithmetic_row0 (k : Fin 9) (h : left k < factors 0 1 - 1) :
    target 0 k + (if k = 0 then debit 0 else 0) ≤ entry 0 k := by
  fin_cases k <;> first
    | exact mixed_0_0
    | exact mixed_0_1
    | exact mixed_0_2
    | exact mixed_0_3
    | exact mixed_0_4
    | norm_num [left, factors] at h

private theorem mixed_arithmetic_row1 (k : Fin 9) (h : left k < factors 1 1 - 1) :
    target 1 k + (if k = 0 then debit 1 else 0) ≤ entry 1 k := by
  fin_cases k <;> first
    | exact mixed_1_0
    | exact mixed_1_1
    | exact mixed_1_2
    | exact mixed_1_3
    | norm_num [left, factors] at h

private theorem mixed_arithmetic_row2 (k : Fin 9) (h : left k < factors 2 1 - 1) :
    target 2 k + (if k = 0 then debit 2 else 0) ≤ entry 2 k := by
  fin_cases k <;> first
    | exact mixed_2_0
    | exact mixed_2_1
    | exact mixed_2_2
    | exact mixed_2_3
    | norm_num [left, factors] at h

private theorem mixed_arithmetic_row3 (k : Fin 9) (h : left k < factors 3 1 - 1) :
    target 3 k + (if k = 0 then debit 3 else 0) ≤ entry 3 k := by
  fin_cases k <;> first
    | exact mixed_3_0
    | norm_num [left, factors] at h

theorem mixed_arithmetic : ∀ r k, left k < factors r 1 - 1 →
    target r k + (if k = 0 then debit r else 0) ≤ entry r k := by
  intro r k h
  fin_cases r
  · exact mixed_arithmetic_row0 k h
  · exact mixed_arithmetic_row1 k h
  · exact mixed_arithmetic_row2 k h
  · exact mixed_arithmetic_row3 k h
end Xi2RationalMixed
#print axioms Xi2RationalMixed.mixed_arithmetic
