import GBLinnikPolygonCasesMap

import GBLinnikDir6HighCell86_0
import GBLinnikDir6HighCell86_1
import GBLinnikDir6HighCell87_0
import GBLinnikDir6HighCell87_1
import GBLinnikDir6HighCell88_0
import GBLinnikDir6HighCell88_1
import GBLinnikDir6HighCell89_0
import GBLinnikDir6HighCell89_1
import GBLinnikDir6HighCell90_0
import GBLinnikDir6HighCell90_1
import GBLinnikDir6HighCell91_0
import GBLinnikDir6HighCell91_1
import GBLinnikDir6HighCell92_0
import GBLinnikDir6HighCell92_1
import GBLinnikDir6HighCell93_0
import GBLinnikDir6HighCell93_1
import GBLinnikDir6HighCell94_0
import GBLinnikDir6HighCell94_1
import GBLinnikDir6HighCell95_0
import GBLinnikDir6HighCell95_1
import GBLinnikDir6HighCell96_0
import GBLinnikDir6HighCell97_0
import GBLinnikDir6HighCell98_0
import GBLinnikDir6HighCell99_0
import GBLinnikDir6HighCell100_0
import GBLinnikDir6HighCell101_0
import GBLinnikDir6HighCell102_0
import GBLinnikDir6HighCell103_0
import GBLinnikDir6HighCell104_0
import GBLinnikDir6HighCell105_0
import GBLinnikDir6HighCell106_0
import GBLinnikDir6HighCell107_0
import GBLinnikDir6HighCell108_0
import GBLinnikDir6HighCell109_0
import GBLinnikDir6HighCell110_0
import GBLinnikDir6HighCell111_0
import GBLinnikDir6HighCell112_0
import GBLinnikDir6HighCell113_0
import GBLinnikDir6HighCell114_0
import GBLinnikDir6HighCell115_0
import GBLinnikDir6HighCell116_0
import GBLinnikDir6HighCell117_0
import GBLinnikDir6HighCell118_0
import GBLinnikDir6HighCell119_0
import GBLinnikDir6HighCell120_0
import GBLinnikDir6HighCell121_0
import GBLinnikDir6HighCell122_0
import GBLinnikDir6HighCell123_0
import GBLinnikDir6HighCell124_0
import GBLinnikDir6HighCell125_0
import GBLinnikDir6HighCell126_0
import GBLinnikDir6HighCell127_0
import GBLinnikDir6HighCell128_0
import GBLinnikDir6HighCell129_0
import GBLinnikDir6HighCell130_0
import GBLinnikDir6HighCell131_0
import GBLinnikDir6HighCell132_0
import GBLinnikDir6HighCell133_0
import GBLinnikDir6HighCell134_0
import GBLinnikDir6HighCell135_0
import GBLinnikDir6HighCell136_0
import GBLinnikDir6HighCell137_0
import GBLinnikDir6HighCell138_0
import GBLinnikDir6HighCell139_0
open Finset Set MeasureTheory
namespace GBLinnikDir6
open GBLinnikGateFree GBLinnikPolygon.Batch GBLinnikSlabs GBLinnikTableArithmetic
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem high_actual_all (i : Fin 104) (hi : Nat.le 40 i.val) (N : ℕ) (A : ℝ) (M : Set ℝ)
    (hL : slab N=(manuscriptTable[i.val]!).cell.L) (j : ℕ)
    (hj : j<(certifiedAt i).layers.size) :
    (volume ((Ioc (-A) (1-A) \ M) ∩ directionBad N ((certifiedAt i).layers[j]!) direction)).toReal ≤
      ((certifiedAt i).eps[j]!:ℝ)*probabilityWeight direction := by
  fin_cases i
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (0:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (1:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (2:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (3:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (4:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (5:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (6:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (7:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (8:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (9:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (10:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (11:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (12:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (13:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (14:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (15:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (16:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (17:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (18:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (19:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (20:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (21:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (22:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (23:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (24:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (25:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (26:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (27:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (28:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (29:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (30:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (31:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (32:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (33:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (34:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (35:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (36:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (37:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (38:ℕ)) by decide) hi)
  · exact False.elim ((show ¬ ((40:ℕ) ≤ (39:ℕ)) by decide) hi)
  · exact High86_0.probability N A M hL ⟨j,hj⟩
  · exact High86_1.probability N A M hL ⟨j,hj⟩
  · exact High87_0.probability N A M hL ⟨j,hj⟩
  · exact High87_1.probability N A M hL ⟨j,hj⟩
  · exact High88_0.probability N A M hL ⟨j,hj⟩
  · exact High88_1.probability N A M hL ⟨j,hj⟩
  · exact High89_0.probability N A M hL ⟨j,hj⟩
  · exact High89_1.probability N A M hL ⟨j,hj⟩
  · exact High90_0.probability N A M hL ⟨j,hj⟩
  · exact High90_1.probability N A M hL ⟨j,hj⟩
  · exact High91_0.probability N A M hL ⟨j,hj⟩
  · exact High91_1.probability N A M hL ⟨j,hj⟩
  · exact High92_0.probability N A M hL ⟨j,hj⟩
  · exact High92_1.probability N A M hL ⟨j,hj⟩
  · exact High93_0.probability N A M hL ⟨j,hj⟩
  · exact High93_1.probability N A M hL ⟨j,hj⟩
  · exact High94_0.probability N A M hL ⟨j,hj⟩
  · exact High94_1.probability N A M hL ⟨j,hj⟩
  · exact High95_0.probability N A M hL ⟨j,hj⟩
  · exact High95_1.probability N A M hL ⟨j,hj⟩
  · exact High96_0.probability N A M hL ⟨j,hj⟩
  · exact High97_0.probability N A M hL ⟨j,hj⟩
  · exact High98_0.probability N A M hL ⟨j,hj⟩
  · exact High99_0.probability N A M hL ⟨j,hj⟩
  · exact High100_0.probability N A M hL ⟨j,hj⟩
  · exact High101_0.probability N A M hL ⟨j,hj⟩
  · exact High102_0.probability N A M hL ⟨j,hj⟩
  · exact High103_0.probability N A M hL ⟨j,hj⟩
  · exact High104_0.probability N A M hL ⟨j,hj⟩
  · exact High105_0.probability N A M hL ⟨j,hj⟩
  · exact High106_0.probability N A M hL ⟨j,hj⟩
  · exact High107_0.probability N A M hL ⟨j,hj⟩
  · exact High108_0.probability N A M hL ⟨j,hj⟩
  · exact High109_0.probability N A M hL ⟨j,hj⟩
  · exact High110_0.probability N A M hL ⟨j,hj⟩
  · exact High111_0.probability N A M hL ⟨j,hj⟩
  · exact High112_0.probability N A M hL ⟨j,hj⟩
  · exact High113_0.probability N A M hL ⟨j,hj⟩
  · exact High114_0.probability N A M hL ⟨j,hj⟩
  · exact High115_0.probability N A M hL ⟨j,hj⟩
  · exact High116_0.probability N A M hL ⟨j,hj⟩
  · exact High117_0.probability N A M hL ⟨j,hj⟩
  · exact High118_0.probability N A M hL ⟨j,hj⟩
  · exact High119_0.probability N A M hL ⟨j,hj⟩
  · exact High120_0.probability N A M hL ⟨j,hj⟩
  · exact High121_0.probability N A M hL ⟨j,hj⟩
  · exact High122_0.probability N A M hL ⟨j,hj⟩
  · exact High123_0.probability N A M hL ⟨j,hj⟩
  · exact High124_0.probability N A M hL ⟨j,hj⟩
  · exact High125_0.probability N A M hL ⟨j,hj⟩
  · exact High126_0.probability N A M hL ⟨j,hj⟩
  · exact High127_0.probability N A M hL ⟨j,hj⟩
  · exact High128_0.probability N A M hL ⟨j,hj⟩
  · exact High129_0.probability N A M hL ⟨j,hj⟩
  · exact High130_0.probability N A M hL ⟨j,hj⟩
  · exact High131_0.probability N A M hL ⟨j,hj⟩
  · exact High132_0.probability N A M hL ⟨j,hj⟩
  · exact High133_0.probability N A M hL ⟨j,hj⟩
  · exact High134_0.probability N A M hL ⟨j,hj⟩
  · exact High135_0.probability N A M hL ⟨j,hj⟩
  · exact High136_0.probability N A M hL ⟨j,hj⟩
  · exact High137_0.probability N A M hL ⟨j,hj⟩
  · exact High138_0.probability N A M hL ⟨j,hj⟩
  · exact High139_0.probability N A M hL ⟨j,hj⟩

end GBLinnikDir6
#print axioms GBLinnikDir6.high_actual_all
