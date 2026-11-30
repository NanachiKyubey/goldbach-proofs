import GBLinnikHighQ3W1Block0
import GBLinnikHighQ3W1Block1
import GBLinnikHighQ3W1Block2
import GBLinnikHighQ3W1Block3
import GBLinnikHighQ3W1Block4
import GBLinnikHighQ3W1Block5
import GBLinnikHighQ3W1Block6
import GBLinnikHighQ3W1Block7
import GBLinnikHighQ3W1Block8
import GBLinnikHighQ3W1Block9
import GBLinnikHighQ3W1Block10
import GBLinnikHighQ3W1Block11
import GBLinnikHighQ3W1Block12
import GBLinnikHighQ3W1Block13
import GBLinnikHighQ3W1Block14
import GBLinnikHighQ3W1Block15
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem W1_len : W1.length=4096 := by decide +kernel
theorem W1_cap : cap 11 p q (29/60) W1 := by
  apply cap_of_shards (by norm_num) (by norm_num) W1_len
  intro k
  fin_cases k
  · exact octW1_0
  · exact octW1_1
  · exact octW1_2
  · exact octW1_3
  · exact octW1_4
  · exact octW1_5
  · exact octW1_6
  · exact octW1_7
  · exact octW1_8
  · exact octW1_9
  · exact octW1_10
  · exact octW1_11
  · exact octW1_12
  · exact octW1_13
  · exact octW1_14
  · exact octW1_15

end GBLinnikHighQ3
