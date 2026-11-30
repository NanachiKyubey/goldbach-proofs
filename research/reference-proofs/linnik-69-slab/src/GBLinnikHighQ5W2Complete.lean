import GBLinnikHighQ5W2Block0
import GBLinnikHighQ5W2Block1
import GBLinnikHighQ5W2Block2
import GBLinnikHighQ5W2Block3
import GBLinnikHighQ5W2Block4
import GBLinnikHighQ5W2Block5
import GBLinnikHighQ5W2Block6
import GBLinnikHighQ5W2Block7
import GBLinnikHighQ5W2Block8
import GBLinnikHighQ5W2Block9
import GBLinnikHighQ5W2Block10
import GBLinnikHighQ5W2Block11
import GBLinnikHighQ5W2Block12
import GBLinnikHighQ5W2Block13
import GBLinnikHighQ5W2Block14
import GBLinnikHighQ5W2Block15
namespace GBLinnikHighQ5
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ5Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem W2_len : W2.length=4096 := banklen2
theorem W2_cap : cap 11 p q (11/20) W2 := by
  apply cap_of_shards (by norm_num) (by norm_num) W2_len
  intro k
  fin_cases k
  · exact octW2_0
  · exact octW2_1
  · exact octW2_2
  · exact octW2_3
  · exact octW2_4
  · exact octW2_5
  · exact octW2_6
  · exact octW2_7
  · exact octW2_8
  · exact octW2_9
  · exact octW2_10
  · exact octW2_11
  · exact octW2_12
  · exact octW2_13
  · exact octW2_14
  · exact octW2_15

end GBLinnikHighQ5
