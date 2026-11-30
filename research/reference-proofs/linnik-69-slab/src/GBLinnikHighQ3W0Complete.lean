import GBLinnikHighQ3W0Block0
import GBLinnikHighQ3W0Block1
import GBLinnikHighQ3W0Block2
import GBLinnikHighQ3W0Block3
import GBLinnikHighQ3W0Block4
import GBLinnikHighQ3W0Block5
import GBLinnikHighQ3W0Block6
import GBLinnikHighQ3W0Block7
import GBLinnikHighQ3W0Block8
import GBLinnikHighQ3W0Block9
import GBLinnikHighQ3W0Block10
import GBLinnikHighQ3W0Block11
import GBLinnikHighQ3W0Block12
import GBLinnikHighQ3W0Block13
import GBLinnikHighQ3W0Block14
import GBLinnikHighQ3W0Block15
namespace GBLinnikHighQ3
set_option maxRecDepth 40000
set_option maxHeartbeats 0
open GBLinnikHighQ3Actual GBLinnikGateFree GBLinnikPolygon.Batch

theorem W0_len : W0.length=4096 := by decide +kernel
theorem W0_cap : cap 11 p q (11/30) W0 := by
  apply cap_of_shards (by norm_num) (by norm_num) W0_len
  intro k
  fin_cases k
  · exact octW0_0
  · exact octW0_1
  · exact octW0_2
  · exact octW0_3
  · exact octW0_4
  · exact octW0_5
  · exact octW0_6
  · exact octW0_7
  · exact octW0_8
  · exact octW0_9
  · exact octW0_10
  · exact octW0_11
  · exact octW0_12
  · exact octW0_13
  · exact octW0_14
  · exact octW0_15

end GBLinnikHighQ3
