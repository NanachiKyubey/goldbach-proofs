import GBLinnikHighQ1Fast1C0
import GBLinnikHighQ1Fast1C1
import GBLinnikHighQ1Fast1C2
import GBLinnikHighQ1Fast1C3
import GBLinnikHighQ1Fast1C4
import GBLinnikHighQ1Fast1C5
import GBLinnikHighQ1Fast1C6
import GBLinnikHighQ1Fast1C7
import GBLinnikHighQ1Fast1C8
import GBLinnikHighQ1Fast1C9
import GBLinnikHighQ1Fast1C10
import GBLinnikHighQ1Fast1C11
import GBLinnikHighQ1Fast1C12
import GBLinnikHighQ1Fast1C13
import GBLinnikHighQ1Fast1C14
import GBLinnikHighQ1Fast1C15
namespace GBLinnikHighQ1

open GBLinnikHighQ1Actual GBLinnikGateFree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lenW1 : W1.length=4096 := lenFast1
theorem capW1 : cap 11 p q (137/300) W1 := by
  apply cap_of_shards (by norm_num) (by norm_num) lenW1
  intro k; fin_cases k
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
#print axioms capW1

end GBLinnikHighQ1
