import GBLinnikHighQ1Fast0C0
import GBLinnikHighQ1Fast0C1
import GBLinnikHighQ1Fast0C2
import GBLinnikHighQ1Fast0C3
import GBLinnikHighQ1Fast0C4
import GBLinnikHighQ1Fast0C5
import GBLinnikHighQ1Fast0C6
import GBLinnikHighQ1Fast0C7
import GBLinnikHighQ1Fast0C8
import GBLinnikHighQ1Fast0C9
import GBLinnikHighQ1Fast0C10
import GBLinnikHighQ1Fast0C11
import GBLinnikHighQ1Fast0C12
import GBLinnikHighQ1Fast0C13
import GBLinnikHighQ1Fast0C14
import GBLinnikHighQ1Fast0C15
namespace GBLinnikHighQ1

open GBLinnikHighQ1Actual GBLinnikGateFree
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem lenW0 : W0.length=4096 := by decide +kernel
theorem capW0 : cap 11 p q (11/30) W0 := by
  apply cap_of_shards (by norm_num) (by norm_num) lenW0
  intro k; fin_cases k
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
#print axioms capW0

end GBLinnikHighQ1
