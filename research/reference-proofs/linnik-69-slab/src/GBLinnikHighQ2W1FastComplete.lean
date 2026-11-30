import GBLinnikHighQ2Fast1C0
import GBLinnikHighQ2Fast1C1
import GBLinnikHighQ2Fast1C2
import GBLinnikHighQ2Fast1C3
import GBLinnikHighQ2Fast1C4
import GBLinnikHighQ2Fast1C5
import GBLinnikHighQ2Fast1C6
import GBLinnikHighQ2Fast1C7
import GBLinnikHighQ2Fast1C8
import GBLinnikHighQ2Fast1C9
import GBLinnikHighQ2Fast1C10
import GBLinnikHighQ2Fast1C11
import GBLinnikHighQ2Fast1C12
import GBLinnikHighQ2Fast1C13
import GBLinnikHighQ2Fast1C14
import GBLinnikHighQ2Fast1C15
import GBLinnikGateFreeOctantCacheBlock00
import GBLinnikGateFreeOctantCacheBlock01
import GBLinnikGateFreeOctantCacheBlock02
import GBLinnikGateFreeOctantCacheBlock03
import GBLinnikGateFreeOctantCacheBlock04
import GBLinnikGateFreeOctantCacheBlock05
import GBLinnikGateFreeOctantCacheBlock06
import GBLinnikGateFreeOctantCacheBlock07
import GBLinnikGateFreeOctantCacheBlock08
import GBLinnikGateFreeOctantCacheBlock09
import GBLinnikGateFreeOctantCacheBlock10
import GBLinnikGateFreeOctantCacheBlock11
import GBLinnikGateFreeOctantCacheBlock12
import GBLinnikGateFreeOctantCacheBlock13
import GBLinnikGateFreeOctantCacheBlock14
import GBLinnikGateFreeOctantCacheBlock15
import GBLinnikGateFreeOctantCacheBlock16
namespace GBLinnikHighQ2
open GBLinnikHighQ2Actual GBLinnikGateFree.Octant GBLinnikGateFree
set_option maxRecDepth 30000 in
theorem W1_len : W1.length=4096 := by decide +kernel
theorem W1_cap : cap 11 p q (283/600) W1 := by
  apply cap_of_shards (by norm_num) (by norm_num) W1_len
  · intro k; fin_cases k
    · exact cacheBlock00
    · exact cacheBlock01
    · exact cacheBlock02
    · exact cacheBlock03
    · exact cacheBlock04
    · exact cacheBlock05
    · exact cacheBlock06
    · exact cacheBlock07
    · exact cacheBlock08
    · exact cacheBlock09
    · exact cacheBlock10
    · exact cacheBlock11
    · exact cacheBlock12
    · exact cacheBlock13
    · exact cacheBlock14
    · exact cacheBlock15
    · exact cacheBlock16
  · intro k; fin_cases k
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
#print axioms W1_cap
end GBLinnikHighQ2
