import GBLinnikHighQ4Fast0C0
import GBLinnikHighQ4Fast0C1
import GBLinnikHighQ4Fast0C2
import GBLinnikHighQ4Fast0C3
import GBLinnikHighQ4Fast0C4
import GBLinnikHighQ4Fast0C5
import GBLinnikHighQ4Fast0C6
import GBLinnikHighQ4Fast0C7
import GBLinnikHighQ4Fast0C8
import GBLinnikHighQ4Fast0C9
import GBLinnikHighQ4Fast0C10
import GBLinnikHighQ4Fast0C11
import GBLinnikHighQ4Fast0C12
import GBLinnikHighQ4Fast0C13
import GBLinnikHighQ4Fast0C14
import GBLinnikHighQ4Fast0C15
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
namespace GBLinnikHighQ4
open GBLinnikHighQ4Actual GBLinnikGateFree.Octant GBLinnikGateFree
set_option maxRecDepth 30000 in
theorem W0_len : W0.length=4096 := by decide +kernel
theorem W0_cap : cap 11 p q (11/30) W0 := by
  apply cap_of_shards (by norm_num) (by norm_num) W0_len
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
#print axioms W0_cap
end GBLinnikHighQ4
