import GBLinnikAxisHighBaseBlock0
import GBLinnikAxisHighBaseBlock1
import GBLinnikAxisHighBaseBlock2
import GBLinnikAxisHighBaseBlock3
import GBLinnikAxisHighBaseBlock4
import GBLinnikAxisHighBaseBlock5
import GBLinnikAxisHighBaseBlock6
import GBLinnikAxisHighBaseBlock7
namespace GBLinnikAxisHigh
open GBLinnikHighAxisShard GBLinnikGateFree
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem base_len : base.length=4096 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem base_raw : rawCap 11 1 0 (1/60) base := by
  apply rawCap_of_shards base_len
  intro k
  fin_cases k
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
#print axioms base_raw
end GBLinnikAxisHigh
