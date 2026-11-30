import GBLinnikDir6BaseChunk0
import GBLinnikDir6BaseChunk4
import GBLinnikDir6BaseChunk8
import GBLinnikDir6BaseChunk12
import GBLinnikDir6BaseChunk16
import GBLinnikDir6BaseChunk20
import GBLinnikDir6BaseChunk24
import GBLinnikDir6BaseChunk28
import GBLinnikDir6BaseChunk32
import GBLinnikDir6BaseChunk36
import GBLinnikDir6BaseChunk40
import GBLinnikDir6BaseChunk44
import GBLinnikDir6BaseChunk48
import GBLinnikDir6BaseChunk52
import GBLinnikDir6BaseChunk56
import GBLinnikDir6BaseChunk60
namespace GBLinnikDir6
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open GBLinnikGateFree
theorem sharedBase_length : sharedBase.length=4096 := by decide +kernel
theorem sharedBase_rawCap : rawCap 11 (4/5) (3/5) (1/60) sharedBase := by
  apply base_of_shards
  intro k
  fin_cases k
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44
  · exact check_45
  · exact check_46
  · exact check_47
  · exact check_48
  · exact check_49
  · exact check_50
  · exact check_51
  · exact check_52
  · exact check_53
  · exact check_54
  · exact check_55
  · exact check_56
  · exact check_57
  · exact check_58
  · exact check_59
  · exact check_60
  · exact check_61
  · exact check_62
  · exact check_63
end GBLinnikDir6
#print axioms GBLinnikDir6.sharedBase_rawCap
