import Goldbach.DoubleSieve3SignAuxSplitCompute
import Goldbach.DoubleSieve3SignDataWords

set_option Elab.async false

namespace Goldbach.DS3Sign

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_68_86_95 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 68 86 95 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_68_95_524 : ds3Chunk tabM1 tabM2 tabM3 tabM4 false 68 68 95 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_69_0_72 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 69 0 72 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_69_72_83 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 69 72 83 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_69_83_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 69 83 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_70_0_74 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 70 0 74 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_70_74_121 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 70 74 121 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_70_121_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 70 121 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_71_0_79 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 71 0 79 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_71_79_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 71 79 524 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_72_0_87 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 72 0 87 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sM_68_69_72_87_524 : ds3Chunk3 tabM1 tabM2 tabM3 tabM4 false 68 69 72 87 524 = true := by
  decide +kernel

end Goldbach.DS3Sign
