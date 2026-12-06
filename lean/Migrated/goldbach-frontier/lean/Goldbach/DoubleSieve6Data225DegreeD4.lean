import Goldbach.DoubleSieve6Data225
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve6Data225GeometryD4Part01
import Goldbach.DoubleSieve6Data225GeometryD4Part01B
import Goldbach.DoubleSieve6Data225GeometryD4Part02
import Goldbach.DoubleSieve6Data225RuleD4S1Exact
import Goldbach.DoubleSieve6Data225RuleD4S2Exact
import Goldbach.DoubleSieve6Data225RuleD4S3Exact
import Goldbach.DoubleSieve6Data225RuleD4S4Exact
import Goldbach.DoubleSieve6Data225RuleD4S5Exact

namespace Goldbach.DS6.Finite

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def compactPacketsD4 : List (ChamberPacket 3) :=
  geometryD4Chunk001 ++
  geometryD4Chunk002 ++
  geometryD4Chunk003 ++
  geometryD4Chunk004 ++
  geometryD4Chunk005 ++
  geometryD4Chunk006

theorem compactPacketsD4_checked :
    compactPacketsD4.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  simp only [compactPacketsD4, List.all_append, Bool.and_self,
    geometryD4Chunk001_checked,
    geometryD4Chunk002_checked,
    geometryD4Chunk003_checked,
    geometryD4Chunk004_checked,
    geometryD4Chunk005_checked,
    geometryD4Chunk006_checked]

theorem compactPacketsD4_signatures :
    (compactPacketsD4.map ChamberPacket.signature).Nodup := by
  decide +kernel

theorem compactPacketsD4_volume :
    volumeSumCheck (packetsToGeometry compactPacketsD4) 209952000000 165763712 = true := by
  decide +kernel

theorem compactPacketsD4_root :
    (165763712 : ℝ) / 209952000000 = (1 - (4 : ℝ) * (compact225.exponent : ℝ))^3 /
      ((4 : ℕ).factorial * (3 : ℕ).factorial : ℕ) := by norm_num [compact225, Nat.factorial]

theorem compactPacketsD4_rules (s : ℕ) (hs : s ∈ [1, 2, 3, 4, 5]) :
    ((massRule 4 s).cubature 4).Exact (2*s+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD4S1_exact
  · exact compactRuleD4S2_exact
  · exact compactRuleD4S3_exact
  · exact compactRuleD4S4_exact
  · exact compactRuleD4S5_exact

def compactPartitionD4 : DegreePartition compactGrid compact225.exponent 3 :=
  partitionOfPackets compactPacketsD4 compact225_grid (by decide) (by norm_num [compact225])
    compactPacketsD4_checked compactPacketsD4_signatures compactPacketsD4_rules
    compactPacketsD4_volume compactPacketsD4_root

end
end Goldbach.DS6.Finite
