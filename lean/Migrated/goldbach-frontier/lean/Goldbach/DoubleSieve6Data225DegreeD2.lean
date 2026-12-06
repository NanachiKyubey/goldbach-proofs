import Goldbach.DoubleSieve6Data225
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve6Data225GeometryD2Part01
import Goldbach.DoubleSieve6Data225RuleD2S2Exact
import Goldbach.DoubleSieve6Data225RuleD2S3Exact
import Goldbach.DoubleSieve6Data225RuleD2S4Exact
import Goldbach.DoubleSieve6Data225RuleD2S5Exact

namespace Goldbach.DS6.Finite

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def compactPacketsD2 : List (ChamberPacket 1) :=
  geometryD2Chunk001

theorem compactPacketsD2_checked :
    compactPacketsD2.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  exact geometryD2Chunk001_checked

theorem compactPacketsD2_signatures :
    (compactPacketsD2.map ChamberPacket.signature).Nodup := by
  decide +kernel

theorem compactPacketsD2_volume :
    volumeSumCheck (packetsToGeometry compactPacketsD2) 1800 668 = true := by
  decide +kernel

theorem compactPacketsD2_root :
    (668 : ℝ) / 1800 = (1 - (2 : ℝ) * (compact225.exponent : ℝ))^1 /
      ((2 : ℕ).factorial * (1 : ℕ).factorial : ℕ) := by norm_num [compact225, Nat.factorial]

theorem compactPacketsD2_rules (s : ℕ) (hs : s ∈ [2, 3, 4, 5]) :
    ((massRule 2 s).cubature 2).Exact (2*s+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact compactRuleD2S2_exact
  · exact compactRuleD2S3_exact
  · exact compactRuleD2S4_exact
  · exact compactRuleD2S5_exact

def compactPartitionD2 : DegreePartition compactGrid compact225.exponent 1 :=
  partitionOfPackets compactPacketsD2 compact225_grid (by decide) (by norm_num [compact225])
    compactPacketsD2_checked compactPacketsD2_signatures compactPacketsD2_rules
    compactPacketsD2_volume compactPacketsD2_root

end
end Goldbach.DS6.Finite
