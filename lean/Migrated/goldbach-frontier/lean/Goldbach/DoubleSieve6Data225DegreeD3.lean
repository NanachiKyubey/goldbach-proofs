import Goldbach.DoubleSieve6Data225
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve6Data225GeometryD3Part01
import Goldbach.DoubleSieve6Data225RuleD3S1Exact
import Goldbach.DoubleSieve6Data225RuleD3S2Exact
import Goldbach.DoubleSieve6Data225RuleD3S3Exact
import Goldbach.DoubleSieve6Data225RuleD3S4Exact
import Goldbach.DoubleSieve6Data225RuleD3S5Exact

namespace Goldbach.DS6.Finite

noncomputable section

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def compactPacketsD3 : List (ChamberPacket 2) :=
  geometryD3Chunk001

theorem compactPacketsD3_checked :
    compactPacketsD3.all (fun row => row.check compactGrid [1, 2, 3, 4, 5]) = true := by
  exact geometryD3Chunk001_checked

theorem compactPacketsD3_signatures :
    (compactPacketsD3.map ChamberPacket.signature).Nodup := by
  decide +kernel

theorem compactPacketsD3_volume :
    volumeSumCheck (packetsToGeometry compactPacketsD3) 12960000 406272 = true := by
  decide +kernel

theorem compactPacketsD3_root :
    (406272 : ℝ) / 12960000 = (1 - (3 : ℝ) * (compact225.exponent : ℝ))^2 /
      ((3 : ℕ).factorial * (2 : ℕ).factorial : ℕ) := by norm_num [compact225, Nat.factorial]

theorem compactPacketsD3_rules (s : ℕ) (hs : s ∈ [1, 2, 3, 4, 5]) :
    ((massRule 3 s).cubature 3).Exact (2*s+1) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD3S1_exact
  · exact compactRuleD3S2_exact
  · exact compactRuleD3S3_exact
  · exact compactRuleD3S4_exact
  · exact compactRuleD3S5_exact

def compactPartitionD3 : DegreePartition compactGrid compact225.exponent 2 :=
  partitionOfPackets compactPacketsD3 compact225_grid (by decide) (by norm_num [compact225])
    compactPacketsD3_checked compactPacketsD3_signatures compactPacketsD3_rules
    compactPacketsD3_volume compactPacketsD3_root

end
end Goldbach.DS6.Finite
