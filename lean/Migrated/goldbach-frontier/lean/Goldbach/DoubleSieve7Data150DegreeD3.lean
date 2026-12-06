import Goldbach.DoubleSieve6ChambersSignatures
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve6Data225RuleD3S1Exact
import Goldbach.DoubleSieve6Data225RuleD3S2Exact
import Goldbach.DoubleSieve6Data225RuleD3S3Exact
import Goldbach.DoubleSieve6Data225RuleD3S4Exact
import Goldbach.DoubleSieve6Data225RuleD3S5Exact
import Goldbach.DoubleSieve7Data150DegreeD3Page001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Blocks : List (List (ChamberPacket 2) × ℕ) :=
  w150D3Page001

def w150D3Packets : List (ChamberPacket 2) := w150D3Blocks.flatMap Prod.fst

theorem w150D3Packets_checked : w150D3Packets.all (·.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simp only [w150D3Packets, w150D3Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D3Page001_checked]

theorem w150D3Packets_signatures : (w150D3Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D3Packets, w150D3Blocks, List.flatMap_append, List.map_append,
    w150D3Page001_signatures]
  apply signaturesNodup_of_check (fuel := 8)
  decide +kernel

theorem w150D3Packets_volume : volumeSumCheck (packetsToGeometry w150D3Packets) 51840000 1660608 = true := by
  apply volumeSumCheck_blocks w150D3Blocks (by decide)
  simp only [w150D3Blocks, List.all_append, Bool.and_self, w150D3Page001_volume]

theorem w150D3Packets_root : (1660608 : ℝ) / 51840000 =
    (1 - (3 : ℝ) * (small150.exponent : ℝ))^2 / (Nat.factorial 3 * Nat.factorial 2 : ℕ) := by
  norm_num [small150, Nat.factorial]

theorem w150D3Packets_rules : ∀ s ∈ [1, 2, 3, 4, 5], ((massRule 3 s).cubature 3).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD3S1_exact
  · exact compactRuleD3S2_exact
  · exact compactRuleD3S3_exact
  · exact compactRuleD3S4_exact
  · exact compactRuleD3S5_exact

end Goldbach.DS7.Finite
