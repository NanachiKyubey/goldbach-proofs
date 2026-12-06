import Goldbach.DoubleSieve6ChambersSignatures
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7FiniteRules
import Goldbach.DoubleSieve6Data225RuleD2S2Exact
import Goldbach.DoubleSieve6Data225RuleD2S3Exact
import Goldbach.DoubleSieve6Data225RuleD2S4Exact
import Goldbach.DoubleSieve7Data150DegreeD2Page001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D2Blocks : List (List (ChamberPacket 1) × ℕ) :=
  w150D2Page001

def w150D2Packets : List (ChamberPacket 1) := w150D2Blocks.flatMap Prod.fst

theorem w150D2Packets_checked : w150D2Packets.all (·.check witness150Geometry [1, 2, 3, 4]) = true := by
  simp only [w150D2Packets, w150D2Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D2Page001_checked]

theorem w150D2Packets_signatures : (w150D2Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D2Packets, w150D2Blocks, List.flatMap_append, List.map_append,
    w150D2Page001_signatures]
  apply signaturesNodup_of_check (fuel := 5)
  decide +kernel

theorem w150D2Packets_volume : volumeSumCheck (packetsToGeometry w150D2Packets) 3600 1344 = true := by
  apply volumeSumCheck_blocks w150D2Blocks (by decide)
  simp only [w150D2Blocks, List.all_append, Bool.and_self, w150D2Page001_volume]

theorem w150D2Packets_root : (1344 : ℝ) / 3600 =
    (1 - (2 : ℝ) * (small150.exponent : ℝ))^1 / (Nat.factorial 2 * Nat.factorial 1 : ℕ) := by
  norm_num [small150, Nat.factorial]

theorem w150D2Packets_rules : ∀ s ∈ [1, 2, 3, 4], ((massRule 2 s).cubature 2).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ruleD2S1_exact
  · exact compactRuleD2S2_exact
  · exact compactRuleD2S3_exact
  · exact compactRuleD2S4_exact

end Goldbach.DS7.Finite
