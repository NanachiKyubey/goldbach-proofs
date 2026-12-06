import Goldbach.DoubleSieve6ChambersSignatures
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve6Data225RuleD4S1Exact
import Goldbach.DoubleSieve6Data225RuleD4S2Exact
import Goldbach.DoubleSieve6Data225RuleD4S3Exact
import Goldbach.DoubleSieve6Data225RuleD4S4Exact
import Goldbach.DoubleSieve6Data225RuleD4S5Exact
import Goldbach.DoubleSieve7Data150DegreeD4Page001
import Goldbach.DoubleSieve7Data150DegreeD4Page002
import Goldbach.DoubleSieve7Data150DegreeD4Page003
import Goldbach.DoubleSieve7Data150DegreeD4Page004
import Goldbach.DoubleSieve7Data150DegreeD4Page005

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Blocks : List (List (ChamberPacket 3) × ℕ) :=
  w150D4Page001 ++
  w150D4Page002 ++
  w150D4Page003 ++
  w150D4Page004 ++
  w150D4Page005

def w150D4Packets : List (ChamberPacket 3) := w150D4Blocks.flatMap Prod.fst

theorem w150D4Packets_checked : w150D4Packets.all (·.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simp only [w150D4Packets, w150D4Blocks, List.flatMap_append, List.all_append, Bool.and_self,
    w150D4Page001_checked, w150D4Page002_checked, w150D4Page003_checked, w150D4Page004_checked, w150D4Page005_checked]

theorem w150D4Packets_signatures : (w150D4Packets.map ChamberPacket.signature).Nodup := by
  simp only [w150D4Packets, w150D4Blocks, List.flatMap_append, List.map_append,
    w150D4Page001_signatures, w150D4Page002_signatures, w150D4Page003_signatures, w150D4Page004_signatures, w150D4Page005_signatures]
  apply signaturesNodup_of_check (fuel := 10)
  decide +kernel

theorem w150D4Packets_volume : volumeSumCheck (packetsToGeometry w150D4Packets) 1679616000000 1400454144 = true := by
  apply volumeSumCheck_blocks w150D4Blocks (by decide)
  simp only [w150D4Blocks, List.all_append, Bool.and_self, w150D4Page001_volume, w150D4Page002_volume, w150D4Page003_volume, w150D4Page004_volume, w150D4Page005_volume]

theorem w150D4Packets_root : (1400454144 : ℝ) / 1679616000000 =
    (1 - (4 : ℝ) * (small150.exponent : ℝ))^3 / (Nat.factorial 4 * Nat.factorial 3 : ℕ) := by
  norm_num [small150, Nat.factorial]

theorem w150D4Packets_rules : ∀ s ∈ [1, 2, 3, 4, 5], ((massRule 4 s).cubature 4).Exact (2*s+1) := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact compactRuleD4S1_exact
  · exact compactRuleD4S2_exact
  · exact compactRuleD4S3_exact
  · exact compactRuleD4S4_exact
  · exact compactRuleD4S5_exact

end Goldbach.DS7.Finite
