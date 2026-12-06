import Goldbach.DoubleSieve7Data150DegreeD6Packets
import Goldbach.DoubleSieve7FinitePageAssembly

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

attribute [local irreducible] ChamberPacket.check volumeSumCheck w150D6Group001 w150D6Group002 w150D6Group003 w150D6Group004 w150D6Group005 w150D6Group006 w150D6Group007 w150D6Group008 w150D6Group009

theorem w150D6Packets_volume : volumeSumCheck (packetsToGeometry w150D6Packets) 32651735040000000000000 300918390128640 = true :=
  (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008) (B := w150D6Group009) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007) (B := w150D6Group008) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006) (B := w150D6Group007) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005) (B := w150D6Group006) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004) (B := w150D6Group005) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003) (B := w150D6Group004) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001 ++ w150D6Group002) (B := w150D6Group003) (unit := 32651735040000000000000)
    (packetVolumeTotals_append (A := w150D6Group001) (B := w150D6Group002) (unit := 32651735040000000000000)
    w150D6Group001_volume w150D6Group002_volume) w150D6Group003_volume) w150D6Group004_volume) w150D6Group005_volume) w150D6Group006_volume) w150D6Group007_volume) w150D6Group008_volume) w150D6Group009_volume)

theorem w150D6Packets_root : (300918390128640 : ℝ) / 32651735040000000000000 =
    (1 - (6 : ℝ) * (small150.exponent : ℝ))^5 / (Nat.factorial 6 * Nat.factorial 5 : ℕ) := by
  norm_num [small150, Nat.factorial]


end Goldbach.DS7.Finite
