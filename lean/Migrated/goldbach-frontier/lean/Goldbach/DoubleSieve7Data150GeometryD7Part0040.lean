import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0040 : List (ChamberPacket 6) := [
  ⟨⟨⟨![15847, 16051, 16340, 16629, 17241, 17717, 18975], 33⟩, [⟨![490, 490, 490, 490, 524, 524, 592], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 9, 1, 2, 7, 5, 6], ![0, 9, 1, 2, 7, 8, 6], ![0, 9, 10, 1, 2, 8, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨6, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124762572572939948204998746973482540378082714142874515374533274598414891767796600661868544⟩]

theorem w150D7Packet0040_fast : w150D7Packet0040.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0040_checked : w150D7Packet0040.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0040_fast

theorem w150D7Packet0040_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0040) 431982454579200000000000000000 624081674008800 = true := by decide +kernel

def w150D7Packet0041 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12822, 13026, 13315, 13706, 14284, 14556, 15491], 27⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 2, 3, 8, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0017 w150MassD7Chunk0017_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742555124754801897371045288716754122521943217443311203961245543365369670302344936435848803516416⟩]

theorem w150D7Packet0041_fast : w150D7Packet0041.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0041_checked : w150D7Packet0041.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0041_fast

theorem w150D7Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0041) 431982454579200000000000000000 525542462323200 = true := by decide +kernel


end Goldbach.DS7.Finite
