import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0038 : List (ChamberPacket 6) := [
  ⟨⟨⟨![18736, 18940, 19161, 19552, 20776, 21082, 22153], 39⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 963, 1014, 1065, 1065, 1167], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 9, 10, 2, 8, 6], ![0, 1, 9, 2, 7, 5, 6], ![0, 1, 9, 2, 7, 8, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [3], [4, 5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 3], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0014 w150MassD7Chunk0014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨3, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742553087718825562884959020271065719571534343010878640192843276589570726009857148230313961324544⟩]

theorem w150D7Packet0038_fast : w150D7Packet0038.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0038_checked : w150D7Packet0038.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0038_fast

theorem w150D7Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0038) 431982454579200000000000000000 656928077904000 = true := by decide +kernel

def w150D7Packet0039 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14343, 14547, 14819, 14921, 16145, 16247, 16978], 30⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3396, 3804, 3804, 4008], 7⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![2382, 2382, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 3, 5, 6], ![0, 1, 7, 8, 2, 3, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0015 w150MassD7Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0016 w150MassD7Chunk0016_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543547742552578459831479263437453159643642938002788287624632380174095013060027769780107920822780297216⟩]

theorem w150D7Packet0039_fast : w150D7Packet0039.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0039_checked : w150D7Packet0039.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0039_fast

theorem w150D7Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0039) 431982454579200000000000000000 558388866218400 = true := by decide +kernel


end Goldbach.DS7.Finite
