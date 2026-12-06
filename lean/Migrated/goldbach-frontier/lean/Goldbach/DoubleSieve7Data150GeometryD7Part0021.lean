import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0021 : List (ChamberPacket 6) := [
  ⟨⟨⟨![15105, 15156, 15411, 15870, 16108, 16856, 17094], 31⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![2484, 2484, 2484, 2586, 2586, 2688, 2688], 5⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![490, 490, 490, 507, 507, 558, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 3, 7, 5, 6], ![0, 1, 9, 2, 4, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1014⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3042, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨6, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307534762427874345015656672160681544903218358647840404700662204665202915015277247750779095556194595504128⟩]

theorem w150D7Packet0021_fast : w150D7Packet0021.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0021_checked : w150D7Packet0021.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0021_fast

theorem w150D7Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0021) 431982454579200000000000000000 566600467192200 = true := by decide +kernel

def w150D7Packet0022 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17065, 17116, 17490, 17728, 18085, 18952, 19564], 35⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 4, 9, 10, 6], ![0, 7, 8, 4, 9, 5, 6], ![0, 7, 8, 3, 4, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0008 w150MassD7Chunk0008_checked ⟨3, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430773477071124837738492931670672622286161136693233170034053797754605704665545008841979622064128⟩]

theorem w150D7Packet0022_fast : w150D7Packet0022.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0022_checked : w150D7Packet0022.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0022_fast

theorem w150D7Packet0022_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0022) 431982454579200000000000000000 410580048690000 = true := by decide +kernel


end Goldbach.DS7.Finite
