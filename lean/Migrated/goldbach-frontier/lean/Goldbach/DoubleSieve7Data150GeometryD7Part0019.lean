import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part001
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0019 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17252, 17303, 17558, 17677, 17915, 19020, 19275], 35⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2790, 2790], 5⟩, ⟨![1014, 1014, 1014, 1014, 1014, 1065, 1065], 2⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![2484, 2484, 2484, 2586, 2586, 2688, 2688], 5⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![490, 490, 490, 507, 507, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 4, 9, 5, 6], ![0, 7, 8, 4, 9, 10, 6], ![0, 7, 8, 3, 4, 5, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 6084⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨7, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744774734160108430356467120722123904062725986069962316367284405690769694825322519157906421332480561597156163584⟩]

theorem w150D7Packet0019_fast : w150D7Packet0019.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0019_checked : w150D7Packet0019.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0019_fast

theorem w150D7Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0019) 431982454579200000000000000000 270982832135400 = true := by decide +kernel

def w150D7Packet0020 : List (ChamberPacket 6) := [
  ⟨⟨⟨![17640, 17691, 17946, 18303, 18541, 19493, 19986], 36⟩, [⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![2484, 2484, 2484, 2586, 2586, 2688, 2688], 5⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![490, 490, 490, 507, 507, 558, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 8, 4, 9, 10, 6], ![0, 7, 8, 4, 9, 5, 6], ![0, 7, 8, 3, 4, 5, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0006 w150MassD7Chunk0006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0007 w150MassD7Chunk0007_checked ⟨2, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307534762427874345023427347729584461185211209608437565340065143578472746183182175863325926916946453856256⟩]

theorem w150D7Packet0020_fast : w150D7Packet0020.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0020_checked : w150D7Packet0020.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0020_fast

theorem w150D7Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0020) 431982454579200000000000000000 344887240899600 = true := by decide +kernel


end Goldbach.DS7.Finite
