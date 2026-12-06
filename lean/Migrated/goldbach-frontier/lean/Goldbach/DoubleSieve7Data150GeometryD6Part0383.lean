import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part113
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0383 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3852, 3971, 4158, 4651, 5999, 6169], 8⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130535140883813833114610135606158964374563349962639721065611264⟩,
  ⟨⟨⟨![4461, 4563, 4852, 4971, 6564, 6989], 9⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 2, 3, 5, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3372, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨8, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130535140883813833872835472356197457429252286245205831774633984⟩,
  ⟨⟨⟨![3515, 3651, 3702, 3753, 5111, 5468], 7⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0677 w150MassD6Chunk0677_checked ⟨9, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130936875394878581441895187450497231465859231338808808289861632⟩]

theorem w150D6Packet0383_fast : w150D6Packet0383.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0383_checked : w150D6Packet0383.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0383_fast

theorem w150D6Packet0383_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0383) 32651735040000000000000 1230590061900 = true := by decide +kernel

def w150D6Packet0384 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3566, 3600, 3651, 3702, 5213, 5468], 7⟩, [⟨![507, 507, 507, 507, 786, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩, ⟨![490, 524, 524, 524, 752, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130961983801820128164950530608190062131523640756083064800542720⟩,
  ⟨⟨⟨![3532, 3634, 3736, 3787, 5043, 5468], 7⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![1014, 1014, 1065, 1065, 1470, 1572], 2⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858490130535140883813833873009696927411940815228680590644585057746944⟩,
  ⟨⟨⟨![4883, 5359, 5410, 5682, 7282, 7384], 10⟩, [⟨![456, 558, 558, 558, 735, 735], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨2, by decide⟩],
    161390602950985728260060282036102158317286351912078858490027691106051235533190273746243467932554980508218243281946935296⟩]

theorem w150D6Packet0384_fast : w150D6Packet0384.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0384_checked : w150D6Packet0384.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0384_fast

theorem w150D6Packet0384_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0384) 32651735040000000000000 156411447120 = true := by decide +kernel

def w150D6Packet0385 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6911, 7336, 7421, 8084, 10103, 10545], 14⟩, [⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩, ⟨![456, 524, 524, 592, 752, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 558, 735, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 7, 1, 2, 3, 5], ![0, 7, 8, 1, 2, 5], ![0, 7, 8, 9, 1, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4944⟩⟩, [0], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3828⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 1, 1], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0678 w150MassD6Chunk0678_checked ⟨7, by decide⟩],
    161390602950985728260060282036102158317286351912078858490027691106051238456193548408049304339885960314556614460221423616⟩]

theorem w150D6Packet0385_fast : w150D6Packet0385.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0385_checked : w150D6Packet0385.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0385_fast

theorem w150D6Packet0385_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0385) 32651735040000000000000 676249491960 = true := by decide +kernel


end Goldbach.DS7.Finite
