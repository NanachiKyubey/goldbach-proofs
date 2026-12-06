import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part128
import Goldbach.DoubleSieve7Data150MassD6Part129
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0442 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2821, 2872, 3008, 3790, 4291, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373697992091936362363381840155602362073646932951040⟩]

theorem w150D6Packet0442_fast : w150D6Packet0442.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0442_checked : w150D6Packet0442.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0442_fast

theorem w150D6Packet0442_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0442) 32651735040000000000000 414030301200 = true := by decide +kernel

def w150D6Packet0443 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7182, 7562, 8078, 8954, 10222, 12002], 15⟩, [⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 7, 6, 8, 9, 1], ![0, 7, 6, 8, 9, 10], ![0, 7, 6, 8, 11, 10], ![0, 7, 12, 6, 11, 10], ![0, 6, 13, 14, 9, 10], ![0, 6, 13, 8, 9, 10], ![0, 6, 13, 8, 11, 10], ![0, 6, 13, 1, 2, 3], ![0, 6, 13, 8, 9, 1], ![0, 6, 13, 14, 1, 3], ![0, 6, 13, 14, 9, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 59⟩, ⟨0, 55⟩], ⟨0, 103464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨138912, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 42084⟩⟩, [1], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨164772, 0⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 98⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 164772⟩⟩, [2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨90, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [3, 7], [4, 8]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨98, 0⟩, ⟨90, 0⟩, ⟨47, 0⟩], ⟨232368, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨43404, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩], ⟨0, 9636⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 12⟩, ⟨0, 55⟩], ⟨0, 54660⟩⟩, [9], [11, 12]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 47⟩], ⟨0, 232368⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 51⟩], ⟨0, 43404⟩⟩, [11], [12]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 10, 10], [8, 10, 10, 10, 10], [10, 10, 10, 10], [11, 12, 12], [13, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0768 w150MassD6Chunk0768_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0769 w150MassD6Chunk0769_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698750317273112401874894844538644639757641973760⟩]

theorem w150D6Packet0443_fast : w150D6Packet0443.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0443_checked : w150D6Packet0443.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0443_fast

theorem w150D6Packet0443_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0443) 32651735040000000000000 900902667600 = true := by decide +kernel


end Goldbach.DS7.Finite
