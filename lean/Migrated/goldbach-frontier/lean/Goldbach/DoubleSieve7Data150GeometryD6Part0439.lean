import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part127
import Goldbach.DoubleSieve7Data150MassD6Part128
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0439 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2770, 2923, 3161, 3637, 4291, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0762 w150MassD6Chunk0762_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076340401356625177570474394550160243669984083968⟩,
  ⟨⟨⟨![2770, 2821, 3059, 3739, 4393, 4818], 6⟩, [⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨0, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949075626777510272197788401576593964171288880611328⟩]

theorem w150D6Packet0439_fast : w150D6Packet0439.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0439_checked : w150D6Packet0439.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0439_fast

theorem w150D6Packet0439_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0439) 32651735040000000000000 1656121204800 = true := by decide +kernel

def w150D6Packet0440 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7021, 7315, 8231, 8895, 10332, 12206], 15⟩, [⟨![456, 456, 613, 613, 676, 786], 1⟩, ⟨![456, 456, 558, 558, 786, 786], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 5], ![0, 6, 7, 1, 2, 3], ![0, 6, 8, 9, 10, 11], ![0, 6, 8, 9, 2, 3], ![0, 6, 8, 9, 10, 2], ![0, 6, 8, 7, 2, 3], ![0, 12, 2, 3, 4, 5], ![0, 12, 6, 2, 3, 5], ![0, 12, 13, 6, 10, 2], ![0, 12, 13, 6, 10, 11], ![0, 12, 13, 14, 6, 11], ![0, 12, 6, 9, 2, 3], ![0, 12, 6, 9, 10, 2], ![0, 12, 6, 9, 10, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 55⟩, ⟨0, 157⟩, ⟨0, 157⟩], ⟨0, 282600⟩⟩, [0], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨1860, 0⟩⟩, [0], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 42084⟩⟩, [1, 2, 8], [3, 4, 5, 6, 12, 13, 14]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨47, 0⟩, ⟨157, 0⟩, ⟨0, 0⟩], ⟨225372, 0⟩⟩, [1, 2], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨102, 0⟩, ⟨47, 0⟩, ⟨149, 0⟩, ⟨47, 0⟩], ⟨244944, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 17004⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨1860, 0⟩⟩, [7], [9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 18828⟩⟩, [7], [12, 13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨112686, 0⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [9, 12, 13], [10, 14]⟩,
      ⟨⟨![⟨106, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩], ⟨244944, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 98⟩, ⟨0, 98⟩, ⟨0, 47⟩], ⟨0, 244944⟩⟩, [9, 10, 11], [12, 13, 14]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7], [8, 9, 7, 7, 7, 7, 7, 7, 7, 7], [9, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7], [10, 11, 11, 11, 12, 12, 12], [13, 13, 13, 4, 4, 4], [14, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [8, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0763 w150MassD6Chunk0763_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0764 w150MassD6Chunk0764_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076385002847022236281456265530246737399589634048⟩]

theorem w150D6Packet0440_fast : w150D6Packet0440.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0440_checked : w150D6Packet0440.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0440_fast

theorem w150D6Packet0440_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0440) 32651735040000000000000 5939324492400 = true := by decide +kernel

def w150D6Packet0441 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5623, 5925, 6410, 7014, 8144, 10084], 12⟩, [⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 558, 684, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 4, 8, 5], ![0, 9, 1, 2, 4, 6], ![0, 9, 1, 2, 4, 5], ![0, 9, 1, 4, 8, 5], ![0, 9, 10, 11, 2, 5], ![0, 9, 10, 1, 2, 5], ![0, 9, 10, 1, 8, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 85512⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩], ⟨30828, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 30828⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩], ⟨0, 85512⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨85512, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨51036, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 1, 5, 5, 5], [1, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0765 w150MassD6Chunk0765_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0766 w150MassD6Chunk0766_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨3, by decide⟩],
    161390602950985728260060282036102158317049209713320834921890206259231949076385177071593450764842241924592176152872747008⟩,
  ⟨⟨⟨![2821, 2974, 3110, 3688, 4189, 4818], 6⟩, [⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![456, 456, 456, 660, 684, 888], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![490, 490, 524, 592, 718, 786], 1⟩, ⟨![456, 507, 507, 609, 735, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0767 w150MassD6Chunk0767_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317049209713320834921787362224399373698705715782715343163912973558558146028036423680⟩]

theorem w150D6Packet0441_fast : w150D6Packet0441.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0441_checked : w150D6Packet0441.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0441_fast

theorem w150D6Packet0441_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0441) 32651735040000000000000 560968131600 = true := by decide +kernel


end Goldbach.DS7.Finite
