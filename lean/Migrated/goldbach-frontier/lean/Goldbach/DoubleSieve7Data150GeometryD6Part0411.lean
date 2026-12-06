import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part120
import Goldbach.DoubleSieve7Data150MassD6Part121
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0411Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9625, 10116, 10970, 12743, 13568, 14978], 20⟩, [⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 8], ![0, 1, 2, 3, 6, 8], ![0, 1, 2, 3, 4, 9], ![0, 1, 2, 3, 7, 9], ![0, 1, 3, 7, 10, 11], ![0, 1, 3, 7, 8, 11], ![0, 1, 3, 6, 8, 11], ![0, 1, 3, 4, 9, 12], ![0, 1, 3, 7, 9, 12], ![0, 1, 3, 7, 10, 12], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 4, 9], ![0, 13, 1, 4, 9, 12], ![0, 13, 14, 2, 4, 5], ![0, 13, 14, 2, 4, 9], ![0, 13, 14, 15, 2, 9], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 3, 7, 8], ![0, 16, 2, 3, 6, 8], ![0, 16, 2, 3, 4, 9], ![0, 16, 2, 3, 7, 9], ![0, 16, 17, 2, 7, 8], ![0, 16, 17, 2, 7, 9], ![0, 16, 17, 15, 2, 9], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 4, 9], ![0, 16, 14, 15, 2, 9]], [
      ⟨⟨![⟨35, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨43, 0⟩, ⟨94, 0⟩], ⟨99708, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨76488, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 47⟩], ⟨30048, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 78312⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 99000⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [2, 6, 7], [3, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [2, 3, 6, 7, 8, 20, 21, 24], [4, 5, 9, 10, 11, 22, 23, 25]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨0, 172⟩, ⟨0, 172⟩, ⟨2225, 0⟩, ⟨2021, 0⟩], ⟨3502056, 0⟩⟩, [4, 9], [5, 10, 11]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1849, 0⟩, ⟨16, 0⟩, ⟨0, 360⟩, ⟨2225, 0⟩, ⟨2021, 0⟩], ⟨3502056, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨54180, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 88656⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [15, 18, 19, 27], [16, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 16⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨39, 0⟩], ⟨708, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 93720⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 57624⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨45732, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 137⟩, ⟨0, 43⟩, ⟨0, 90⟩, ⟨0, 141⟩], ⟨0, 287736⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 75672⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4512, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 19, 19, 16, 16, 20, 20, 20, 21, 21, 21], [19, 19, 16, 16, 20, 20, 20, 21, 21, 21], [22, 8, 8, 20, 20, 20, 21, 21, 21], [8, 8, 20, 20, 20, 21, 21, 21], [23, 20, 20, 20, 21, 21, 21], [20, 20, 20, 21, 21, 21], [8, 24, 25, 25, 25], [24, 25, 25, 25], [25, 25, 25], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0717 w150MassD6Chunk0717_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0718 w150MassD6Chunk0718_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0719 w150MassD6Chunk0719_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0720 w150MassD6Chunk0720_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0721 w150MassD6Chunk0721_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100720260504360657869652763259064636763686305792⟩

theorem w150D6Packet0411_misc : w150D6Packet0411Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0411_vertices01 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0411_vertices02 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0411_vertices03 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0411_vertices04 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0411_vertices05 : sliceAll w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0411_vertices_all : sliceLedger w150D6Packet0411Packet.geometry.vertices (fastVertexTest w150D6Packet0411Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_vertices01, w150D6Packet0411_vertices02, w150D6Packet0411_vertices03, w150D6Packet0411_vertices04, w150D6Packet0411_vertices05] <;> decide

theorem w150D6Packet0411_vertices_all_standard : sliceLedger w150D6Packet0411Packet.geometry.vertices (w150D6Packet0411Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0411_vertices_all

theorem w150D6Packet0411_planes01 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes02 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes03 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes04 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes05 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes06 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes07 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes08 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0411_planes09 : sliceAll w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 24 2 = true := by
  decide +kernel

theorem w150D6Packet0411_planes_all : sliceLedger w150D6Packet0411Packet.geometry.planes (fun G => G.check w150D6Packet0411Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_planes01, w150D6Packet0411_planes02, w150D6Packet0411_planes03, w150D6Packet0411_planes04, w150D6Packet0411_planes05, w150D6Packet0411_planes06, w150D6Packet0411_planes07, w150D6Packet0411_planes08, w150D6Packet0411_planes09] <;> decide

theorem w150D6Packet0411_pairs01 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs02 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs03 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs04 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs05 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs06 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs07 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs08 : sliceAll (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0411_pairs_all : sliceLedger (List.range w150D6Packet0411Packet.geometry.faces.length) w150D6Packet0411Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_pairs01, w150D6Packet0411_pairs02, w150D6Packet0411_pairs03, w150D6Packet0411_pairs04, w150D6Packet0411_pairs05, w150D6Packet0411_pairs06, w150D6Packet0411_pairs07, w150D6Packet0411_pairs08] <;> decide

theorem w150D6Packet0411_volumes01 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes02 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes03 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes04 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes05 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes06 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes07 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes08 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes09 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes10 : sliceAll (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0411_volumes_all : sliceLedger (List.finRange w150D6Packet0411Packet.masses.length) (w150D6Packet0411Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0411_volumes01, w150D6Packet0411_volumes02, w150D6Packet0411_volumes03, w150D6Packet0411_volumes04, w150D6Packet0411_volumes05, w150D6Packet0411_volumes06, w150D6Packet0411_volumes07, w150D6Packet0411_volumes08, w150D6Packet0411_volumes09, w150D6Packet0411_volumes10] <;> decide

def w150D6Packet0411 : List (ChamberPacket 5) := [w150D6Packet0411Packet]

theorem w150D6Packet0411_checked : w150D6Packet0411.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0411_misc w150D6Packet0411_vertices_all_standard w150D6Packet0411_planes_all w150D6Packet0411_pairs_all w150D6Packet0411_volumes_all, rfl⟩

theorem w150D6Packet0411_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0411) 32651735040000000000000 273376320000 = true := by decide +kernel


end Goldbach.DS7.Finite
