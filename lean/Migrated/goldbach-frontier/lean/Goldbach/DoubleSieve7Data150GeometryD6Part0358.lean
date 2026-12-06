import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part106
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0358Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10094, 10626, 10892, 11060, 13480, 15848], 20⟩, [⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 3, 5, 8], ![0, 1, 2, 3, 9, 8], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 7, 10, 8], ![0, 1, 2, 11, 9, 8], ![0, 1, 2, 11, 10, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 5, 8], ![0, 1, 12, 3, 9, 8], ![0, 13, 1, 6, 4, 5], ![0, 13, 1, 6, 7, 5], ![0, 13, 1, 7, 5, 8], ![0, 13, 1, 7, 10, 8], ![0, 13, 1, 12, 4, 5], ![0, 13, 1, 12, 5, 8], ![0, 13, 14, 7, 5, 8], ![0, 13, 14, 7, 10, 8], ![0, 13, 14, 15, 5, 8], ![0, 13, 16, 12, 4, 5], ![0, 13, 16, 12, 5, 8], ![0, 13, 16, 15, 5, 8], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 3, 5, 8], ![0, 17, 12, 3, 9, 8], ![0, 17, 16, 12, 4, 5], ![0, 17, 16, 12, 5, 8], ![0, 17, 16, 15, 5, 8]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 22⟩], ⟨21630, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47838⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 23⟩, ⟨46, 0⟩], ⟨0, 5502⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨69, 0⟩], ⟨59220, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 26208⟩⟩, [1, 12], [2, 13]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨46, 0⟩, ⟨170, 0⟩, ⟨102, 0⟩, ⟨0, 561⟩], ⟨0, 158508⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 90⟩, ⟨0, 182⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 1173⟩], ⟨0, 1006740⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨90, 0⟩, ⟨182, 0⟩, ⟨136, 0⟩, ⟨0, 0⟩, ⟨1173, 0⟩], ⟨1006740, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 70686⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 36414⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 945⟩, ⟨0, 1129⟩, ⟨0, 1037⟩, ⟨0, 1173⟩, ⟨0, 0⟩], ⟨0, 2294082⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 315⟩, ⟨0, 315⟩, ⟨0, 407⟩, ⟨0, 391⟩, ⟨0, 0⟩], ⟨0, 764694⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 34⟩], ⟨0, 22848⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨2688, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨26, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨72828, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨8316, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 102⟩], ⟨0, 68544⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [16, 21, 27], [17, 22, 28]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4158⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨45, 0⟩], ⟨25956, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨86, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [21, 22, 27, 28], [23, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [24], [25, 26]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨287028, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 59⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [25], [26]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 8, 8, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 11, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [9, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [13, 13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [14, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [15, 15, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [20, 21, 21, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [21, 21, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [22, 17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [17, 17, 17, 18, 18, 18, 19, 19, 19, 19, 19, 19], [23, 18, 24, 24, 24, 19, 19, 19, 19, 19, 19], [18, 24, 24, 24, 19, 19, 19, 19, 19, 19], [24, 24, 24, 19, 19, 19, 19, 19, 19], [22, 25, 19, 19, 19, 19, 19, 19], [25, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [26, 26, 27, 27, 27], [28, 27, 27, 27], [27, 27, 27], [22, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0631 w150MassD6Chunk0631_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0632 w150MassD6Chunk0632_checked ⟨22, by decide⟩],
    161390602950985728260060282036118072660614322885869800413754249207976711551026570566472772097075474025701621645738770432⟩

theorem w150D6Packet0358_misc : w150D6Packet0358Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0358_vertices01 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0358_vertices02 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0358_vertices03 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0358_vertices04 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0358_vertices05 : sliceAll w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0358_vertices_all : sliceLedger w150D6Packet0358Packet.geometry.vertices (fastVertexTest w150D6Packet0358Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_vertices01, w150D6Packet0358_vertices02, w150D6Packet0358_vertices03, w150D6Packet0358_vertices04, w150D6Packet0358_vertices05] <;> decide

theorem w150D6Packet0358_vertices_all_standard : sliceLedger w150D6Packet0358Packet.geometry.vertices (w150D6Packet0358Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0358_vertices_all

theorem w150D6Packet0358_planes01 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes02 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes03 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes04 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes05 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes06 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes07 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes08 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes09 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0358_planes10 : sliceAll w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0358_planes_all : sliceLedger w150D6Packet0358Packet.geometry.planes (fun G => G.check w150D6Packet0358Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_planes01, w150D6Packet0358_planes02, w150D6Packet0358_planes03, w150D6Packet0358_planes04, w150D6Packet0358_planes05, w150D6Packet0358_planes06, w150D6Packet0358_planes07, w150D6Packet0358_planes08, w150D6Packet0358_planes09, w150D6Packet0358_planes10] <;> decide

theorem w150D6Packet0358_pairs01 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs02 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs03 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs04 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs05 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs06 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs07 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs08 : sliceAll (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0358_pairs_all : sliceLedger (List.range w150D6Packet0358Packet.geometry.faces.length) w150D6Packet0358Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_pairs01, w150D6Packet0358_pairs02, w150D6Packet0358_pairs03, w150D6Packet0358_pairs04, w150D6Packet0358_pairs05, w150D6Packet0358_pairs06, w150D6Packet0358_pairs07, w150D6Packet0358_pairs08] <;> decide

theorem w150D6Packet0358_volumes01 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes02 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes03 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes04 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes05 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes06 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes07 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes08 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes09 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes10 : sliceAll (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0358_volumes_all : sliceLedger (List.finRange w150D6Packet0358Packet.masses.length) (w150D6Packet0358Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0358_volumes01, w150D6Packet0358_volumes02, w150D6Packet0358_volumes03, w150D6Packet0358_volumes04, w150D6Packet0358_volumes05, w150D6Packet0358_volumes06, w150D6Packet0358_volumes07, w150D6Packet0358_volumes08, w150D6Packet0358_volumes09, w150D6Packet0358_volumes10] <;> decide

def w150D6Packet0358 : List (ChamberPacket 5) := [w150D6Packet0358Packet]

theorem w150D6Packet0358_checked : w150D6Packet0358.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0358_misc w150D6Packet0358_vertices_all_standard w150D6Packet0358_planes_all w150D6Packet0358_pairs_all w150D6Packet0358_volumes_all, rfl⟩

theorem w150D6Packet0358_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0358) 32651735040000000000000 34384669200 = true := by decide +kernel


end Goldbach.DS7.Finite
