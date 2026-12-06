import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part017
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0077Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9139, 10012, 10252, 10387, 11369, 13641], 18⟩, [⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 4, 7, 9], ![0, 1, 8, 4, 9, 10], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 4, 7], ![0, 1, 8, 11, 9, 10], ![0, 12, 1, 4, 5, 6], ![0, 12, 1, 4, 7, 6], ![0, 12, 1, 4, 7, 9], ![0, 12, 1, 4, 9, 10], ![0, 12, 13, 1, 9, 10], ![0, 12, 13, 14, 1, 10], ![0, 12, 13, 15, 1, 9], ![0, 12, 13, 15, 16, 1], ![0, 12, 15, 1, 7, 6], ![0, 12, 15, 1, 7, 9], ![0, 12, 15, 16, 1, 6], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 4, 5, 6], ![0, 17, 2, 4, 7, 6], ![0, 17, 12, 3, 4, 5], ![0, 17, 12, 4, 5, 6], ![0, 17, 12, 4, 7, 6], ![0, 17, 12, 13, 15, 16], ![0, 17, 12, 15, 7, 6], ![0, 17, 12, 15, 16, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 17⟩], ⟨0, 28200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨30, 0⟩, ⟨47, 0⟩], ⟨80136, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩], ⟨0, 80136⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 4464⟩⟩, [1, 5, 20], [2, 6, 21]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩], ⟨15336, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 9396⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [3, 4], [7]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 42⟩], ⟨0, 89100⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [8, 9, 16], [10, 11, 17]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 83820⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 51⟩, ⟨0, 34⟩, ⟨0, 42⟩], ⟨0, 89100⟩⟩, [8, 9, 10, 11], [16, 17, 18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨18, 0⟩], ⟨0, 49500⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 61380⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨33330, 0⟩⟩, [12, 13, 14, 15, 25], [16, 17, 18, 26, 27]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨30690, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨61380, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨85, 0⟩, ⟨0, 357⟩, ⟨0, 136⟩, ⟨0, 168⟩], ⟨0, 356400⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 4⟩], ⟨0, 4464⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨4, 0⟩], ⟨0, 46476⟩⟩, [19, 20, 21], [22]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 80244⟩⟩, [19, 20, 21], [23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 66660⟩⟩, [22], [23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 987⟩, ⟨0, 883⟩, ⟨0, 272⟩, ⟨0, 168⟩], ⟨0, 1399860⟩⟩, [23], [24]⟩,
      ⟨⟨![⟨0, 136⟩, ⟨0, 695⟩, ⟨0, 799⟩, ⟨0, 240⟩, ⟨0, 136⟩], ⟨0, 1133220⟩⟩, [23, 24], [25]⟩,
      ⟨⟨![⟨0, 168⟩, ⟨0, 867⟩, ⟨0, 1003⟩, ⟨0, 272⟩, ⟨0, 168⟩], ⟨0, 1399860⟩⟩, [23, 24], [26, 27]⟩,
      ⟨⟨![⟨0, 84⟩, ⟨0, 357⟩, ⟨0, 578⟩, ⟨0, 136⟩, ⟨0, 84⟩], ⟨0, 699930⟩⟩, [26], [27]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 11, 11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 16, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [18, 18, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [19, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [10, 20, 13, 13, 13, 13, 13, 13, 13, 13, 13], [20, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13], [21, 21, 22, 23, 23, 23, 23, 23], [4, 22, 23, 23, 23, 23, 23], [22, 23, 23, 23, 23, 23], [24, 24, 24, 24, 24], [25, 26, 27, 27], [26, 27, 27], [17, 17], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0097 w150MassD6Chunk0097_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0098 w150MassD6Chunk0098_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0099 w150MassD6Chunk0099_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710362458950624628188037917753647850740101378963245082083328⟩

theorem w150D6Packet0077_misc : w150D6Packet0077Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0077_vertices01 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0077_vertices02 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0077_vertices03 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0077_vertices04 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0077_vertices05 : sliceAll w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0077_vertices_all : sliceLedger w150D6Packet0077Packet.geometry.vertices (fastVertexTest w150D6Packet0077Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_vertices01, w150D6Packet0077_vertices02, w150D6Packet0077_vertices03, w150D6Packet0077_vertices04, w150D6Packet0077_vertices05] <;> decide

theorem w150D6Packet0077_vertices_all_standard : sliceLedger w150D6Packet0077Packet.geometry.vertices (w150D6Packet0077Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0077_vertices_all

theorem w150D6Packet0077_planes01 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes02 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes03 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes04 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes05 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes06 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes07 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes08 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes09 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0077_planes10 : sliceAll w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0077_planes_all : sliceLedger w150D6Packet0077Packet.geometry.planes (fun G => G.check w150D6Packet0077Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_planes01, w150D6Packet0077_planes02, w150D6Packet0077_planes03, w150D6Packet0077_planes04, w150D6Packet0077_planes05, w150D6Packet0077_planes06, w150D6Packet0077_planes07, w150D6Packet0077_planes08, w150D6Packet0077_planes09, w150D6Packet0077_planes10] <;> decide

theorem w150D6Packet0077_pairs01 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs02 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs03 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs04 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs05 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs06 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs07 : sliceAll (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0077_pairs_all : sliceLedger (List.range w150D6Packet0077Packet.geometry.faces.length) w150D6Packet0077Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_pairs01, w150D6Packet0077_pairs02, w150D6Packet0077_pairs03, w150D6Packet0077_pairs04, w150D6Packet0077_pairs05, w150D6Packet0077_pairs06, w150D6Packet0077_pairs07] <;> decide

theorem w150D6Packet0077_volumes01 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes02 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes03 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes04 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes05 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes06 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes07 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes08 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes09 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes10 : sliceAll (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0077_volumes_all : sliceLedger (List.finRange w150D6Packet0077Packet.masses.length) (w150D6Packet0077Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0077_volumes01, w150D6Packet0077_volumes02, w150D6Packet0077_volumes03, w150D6Packet0077_volumes04, w150D6Packet0077_volumes05, w150D6Packet0077_volumes06, w150D6Packet0077_volumes07, w150D6Packet0077_volumes08, w150D6Packet0077_volumes09, w150D6Packet0077_volumes10] <;> decide

def w150D6Packet0077 : List (ChamberPacket 5) := [w150D6Packet0077Packet]

theorem w150D6Packet0077_checked : w150D6Packet0077.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0077_misc w150D6Packet0077_vertices_all_standard w150D6Packet0077_planes_all w150D6Packet0077_pairs_all w150D6Packet0077_volumes_all, rfl⟩

theorem w150D6Packet0077_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0077) 32651735040000000000000 1509267556800 = true := by decide +kernel


end Goldbach.DS7.Finite
