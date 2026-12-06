import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part111
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0375Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8544, 8604, 9216, 11604, 12132, 14700], 18⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 9, 6, 4], ![0, 1, 2, 9, 7, 4], ![0, 1, 10, 9, 6, 4], ![0, 1, 10, 9, 7, 4], ![0, 1, 10, 11, 7, 4], ![0, 1, 11, 7, 8, 5], ![0, 1, 11, 7, 4, 5], ![0, 1, 11, 12, 8, 5], ![0, 13, 1, 2, 3, 5], ![0, 13, 1, 2, 8, 5], ![0, 13, 1, 12, 8, 5], ![0, 13, 2, 3, 5, 14], ![0, 13, 2, 8, 15, 14], ![0, 13, 2, 8, 5, 14], ![0, 2, 7, 8, 15, 14], ![0, 2, 7, 8, 5, 14], ![0, 2, 7, 16, 15, 14], ![0, 2, 7, 16, 17, 14], ![0, 2, 7, 4, 5, 14], ![0, 2, 7, 4, 17, 14], ![0, 2, 3, 4, 5, 14], ![0, 2, 3, 4, 17, 14], ![0, 2, 3, 6, 4, 17], ![0, 2, 9, 6, 4, 17], ![0, 2, 9, 7, 16, 17], ![0, 2, 9, 7, 4, 17]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨38, 0⟩, ⟨0, 795⟩], ⟨0, 526260⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 10⟩, ⟨0, 53⟩], ⟨0, 43356⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 53⟩], ⟨0, 38076⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 53⟩], ⟨0, 57048⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 91344⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩], ⟨34200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 799⟩, ⟨799, 0⟩, ⟨0, 52⟩, ⟨84, 0⟩, ⟨0, 1378⟩], ⟨0, 900216⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨34, 0⟩, ⟨0, 26⟩, ⟨42, 0⟩, ⟨0, 689⟩], ⟨0, 450108⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2640⟩⟩, [4, 6], [5, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39900, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 106⟩], ⟨0, 79800⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨106, 0⟩], ⟨22884, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5280⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨64524, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩], ⟨59244, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨13, 0⟩, ⟨0, 4⟩, ⟨0, 38⟩, ⟨0, 38⟩], ⟨0, 68400⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨39, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 90⟩], ⟨0, 69048⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 59244⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 611⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 783⟩, ⟨0, 52⟩], ⟨0, 883692⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨637, 0⟩, ⟨0, 8⟩, ⟨723, 0⟩, ⟨0, 1298⟩], ⟨0, 152028⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 30⟩], ⟨0, 780⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 34980⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨19, 0⟩], ⟨31560, 0⟩⟩, [27], [28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [28], [29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [15, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [18, 18, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [19, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17], [20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 24], [21, 21, 22, 22, 23, 23, 23, 24, 24, 24], [22, 25, 25, 23, 23, 23, 24, 24, 24], [25, 25, 23, 23, 23, 24, 24, 24], [26, 23, 23, 23, 24, 24, 24], [23, 23, 23, 24, 24, 24], [27, 28, 29, 29, 29], [28, 29, 29, 29], [29, 29, 29], [30, 30], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0663 w150MassD6Chunk0663_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0664 w150MassD6Chunk0664_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨2, by decide⟩],
    161390602950985728260060282036118072660614322885869807097780905542361582862306880193120579552742406211007325471806324736⟩

theorem w150D6Packet0375_misc : w150D6Packet0375Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0375_vertices01 : sliceAll w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0375_vertices02 : sliceAll w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0375_vertices03 : sliceAll w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0375_vertices04 : sliceAll w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0375_vertices05 : sliceAll w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0375_vertices_all : sliceLedger w150D6Packet0375Packet.geometry.vertices (fastVertexTest w150D6Packet0375Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0375_vertices01, w150D6Packet0375_vertices02, w150D6Packet0375_vertices03, w150D6Packet0375_vertices04, w150D6Packet0375_vertices05] <;> decide

theorem w150D6Packet0375_vertices_all_standard : sliceLedger w150D6Packet0375Packet.geometry.vertices (w150D6Packet0375Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0375_vertices_all

theorem w150D6Packet0375_planes01 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes02 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes03 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes04 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes05 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes06 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes07 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes08 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes09 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes10 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0375_planes11 : sliceAll w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 30 2 = true := by
  decide +kernel

theorem w150D6Packet0375_planes_all : sliceLedger w150D6Packet0375Packet.geometry.planes (fun G => G.check w150D6Packet0375Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0375_planes01, w150D6Packet0375_planes02, w150D6Packet0375_planes03, w150D6Packet0375_planes04, w150D6Packet0375_planes05, w150D6Packet0375_planes06, w150D6Packet0375_planes07, w150D6Packet0375_planes08, w150D6Packet0375_planes09, w150D6Packet0375_planes10, w150D6Packet0375_planes11] <;> decide

theorem w150D6Packet0375_pairs01 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs02 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs03 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs04 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs05 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs06 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs07 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs08 : sliceAll (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0375_pairs_all : sliceLedger (List.range w150D6Packet0375Packet.geometry.faces.length) w150D6Packet0375Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0375_pairs01, w150D6Packet0375_pairs02, w150D6Packet0375_pairs03, w150D6Packet0375_pairs04, w150D6Packet0375_pairs05, w150D6Packet0375_pairs06, w150D6Packet0375_pairs07, w150D6Packet0375_pairs08] <;> decide

theorem w150D6Packet0375_volumes01 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes02 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes03 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes04 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes05 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes06 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes07 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes08 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes09 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes10 : sliceAll (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0375_volumes_all : sliceLedger (List.finRange w150D6Packet0375Packet.masses.length) (w150D6Packet0375Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0375_volumes01, w150D6Packet0375_volumes02, w150D6Packet0375_volumes03, w150D6Packet0375_volumes04, w150D6Packet0375_volumes05, w150D6Packet0375_volumes06, w150D6Packet0375_volumes07, w150D6Packet0375_volumes08, w150D6Packet0375_volumes09, w150D6Packet0375_volumes10] <;> decide

def w150D6Packet0375 : List (ChamberPacket 5) := [w150D6Packet0375Packet]

theorem w150D6Packet0375_checked : w150D6Packet0375.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0375_misc w150D6Packet0375_vertices_all_standard w150D6Packet0375_planes_all w150D6Packet0375_pairs_all w150D6Packet0375_volumes_all, rfl⟩

theorem w150D6Packet0375_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0375) 32651735040000000000000 23077324800 = true := by decide +kernel


end Goldbach.DS7.Finite
