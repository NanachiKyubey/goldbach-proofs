import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part156
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0541Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10884, 11286, 12090, 15496, 15952, 17092], 23⟩, [⟨![456, 456, 456, 672, 780, 780], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩, ⟨![456, 456, 456, 676, 778, 778], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 4], ![0, 1, 8, 2, 9, 3], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 3], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 3, 4], ![0, 10, 11, 12, 13, 3], ![0, 10, 14, 1, 4, 5], ![0, 10, 14, 1, 8, 4], ![0, 10, 14, 15, 8, 4], ![0, 10, 14, 15, 12, 4], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 4], ![0, 16, 17, 11, 12, 13], ![0, 16, 10, 11, 12, 13], ![0, 16, 10, 14, 11, 12], ![0, 16, 10, 14, 15, 12], ![0, 18, 10, 1, 8, 9], ![0, 18, 10, 14, 1, 8], ![0, 18, 10, 14, 15, 8], ![0, 18, 16, 10, 14, 15]], [
      ⟨⟨![⟨52, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨150696, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨10968, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 75348⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 97248⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [0, 1, 2, 3, 4, 5], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨50232, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 273⟩, ⟨442, 0⟩, ⟨442, 0⟩, ⟨12155, 0⟩, ⟨867, 0⟩], ⟨9123036, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 715⟩, ⟨0, 51⟩], ⟨0, 555828⟩⟩, [6, 7, 8, 12, 13, 14], [9, 10, 11, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1222⟩, ⟨208, 0⟩, ⟨0, 2652⟩, ⟨0, 0⟩, ⟨0, 2397⟩], ⟨0, 3541356⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 49⟩], ⟨0, 144300⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨1, 0⟩], ⟨18252, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨611, 0⟩, ⟨0, 104⟩, ⟨1326, 0⟩, ⟨36465, 0⟩, ⟨2601, 0⟩], ⟨27369108, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 5408⟩, ⟨0, 1274⟩, ⟨0, 1274⟩, ⟨0, 35035⟩, ⟨0, 2499⟩], ⟨0, 29120676⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨31584, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2652⟩, ⟨0, 4030⟩, ⟨0, 1274⟩, ⟨0, 35035⟩, ⟨0, 2499⟩], ⟨0, 29120676⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨1326, 0⟩, ⟨51, 0⟩], ⟨930852, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 5512⟩, ⟨208, 0⟩, ⟨0, 2652⟩, ⟨0, 0⟩, ⟨0, 2397⟩], ⟨0, 5497596⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 5408⟩, ⟨104, 0⟩, ⟨0, 2652⟩, ⟨0, 2652⟩, ⟨0, 2499⟩], ⟨0, 7359300⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨104, 0⟩, ⟨104, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨383352, 0⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7656, 0⟩⟩, [18, 19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨383352, 0⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨86, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨245, 0⟩, ⟨98, 0⟩], ⟨375144, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 169200⟩⟩, [22], [23, 24]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 244440⟩⟩, [22, 23, 24], [25]⟩,
      ⟨⟨![⟨0, 212⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 244440⟩⟩, [23], [24]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [0, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [12, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 10, 10, 11, 11, 11, 11], [13, 13, 14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [15, 14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [14, 14, 14, 14, 14, 14, 10, 10, 10, 10, 11, 11, 11, 11], [16, 17, 17, 8, 8, 10, 10, 10, 10, 11, 11, 11, 11], [17, 17, 8, 8, 10, 10, 10, 10, 11, 11, 11, 11], [8, 18, 18, 10, 10, 10, 10, 11, 11, 11, 11], [18, 18, 10, 10, 10, 10, 11, 11, 11, 11], [19, 10, 10, 10, 10, 11, 11, 11, 11], [10, 10, 10, 10, 11, 11, 11, 11], [20, 20, 20, 21, 21, 21, 21], [22, 22, 21, 21, 21, 21], [23, 21, 21, 21, 21], [21, 21, 21, 21], [24, 24, 25], [26, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0936 w150MassD6Chunk0936_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0937 w150MassD6Chunk0937_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0938 w150MassD6Chunk0938_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨5, by decide⟩],
    161390602950985728260057078055548276952162759379519604105895776595992626120851716095595944757991274342043529939452428288⟩

theorem w150D6Packet0541_misc : w150D6Packet0541Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0541_vertices01 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0541_vertices02 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0541_vertices03 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0541_vertices04 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0541_vertices05 : sliceAll w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0541_vertices_all : sliceLedger w150D6Packet0541Packet.geometry.vertices (fastVertexTest w150D6Packet0541Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_vertices01, w150D6Packet0541_vertices02, w150D6Packet0541_vertices03, w150D6Packet0541_vertices04, w150D6Packet0541_vertices05] <;> decide

theorem w150D6Packet0541_vertices_all_standard : sliceLedger w150D6Packet0541Packet.geometry.vertices (w150D6Packet0541Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0541_vertices_all

theorem w150D6Packet0541_planes01 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes02 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes03 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes04 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes05 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes06 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes07 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes08 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes09 : sliceAll w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0541_planes_all : sliceLedger w150D6Packet0541Packet.geometry.planes (fun G => G.check w150D6Packet0541Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_planes01, w150D6Packet0541_planes02, w150D6Packet0541_planes03, w150D6Packet0541_planes04, w150D6Packet0541_planes05, w150D6Packet0541_planes06, w150D6Packet0541_planes07, w150D6Packet0541_planes08, w150D6Packet0541_planes09] <;> decide

theorem w150D6Packet0541_pairs01 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs02 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs03 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs04 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs05 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs06 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs07 : sliceAll (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 24 2 = true := by
  decide +kernel

theorem w150D6Packet0541_pairs_all : sliceLedger (List.range w150D6Packet0541Packet.geometry.faces.length) w150D6Packet0541Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_pairs01, w150D6Packet0541_pairs02, w150D6Packet0541_pairs03, w150D6Packet0541_pairs04, w150D6Packet0541_pairs05, w150D6Packet0541_pairs06, w150D6Packet0541_pairs07] <;> decide

theorem w150D6Packet0541_volumes01 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes02 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes03 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes04 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes05 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes06 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes07 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes08 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes09 : sliceAll (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 2 = true := by
  decide +kernel

theorem w150D6Packet0541_volumes_all : sliceLedger (List.finRange w150D6Packet0541Packet.masses.length) (w150D6Packet0541Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0541_volumes01, w150D6Packet0541_volumes02, w150D6Packet0541_volumes03, w150D6Packet0541_volumes04, w150D6Packet0541_volumes05, w150D6Packet0541_volumes06, w150D6Packet0541_volumes07, w150D6Packet0541_volumes08, w150D6Packet0541_volumes09] <;> decide

def w150D6Packet0541 : List (ChamberPacket 5) := [w150D6Packet0541Packet]

theorem w150D6Packet0541_checked : w150D6Packet0541.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0541_misc w150D6Packet0541_vertices_all_standard w150D6Packet0541_planes_all w150D6Packet0541_pairs_all w150D6Packet0541_volumes_all, rfl⟩

theorem w150D6Packet0541_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0541) 32651735040000000000000 1222343995200 = true := by decide +kernel


end Goldbach.DS7.Finite
