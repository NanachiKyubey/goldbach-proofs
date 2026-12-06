import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part155
import Goldbach.DoubleSieve7Data150MassD6Part156
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0536Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10462, 10915, 11821, 14816, 14848, 16338], 22⟩, [⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 6], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 6, 9, 8], ![0, 1, 3, 4, 6, 9], ![0, 10, 1, 2, 6, 7], ![0, 10, 1, 6, 7, 8], ![0, 10, 1, 6, 9, 8], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 12, 2, 6], ![0, 10, 11, 12, 13, 6], ![0, 10, 14, 1, 2, 6], ![0, 10, 14, 1, 6, 9], ![0, 10, 14, 12, 2, 6], ![0, 10, 14, 12, 13, 6], ![0, 10, 14, 15, 6, 9], ![0, 10, 14, 15, 13, 6], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 2, 4, 6], ![0, 16, 1, 4, 6, 9], ![0, 16, 14, 1, 2, 6], ![0, 16, 14, 1, 6, 9], ![0, 16, 14, 12, 2, 6], ![0, 16, 14, 12, 13, 6], ![0, 16, 14, 15, 6, 9], ![0, 16, 14, 15, 13, 6], ![0, 16, 17, 4, 6, 9], ![0, 16, 17, 15, 6, 9], ![0, 16, 17, 15, 13, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 10968⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31332, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 0⟩⟩, [3, 7, 12, 21], [4, 8, 13, 22]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 31332⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1470⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨37212, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 55⟩, ⟨51, 0⟩], ⟨0, 5628⟩⟩, [10, 12, 13, 14, 18, 19, 20, 21, 22, 23], [11, 15, 16, 17, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 143514⟩⟩, [12, 13, 21, 22], [14, 15, 23, 24]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩], ⟨5628, 0⟩⟩, [14, 15, 23, 24], [16, 17, 25, 26]⟩,
      ⟨⟨![⟨0, 104⟩, ⟨2, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 143514⟩⟩, [16, 25, 28], [17, 26, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 2805⟩, ⟨2601, 0⟩], ⟨0, 211788⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 935⟩, ⟨867, 0⟩], ⟨0, 70596⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨8, 0⟩, ⟨0, 102⟩, ⟨0, 0⟩, ⟨0, 204⟩], ⟨0, 211788⟩⟩, [18, 19, 20], [21, 22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨51, 0⟩], ⟨2892, 0⟩⟩, [21, 22, 23, 24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 102⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 214524⟩⟩, [27], [28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 7, 7, 7, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 3, 3, 3, 3, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [3, 3, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 9, 9, 9, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 11, 11, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 10, 10, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 12, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 15, 16, 16, 16, 16, 16, 16, 10, 10, 10], [15, 16, 16, 16, 16, 16, 16, 10, 10, 10], [16, 16, 16, 16, 16, 16, 10, 10, 10], [5, 11, 11, 10, 10, 17, 17, 17], [11, 11, 10, 10, 17, 17, 17], [10, 12, 12, 17, 17, 17], [12, 12, 17, 17, 17], [13, 17, 17, 17], [17, 17, 17], [18, 18], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0928 w150MassD6Chunk0928_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0929 w150MassD6Chunk0929_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0930 w150MassD6Chunk0930_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨4, by decide⟩],
    161390602950985728260057078055564191295727872552068576337836474862875840717677231222554039605251855445947931007469486080⟩

theorem w150D6Packet0536_misc : w150D6Packet0536Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0536_vertices01 : sliceAll w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0536_vertices02 : sliceAll w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0536_vertices03 : sliceAll w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0536_vertices04 : sliceAll w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0536_vertices05 : sliceAll w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0536_vertices_all : sliceLedger w150D6Packet0536Packet.geometry.vertices (fastVertexTest w150D6Packet0536Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0536_vertices01, w150D6Packet0536_vertices02, w150D6Packet0536_vertices03, w150D6Packet0536_vertices04, w150D6Packet0536_vertices05] <;> decide

theorem w150D6Packet0536_vertices_all_standard : sliceLedger w150D6Packet0536Packet.geometry.vertices (w150D6Packet0536Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0536_vertices_all

theorem w150D6Packet0536_planes01 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes02 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes03 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes04 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes05 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes06 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0536_planes07 : sliceAll w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0536_planes_all : sliceLedger w150D6Packet0536Packet.geometry.planes (fun G => G.check w150D6Packet0536Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0536_planes01, w150D6Packet0536_planes02, w150D6Packet0536_planes03, w150D6Packet0536_planes04, w150D6Packet0536_planes05, w150D6Packet0536_planes06, w150D6Packet0536_planes07] <;> decide

theorem w150D6Packet0536_pairs01 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs02 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs03 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs04 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs05 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs06 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs07 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs08 : sliceAll (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0536_pairs_all : sliceLedger (List.range w150D6Packet0536Packet.geometry.faces.length) w150D6Packet0536Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0536_pairs01, w150D6Packet0536_pairs02, w150D6Packet0536_pairs03, w150D6Packet0536_pairs04, w150D6Packet0536_pairs05, w150D6Packet0536_pairs06, w150D6Packet0536_pairs07, w150D6Packet0536_pairs08] <;> decide

theorem w150D6Packet0536_volumes01 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes02 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes03 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes04 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes05 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes06 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes07 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes08 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes09 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes10 : sliceAll (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0536_volumes_all : sliceLedger (List.finRange w150D6Packet0536Packet.masses.length) (w150D6Packet0536Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0536_volumes01, w150D6Packet0536_volumes02, w150D6Packet0536_volumes03, w150D6Packet0536_volumes04, w150D6Packet0536_volumes05, w150D6Packet0536_volumes06, w150D6Packet0536_volumes07, w150D6Packet0536_volumes08, w150D6Packet0536_volumes09, w150D6Packet0536_volumes10] <;> decide

def w150D6Packet0536 : List (ChamberPacket 5) := [w150D6Packet0536Packet]

theorem w150D6Packet0536_checked : w150D6Packet0536.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0536_misc w150D6Packet0536_vertices_all_standard w150D6Packet0536_planes_all w150D6Packet0536_pairs_all w150D6Packet0536_volumes_all, rfl⟩

theorem w150D6Packet0536_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0536) 32651735040000000000000 90572256000 = true := by decide +kernel


end Goldbach.DS7.Finite
