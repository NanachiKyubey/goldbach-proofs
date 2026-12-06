import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part107
import Goldbach.DoubleSieve7Data150MassD6Part108
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0362Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8621, 9163, 9858, 10654, 12132, 14372], 18⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 9, 6, 5], ![0, 1, 10, 9, 8, 5], ![0, 1, 10, 11, 9, 8], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 10, 6, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 3, 6, 5], ![0, 13, 12, 10, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 4, 5], ![0, 16, 2, 7, 8, 5], ![0, 16, 2, 9, 6, 5], ![0, 16, 2, 9, 8, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩], ⟨0, 133422⟩⟩, [0, 9, 12, 15, 18, 24], [1, 10, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0, 1, 18, 19], [2, 3, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3486⟩⟩, [0, 1, 2, 18, 19, 20, 27], [3, 4, 5, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 74160⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨37, 0⟩], ⟨16476, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 15⟩], ⟨0, 74160⟩⟩, [2, 3, 20, 21], [4, 5, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [4, 22], [5, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 49⟩, ⟨0, 16⟩, ⟨0, 48⟩, ⟨0, 424⟩], ⟨0, 354912⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 424⟩], ⟨0, 316968⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨53, 0⟩], ⟨44364, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 45⟩, ⟨0, 49⟩], ⟨0, 133422⟩⟩, [9, 10, 12, 13], [11, 14]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 12, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 1, 1, 2, 2, 16, 16, 16, 17, 17, 17], [1, 1, 2, 2, 16, 16, 16, 17, 17, 17], [2, 7, 7, 16, 16, 16, 17, 17, 17], [7, 7, 16, 16, 16, 17, 17, 17], [8, 16, 16, 16, 17, 17, 17], [16, 16, 16, 17, 17, 17], [0, 15, 18, 18, 18], [15, 18, 18, 18], [18, 18, 18], [2, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0642 w150MassD6Chunk0642_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0643 w150MassD6Chunk0643_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660614322885869807153728060491282588295575832400070496722155425642549040825659031552⟩

theorem w150D6Packet0362_misc : w150D6Packet0362Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0362_vertices01 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0362_vertices02 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0362_vertices03 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0362_vertices04 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0362_vertices05 : sliceAll w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0362_vertices_all : sliceLedger w150D6Packet0362Packet.geometry.vertices (fastVertexTest w150D6Packet0362Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_vertices01, w150D6Packet0362_vertices02, w150D6Packet0362_vertices03, w150D6Packet0362_vertices04, w150D6Packet0362_vertices05] <;> decide

theorem w150D6Packet0362_vertices_all_standard : sliceLedger w150D6Packet0362Packet.geometry.vertices (w150D6Packet0362Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0362_vertices_all

theorem w150D6Packet0362_planes01 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes02 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes03 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes04 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes05 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes06 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0362_planes07 : sliceAll w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0362_planes_all : sliceLedger w150D6Packet0362Packet.geometry.planes (fun G => G.check w150D6Packet0362Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_planes01, w150D6Packet0362_planes02, w150D6Packet0362_planes03, w150D6Packet0362_planes04, w150D6Packet0362_planes05, w150D6Packet0362_planes06, w150D6Packet0362_planes07] <;> decide

theorem w150D6Packet0362_pairs01 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs02 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs03 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs04 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs05 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs06 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs07 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs08 : sliceAll (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0362_pairs_all : sliceLedger (List.range w150D6Packet0362Packet.geometry.faces.length) w150D6Packet0362Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_pairs01, w150D6Packet0362_pairs02, w150D6Packet0362_pairs03, w150D6Packet0362_pairs04, w150D6Packet0362_pairs05, w150D6Packet0362_pairs06, w150D6Packet0362_pairs07, w150D6Packet0362_pairs08] <;> decide

theorem w150D6Packet0362_volumes01 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes02 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes03 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes04 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes05 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes06 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes07 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes08 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes09 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes10 : sliceAll (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0362_volumes_all : sliceLedger (List.finRange w150D6Packet0362Packet.masses.length) (w150D6Packet0362Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0362_volumes01, w150D6Packet0362_volumes02, w150D6Packet0362_volumes03, w150D6Packet0362_volumes04, w150D6Packet0362_volumes05, w150D6Packet0362_volumes06, w150D6Packet0362_volumes07, w150D6Packet0362_volumes08, w150D6Packet0362_volumes09, w150D6Packet0362_volumes10] <;> decide

def w150D6Packet0362 : List (ChamberPacket 5) := [w150D6Packet0362Packet]

theorem w150D6Packet0362_checked : w150D6Packet0362.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0362_misc w150D6Packet0362_vertices_all_standard w150D6Packet0362_planes_all w150D6Packet0362_pairs_all w150D6Packet0362_volumes_all, rfl⟩

theorem w150D6Packet0362_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0362) 32651735040000000000000 242677591200 = true := by decide +kernel


end Goldbach.DS7.Finite
