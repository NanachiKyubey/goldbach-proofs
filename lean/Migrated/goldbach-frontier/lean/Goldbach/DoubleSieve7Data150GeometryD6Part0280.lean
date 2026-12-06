import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part077
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0280Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8625, 9111, 9954, 10734, 11988, 14388], 18⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 9, 6, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 9, 6, 5], ![0, 1, 10, 9, 8, 5], ![0, 1, 10, 11, 6, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 3, 6, 5], ![0, 13, 12, 11, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 3, 6, 5], ![0, 16, 2, 7, 4, 5], ![0, 16, 2, 7, 8, 5], ![0, 16, 2, 9, 6, 5], ![0, 16, 2, 9, 8, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 7, 4, 5], ![0, 16, 17, 7, 8, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 21396⟩⟩, [0, 9, 12, 15, 18, 24], [1, 10, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0, 1, 18, 19], [2, 3, 20, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0, 1, 2, 18, 19, 20, 27], [3, 4, 5, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩], ⟨0, 64272⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨7, 0⟩], ⟨0, 3840⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 13⟩], ⟨0, 64272⟩⟩, [2, 3, 20, 21], [4, 5, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3756⟩⟩, [4, 6, 22], [5, 7, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨8, 0⟩], ⟨7512, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨19, 0⟩], ⟨21312, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 16⟩], ⟨0, 42792⟩⟩, [9, 10, 12, 13], [11, 14]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨65148, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4716, 0⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨50124, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 5592⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 10, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 1, 1, 2, 2, 15, 15, 15, 16, 16, 16], [1, 1, 2, 2, 15, 15, 15, 16, 16, 16], [2, 7, 7, 15, 15, 15, 16, 16, 16], [7, 7, 15, 15, 15, 16, 16, 16], [8, 15, 15, 15, 16, 16, 16], [15, 15, 15, 16, 16, 16], [0, 14, 17, 17, 17], [14, 17, 17, 17], [17, 17, 17], [2, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0457 w150MassD6Chunk0457_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0458 w150MassD6Chunk0458_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0459 w150MassD6Chunk0459_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0460 w150MassD6Chunk0460_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347744549230967751617609457025049017489226862653986686416676587850357842961693147136⟩

theorem w150D6Packet0280_misc : w150D6Packet0280Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0280_vertices01 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0280_vertices02 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0280_vertices03 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0280_vertices04 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0280_vertices05 : sliceAll w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0280_vertices_all : sliceLedger w150D6Packet0280Packet.geometry.vertices (fastVertexTest w150D6Packet0280Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_vertices01, w150D6Packet0280_vertices02, w150D6Packet0280_vertices03, w150D6Packet0280_vertices04, w150D6Packet0280_vertices05] <;> decide

theorem w150D6Packet0280_vertices_all_standard : sliceLedger w150D6Packet0280Packet.geometry.vertices (w150D6Packet0280Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0280_vertices_all

theorem w150D6Packet0280_planes01 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes02 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes03 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes04 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes05 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes06 : sliceAll w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0280_planes_all : sliceLedger w150D6Packet0280Packet.geometry.planes (fun G => G.check w150D6Packet0280Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_planes01, w150D6Packet0280_planes02, w150D6Packet0280_planes03, w150D6Packet0280_planes04, w150D6Packet0280_planes05, w150D6Packet0280_planes06] <;> decide

theorem w150D6Packet0280_pairs01 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs02 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs03 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs04 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs05 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs06 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs07 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs08 : sliceAll (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0280_pairs_all : sliceLedger (List.range w150D6Packet0280Packet.geometry.faces.length) w150D6Packet0280Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_pairs01, w150D6Packet0280_pairs02, w150D6Packet0280_pairs03, w150D6Packet0280_pairs04, w150D6Packet0280_pairs05, w150D6Packet0280_pairs06, w150D6Packet0280_pairs07, w150D6Packet0280_pairs08] <;> decide

theorem w150D6Packet0280_volumes01 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes02 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes03 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes04 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes05 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes06 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes07 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes08 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes09 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes10 : sliceAll (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0280_volumes_all : sliceLedger (List.finRange w150D6Packet0280Packet.masses.length) (w150D6Packet0280Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0280_volumes01, w150D6Packet0280_volumes02, w150D6Packet0280_volumes03, w150D6Packet0280_volumes04, w150D6Packet0280_volumes05, w150D6Packet0280_volumes06, w150D6Packet0280_volumes07, w150D6Packet0280_volumes08, w150D6Packet0280_volumes09, w150D6Packet0280_volumes10] <;> decide

def w150D6Packet0280 : List (ChamberPacket 5) := [w150D6Packet0280Packet]

theorem w150D6Packet0280_checked : w150D6Packet0280.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0280_misc w150D6Packet0280_vertices_all_standard w150D6Packet0280_planes_all w150D6Packet0280_pairs_all w150D6Packet0280_volumes_all, rfl⟩

theorem w150D6Packet0280_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0280) 32651735040000000000000 715833093600 = true := by decide +kernel


end Goldbach.DS7.Finite
