import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part075
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0276Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9374, 9686, 9842, 11182, 12636, 15680], 19⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 660, 844], 1⟩, ⟨![507, 507, 558, 558, 660, 810], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![468, 468, 468, 636, 660, 900], 1⟩, ⟨![462, 462, 468, 648, 660, 900], 1⟩, ⟨![462, 462, 462, 654, 660, 900], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 6, 9, 10], ![0, 1, 8, 6, 7, 10], ![0, 11, 1, 8, 9, 10], ![0, 12, 1, 3, 4, 5], ![0, 12, 13, 3, 4, 5], ![0, 12, 13, 14, 3, 5], ![0, 12, 13, 14, 15, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 6, 7, 5], ![0, 16, 2, 6, 4, 5], ![0, 16, 13, 3, 4, 5], ![0, 16, 13, 14, 3, 5], ![0, 16, 13, 14, 15, 5], ![0, 16, 17, 2, 3, 5], ![0, 16, 17, 2, 7, 5], ![0, 16, 17, 14, 3, 5], ![0, 16, 17, 14, 15, 5], ![0, 16, 17, 18, 7, 5], ![0, 16, 17, 18, 15, 5]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 110⟩, ⟨0, 0⟩, ⟨0, 68⟩, ⟨0, 357⟩], ⟨0, 346800⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 21⟩, ⟨17, 0⟩, ⟨0, 21⟩], ⟨3036, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨21, 0⟩], ⟨20400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨40872, 0⟩⟩, [0, 1, 2, 3, 4, 5], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨110, 0⟩, ⟨0, 63⟩, ⟨5, 0⟩, ⟨357, 0⟩], ⟨276492, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨289, 0⟩, ⟨0, 341⟩, ⟨0, 21⟩, ⟨0, 5⟩, ⟨0, 357⟩], ⟨0, 276492⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 289⟩, ⟨0, 289⟩, ⟨651, 0⟩, ⟨5, 0⟩, ⟨357, 0⟩], ⟨276492, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨18168, 0⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨73236, 0⟩⟩, [6], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨19, 0⟩, ⟨11, 0⟩, ⟨34, 0⟩], ⟨70008, 0⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [8, 14], [9, 10, 15, 16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47838, 0⟩⟩, [9, 15, 19], [10, 16, 20]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 194⟩, ⟨0, 34⟩, ⟨0, 102⟩, ⟨0, 493⟩], ⟨0, 545088⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [11, 12, 13], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3474, 0⟩⟩, [17, 18, 21], [19, 20, 22]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨9, 0⟩, ⟨25, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨36618, 0⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [19, 20], [21, 22]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 15, 15, 15, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16], [12, 12, 18, 18, 18, 18, 18, 18], [13, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [19, 20, 20, 21, 21], [20, 20, 21, 21], [13, 22, 22], [22, 22], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0447 w150MassD6Chunk0447_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0448 w150MassD6Chunk0448_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0449 w150MassD6Chunk0449_checked ⟨13, by decide⟩],
    161390602950985728260060282036149901347744549230967751617622312529403089411431372575296630200882741868653544057658671104⟩

theorem w150D6Packet0276_misc : w150D6Packet0276Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0276_vertices01 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0276_vertices02 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0276_vertices03 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0276_vertices04 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0276_vertices05 : sliceAll w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 16 3 = true := by
  decide +kernel

theorem w150D6Packet0276_vertices_all : sliceLedger w150D6Packet0276Packet.geometry.vertices (fastVertexTest w150D6Packet0276Packet witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_vertices01, w150D6Packet0276_vertices02, w150D6Packet0276_vertices03, w150D6Packet0276_vertices04, w150D6Packet0276_vertices05] <;> decide

theorem w150D6Packet0276_vertices_all_standard : sliceLedger w150D6Packet0276Packet.geometry.vertices (w150D6Packet0276Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0276_vertices_all

theorem w150D6Packet0276_planes01 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes02 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes03 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes04 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes05 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes06 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes07 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0276_planes08 : sliceAll w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0276_planes_all : sliceLedger w150D6Packet0276Packet.geometry.planes (fun G => G.check w150D6Packet0276Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_planes01, w150D6Packet0276_planes02, w150D6Packet0276_planes03, w150D6Packet0276_planes04, w150D6Packet0276_planes05, w150D6Packet0276_planes06, w150D6Packet0276_planes07, w150D6Packet0276_planes08] <;> decide

theorem w150D6Packet0276_pairs01 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs02 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs03 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs04 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs05 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs06 : sliceAll (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 20 3 = true := by
  decide +kernel

theorem w150D6Packet0276_pairs_all : sliceLedger (List.range w150D6Packet0276Packet.geometry.faces.length) w150D6Packet0276Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_pairs01, w150D6Packet0276_pairs02, w150D6Packet0276_pairs03, w150D6Packet0276_pairs04, w150D6Packet0276_pairs05, w150D6Packet0276_pairs06] <;> decide

theorem w150D6Packet0276_volumes01 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes02 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes03 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes04 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes05 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes06 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes07 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes08 : sliceAll (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0276_volumes_all : sliceLedger (List.finRange w150D6Packet0276Packet.masses.length) (w150D6Packet0276Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0276_volumes01, w150D6Packet0276_volumes02, w150D6Packet0276_volumes03, w150D6Packet0276_volumes04, w150D6Packet0276_volumes05, w150D6Packet0276_volumes06, w150D6Packet0276_volumes07, w150D6Packet0276_volumes08] <;> decide

def w150D6Packet0276 : List (ChamberPacket 5) := [w150D6Packet0276Packet]

theorem w150D6Packet0276_checked : w150D6Packet0276.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0276_misc w150D6Packet0276_vertices_all_standard w150D6Packet0276_planes_all w150D6Packet0276_pairs_all w150D6Packet0276_volumes_all, rfl⟩

theorem w150D6Packet0276_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0276) 32651735040000000000000 644314500000 = true := by decide +kernel


end Goldbach.DS7.Finite
