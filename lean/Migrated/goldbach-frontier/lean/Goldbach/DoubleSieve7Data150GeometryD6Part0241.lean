import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part059
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0241Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8994, 9498, 9606, 10698, 11988, 14016], 18⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 13, 14, 2, 4, 5], ![0, 13, 14, 2, 7, 4], ![0, 13, 14, 15, 2, 5], ![0, 16, 1, 2, 4, 5], ![0, 16, 1, 2, 7, 4], ![0, 16, 1, 9, 4, 5], ![0, 16, 1, 9, 10, 5], ![0, 16, 1, 12, 7, 4], ![0, 16, 1, 12, 9, 4], ![0, 16, 17, 1, 2, 5], ![0, 16, 17, 1, 10, 5], ![0, 16, 17, 15, 2, 5], ![0, 16, 14, 2, 4, 5], ![0, 16, 14, 2, 7, 4], ![0, 16, 14, 15, 2, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30192, 0⟩⟩, [0, 18], [1, 2, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 6, 7, 10, 18, 19, 22, 24], [3, 4, 5, 8, 9, 11, 20, 21, 23, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 1, 2, 18, 19], [6, 7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25], [12, 13, 14, 15, 16, 17, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨0, 7⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨16884, 0⟩⟩, [1, 6, 13], [2, 7, 14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 14⟩], ⟨0, 2364⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [3, 4, 5, 20, 21], [6, 7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 36132⟩⟩, [4, 20], [5, 21]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨0, 9⟩], ⟨6984, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 7⟩], ⟨8304, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨21, 0⟩, ⟨3, 0⟩, ⟨12, 0⟩, ⟨0, 5⟩], ⟨22548, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [12, 15, 27], [13, 14, 16, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [5, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 1, 1, 2, 2, 16, 16, 16, 3, 3, 3], [1, 1, 2, 2, 16, 16, 16, 3, 3, 3], [8, 7, 7, 16, 16, 16, 3, 3, 3], [7, 7, 16, 16, 16, 3, 3, 3], [1, 16, 16, 16, 3, 3, 3], [16, 16, 16, 3, 3, 3], [1, 3, 17, 17, 17], [3, 17, 17, 17], [17, 17, 17], [12, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0349 w150MassD6Chunk0349_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0350 w150MassD6Chunk0350_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691429725775182545921287704398240200595442038431765249901645484328077781630976⟩

theorem w150D6Packet0241_misc : w150D6Packet0241Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0241_vertices01 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0241_vertices02 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0241_vertices03 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0241_vertices04 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0241_vertices05 : sliceAll w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0241_vertices_all : sliceLedger w150D6Packet0241Packet.geometry.vertices (fastVertexTest w150D6Packet0241Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_vertices01, w150D6Packet0241_vertices02, w150D6Packet0241_vertices03, w150D6Packet0241_vertices04, w150D6Packet0241_vertices05] <;> decide

theorem w150D6Packet0241_vertices_all_standard : sliceLedger w150D6Packet0241Packet.geometry.vertices (w150D6Packet0241Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0241_vertices_all

theorem w150D6Packet0241_planes01 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes02 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes03 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes04 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes05 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes06 : sliceAll w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0241_planes_all : sliceLedger w150D6Packet0241Packet.geometry.planes (fun G => G.check w150D6Packet0241Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_planes01, w150D6Packet0241_planes02, w150D6Packet0241_planes03, w150D6Packet0241_planes04, w150D6Packet0241_planes05, w150D6Packet0241_planes06] <;> decide

theorem w150D6Packet0241_pairs01 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs02 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs03 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs04 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs05 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs06 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs07 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs08 : sliceAll (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0241_pairs_all : sliceLedger (List.range w150D6Packet0241Packet.geometry.faces.length) w150D6Packet0241Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_pairs01, w150D6Packet0241_pairs02, w150D6Packet0241_pairs03, w150D6Packet0241_pairs04, w150D6Packet0241_pairs05, w150D6Packet0241_pairs06, w150D6Packet0241_pairs07, w150D6Packet0241_pairs08] <;> decide

theorem w150D6Packet0241_volumes01 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes02 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes03 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes04 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes05 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes06 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes07 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes08 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes09 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes10 : sliceAll (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0241_volumes_all : sliceLedger (List.finRange w150D6Packet0241Packet.masses.length) (w150D6Packet0241Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0241_volumes01, w150D6Packet0241_volumes02, w150D6Packet0241_volumes03, w150D6Packet0241_volumes04, w150D6Packet0241_volumes05, w150D6Packet0241_volumes06, w150D6Packet0241_volumes07, w150D6Packet0241_volumes08, w150D6Packet0241_volumes09, w150D6Packet0241_volumes10] <;> decide

def w150D6Packet0241 : List (ChamberPacket 5) := [w150D6Packet0241Packet]

theorem w150D6Packet0241_checked : w150D6Packet0241.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0241_misc w150D6Packet0241_vertices_all_standard w150D6Packet0241_planes_all w150D6Packet0241_pairs_all w150D6Packet0241_volumes_all, rfl⟩

theorem w150D6Packet0241_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0241) 32651735040000000000000 37464768000 = true := by decide +kernel


end Goldbach.DS7.Finite
