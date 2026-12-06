import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part059
import Goldbach.DoubleSieve7Data150MassD6Part060
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0243Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9764, 10544, 11504, 11920, 13320, 14948], 20⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 12, 2], ![0, 9, 13, 2, 3, 4], ![0, 9, 13, 14, 2, 4], ![0, 9, 13, 14, 12, 2], ![0, 9, 13, 11, 12, 2], ![0, 15, 10, 11, 12, 2], ![0, 15, 16, 11, 12, 2], ![0, 15, 16, 17, 1, 2], ![0, 15, 16, 17, 12, 2], ![0, 18, 1, 2, 3, 4], ![0, 18, 1, 6, 3, 4], ![0, 18, 1, 6, 7, 4], ![0, 18, 19, 1, 2, 4], ![0, 18, 19, 1, 7, 4], ![0, 18, 19, 14, 2, 4], ![0, 18, 19, 14, 12, 2], ![0, 18, 19, 17, 1, 2], ![0, 18, 19, 17, 12, 2], ![0, 18, 13, 2, 3, 4], ![0, 18, 13, 14, 2, 4], ![0, 18, 13, 14, 12, 2], ![0, 18, 13, 11, 12, 2], ![0, 18, 16, 11, 12, 2], ![0, 18, 16, 17, 1, 2], ![0, 18, 16, 17, 12, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨10392, 0⟩⟩, [0, 14, 17], [1, 2, 3, 15, 16, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 12, 14, 15, 16, 17, 18, 21, 28], [4, 5, 6, 7, 8, 9, 13, 19, 20, 22, 23, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 14, 15, 16], [10, 11, 12, 13, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 4⟩, ⟨17, 0⟩, ⟨0, 13⟩], ⟨4104, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [4, 6, 23], [5, 9, 26]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [4, 5, 6, 7, 8, 9, 23, 24, 25, 26], [10, 11, 12, 13, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [4, 5, 6, 7, 8, 9], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨51624, 0⟩⟩, [5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [6, 23], [7, 8, 24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [7, 19, 24], [8, 20, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [7, 8, 24, 25], [9, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [11, 27], [12, 13, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [14, 15, 16], [17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 4416⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [17, 18], [21, 22]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨15024, 0⟩⟩, [17, 18, 19, 20, 21, 22], [23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [17, 18, 19, 20, 21, 22], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [19, 20], [21, 22]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 10, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 6, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 16, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [1, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [0, 0, 17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [18, 17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [17, 17, 17, 17, 17, 17, 1, 1, 1, 1, 2, 2, 2], [0, 1, 1, 19, 19, 20, 20, 20, 20, 21, 21, 21], [1, 1, 19, 19, 20, 20, 20, 20, 21, 21, 21], [12, 22, 22, 20, 20, 20, 20, 21, 21, 21], [22, 22, 20, 20, 20, 20, 21, 21, 21], [1, 20, 20, 20, 20, 21, 21, 21], [20, 20, 20, 20, 21, 21, 21], [11, 11, 6, 8, 8, 8], [12, 13, 8, 8, 8], [13, 8, 8, 8], [8, 8, 8], [16, 16], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0351 w150MassD6Chunk0351_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0352 w150MassD6Chunk0352_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0353 w150MassD6Chunk0353_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0354 w150MassD6Chunk0354_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0355 w150MassD6Chunk0355_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0356 w150MassD6Chunk0356_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725768442559254500044449573446649462559548872577819615995769048612732928⟩

theorem w150D6Packet0243_misc : w150D6Packet0243Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0243_vertices01 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0243_vertices02 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0243_vertices03 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0243_vertices04 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0243_vertices05 : sliceAll w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0243_vertices_all : sliceLedger w150D6Packet0243Packet.geometry.vertices (fastVertexTest w150D6Packet0243Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_vertices01, w150D6Packet0243_vertices02, w150D6Packet0243_vertices03, w150D6Packet0243_vertices04, w150D6Packet0243_vertices05] <;> decide

theorem w150D6Packet0243_vertices_all_standard : sliceLedger w150D6Packet0243Packet.geometry.vertices (w150D6Packet0243Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0243_vertices_all

theorem w150D6Packet0243_planes01 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes02 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes03 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes04 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes05 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes06 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes07 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0243_planes08 : sliceAll w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0243_planes_all : sliceLedger w150D6Packet0243Packet.geometry.planes (fun G => G.check w150D6Packet0243Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_planes01, w150D6Packet0243_planes02, w150D6Packet0243_planes03, w150D6Packet0243_planes04, w150D6Packet0243_planes05, w150D6Packet0243_planes06, w150D6Packet0243_planes07, w150D6Packet0243_planes08] <;> decide

theorem w150D6Packet0243_pairs01 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs02 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs03 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs04 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs05 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs06 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs07 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs08 : sliceAll (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0243_pairs_all : sliceLedger (List.range w150D6Packet0243Packet.geometry.faces.length) w150D6Packet0243Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_pairs01, w150D6Packet0243_pairs02, w150D6Packet0243_pairs03, w150D6Packet0243_pairs04, w150D6Packet0243_pairs05, w150D6Packet0243_pairs06, w150D6Packet0243_pairs07, w150D6Packet0243_pairs08] <;> decide

theorem w150D6Packet0243_volumes01 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes02 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes03 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes04 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes05 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes06 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes07 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes08 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes09 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes10 : sliceAll (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0243_volumes_all : sliceLedger (List.finRange w150D6Packet0243Packet.masses.length) (w150D6Packet0243Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0243_volumes01, w150D6Packet0243_volumes02, w150D6Packet0243_volumes03, w150D6Packet0243_volumes04, w150D6Packet0243_volumes05, w150D6Packet0243_volumes06, w150D6Packet0243_volumes07, w150D6Packet0243_volumes08, w150D6Packet0243_volumes09, w150D6Packet0243_volumes10] <;> decide

def w150D6Packet0243 : List (ChamberPacket 5) := [w150D6Packet0243Packet]

theorem w150D6Packet0243_checked : w150D6Packet0243.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0243_misc w150D6Packet0243_vertices_all_standard w150D6Packet0243_planes_all w150D6Packet0243_pairs_all w150D6Packet0243_volumes_all, rfl⟩

theorem w150D6Packet0243_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0243) 32651735040000000000000 887089190400 = true := by decide +kernel


end Goldbach.DS7.Finite
