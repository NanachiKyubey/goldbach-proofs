import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part056
import Goldbach.DoubleSieve7Data150MassD6Part057
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0237Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8860, 9328, 10330, 10526, 11988, 13768], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 6, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 12, 7, 6, 5], ![0, 1, 12, 11, 6, 5], ![0, 1, 12, 11, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 8, 3, 4, 5], ![0, 16, 8, 3, 6, 5], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 6, 5], ![0, 16, 8, 11, 10, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 9, 4, 5], ![0, 16, 17, 9, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 3, 12, 15, 18, 24], [1, 4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [0, 1, 2, 12, 13, 14, 15, 16, 17], [3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨16, 0⟩], ⟨11880, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [3, 4, 18, 19, 24, 25, 26], [5, 6, 20, 21, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 4, 5, 18, 19, 20, 27], [6, 7, 8, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [5, 6, 20, 21], [7, 8, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [7, 10, 22], [8, 11, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 51624⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 51624⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 2484⟩⟩, [18, 19, 20, 21, 22, 23, 27, 28], [24, 25, 26, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 9, 9, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [12, 12, 12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [13, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [0, 6, 6, 7, 7, 14, 14, 14, 15, 15, 15], [6, 6, 7, 7, 14, 14, 14, 15, 15, 15], [7, 9, 9, 14, 14, 14, 15, 15, 15], [9, 9, 14, 14, 14, 15, 15, 15], [10, 14, 14, 14, 15, 15, 15], [14, 14, 14, 15, 15, 15], [0, 13, 6, 6, 6], [13, 6, 6, 6], [6, 6, 6], [7, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0335 w150MassD6Chunk0335_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0336 w150MassD6Chunk0336_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0337 w150MassD6Chunk0337_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901347981691429725768445850263614686861657756587827674249882543291347262928775309950976⟩

theorem w150D6Packet0237_misc : w150D6Packet0237Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0237_vertices01 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0237_vertices02 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0237_vertices03 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0237_vertices04 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0237_vertices05 : sliceAll w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0237_vertices_all : sliceLedger w150D6Packet0237Packet.geometry.vertices (fastVertexTest w150D6Packet0237Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_vertices01, w150D6Packet0237_vertices02, w150D6Packet0237_vertices03, w150D6Packet0237_vertices04, w150D6Packet0237_vertices05] <;> decide

theorem w150D6Packet0237_vertices_all_standard : sliceLedger w150D6Packet0237Packet.geometry.vertices (w150D6Packet0237Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0237_vertices_all

theorem w150D6Packet0237_planes01 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0237_planes02 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0237_planes03 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0237_planes04 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0237_planes05 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0237_planes06 : sliceAll w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0237_planes_all : sliceLedger w150D6Packet0237Packet.geometry.planes (fun G => G.check w150D6Packet0237Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_planes01, w150D6Packet0237_planes02, w150D6Packet0237_planes03, w150D6Packet0237_planes04, w150D6Packet0237_planes05, w150D6Packet0237_planes06] <;> decide

theorem w150D6Packet0237_pairs01 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs02 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs03 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs04 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs05 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs06 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs07 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs08 : sliceAll (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0237_pairs_all : sliceLedger (List.range w150D6Packet0237Packet.geometry.faces.length) w150D6Packet0237Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_pairs01, w150D6Packet0237_pairs02, w150D6Packet0237_pairs03, w150D6Packet0237_pairs04, w150D6Packet0237_pairs05, w150D6Packet0237_pairs06, w150D6Packet0237_pairs07, w150D6Packet0237_pairs08] <;> decide

theorem w150D6Packet0237_volumes01 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes02 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes03 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes04 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes05 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes06 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes07 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes08 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes09 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes10 : sliceAll (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0237_volumes_all : sliceLedger (List.finRange w150D6Packet0237Packet.masses.length) (w150D6Packet0237Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0237_volumes01, w150D6Packet0237_volumes02, w150D6Packet0237_volumes03, w150D6Packet0237_volumes04, w150D6Packet0237_volumes05, w150D6Packet0237_volumes06, w150D6Packet0237_volumes07, w150D6Packet0237_volumes08, w150D6Packet0237_volumes09, w150D6Packet0237_volumes10] <;> decide

def w150D6Packet0237 : List (ChamberPacket 5) := [w150D6Packet0237Packet]

theorem w150D6Packet0237_checked : w150D6Packet0237.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0237_misc w150D6Packet0237_vertices_all_standard w150D6Packet0237_planes_all w150D6Packet0237_pairs_all w150D6Packet0237_volumes_all, rfl⟩

theorem w150D6Packet0237_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0237) 32651735040000000000000 667677686400 = true := by decide +kernel


end Goldbach.DS7.Finite
