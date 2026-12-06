import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part010
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0043Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9576, 9636, 10572, 11223, 11661, 12132], 18⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 5], ![0, 1, 11, 12, 6, 5], ![0, 1, 11, 12, 9, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 4, 5, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 5, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 10, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 6, 5], ![0, 16, 14, 2, 5, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 6, 5], ![0, 16, 1, 2, 5, 7], ![0, 16, 1, 12, 6, 5], ![0, 16, 1, 12, 9, 5], ![0, 16, 1, 9, 5, 7], ![0, 16, 1, 9, 10, 7]], [
      ⟨⟨![⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [0, 6, 12], [1, 7, 13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨44880, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [0, 1, 2, 6, 7, 10, 18, 24, 25, 26], [3, 4, 5, 8, 9, 11, 19, 27, 28, 29]⟩,
      ⟨⟨![⟨27, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨91752, 0⟩⟩, [0, 1, 2, 24, 25], [6, 7, 8, 9, 10, 11, 26, 27]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨22440, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨36, 0⟩, ⟨24, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨92712, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨15624, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨36, 0⟩, ⟨24, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨92712, 0⟩⟩, [4, 28], [5, 29]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩], ⟨114192, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨108336, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨38064, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 45756⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨33, 0⟩, ⟨33, 0⟩, ⟨33, 0⟩, ⟨37, 0⟩], ⟨99132, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 22440⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 2, 2, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [2, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [12, 15, 18, 18, 18, 18, 18, 18], [15, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [1, 3, 3, 2, 2], [3, 3, 2, 2], [2, 19, 19], [19, 19], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0056 w150MassD6Chunk0056_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0057 w150MassD6Chunk0057_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0058 w150MassD6Chunk0058_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882225567546629979225522707782060141295233670827737088⟩

theorem w150D6Packet0043_misc : w150D6Packet0043Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0043_vertices01 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0043_vertices02 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0043_vertices03 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0043_vertices04 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0043_vertices05 : sliceAll w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0043_vertices_all : sliceLedger w150D6Packet0043Packet.geometry.vertices (fastVertexTest w150D6Packet0043Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_vertices01, w150D6Packet0043_vertices02, w150D6Packet0043_vertices03, w150D6Packet0043_vertices04, w150D6Packet0043_vertices05] <;> decide

theorem w150D6Packet0043_vertices_all_standard : sliceLedger w150D6Packet0043Packet.geometry.vertices (w150D6Packet0043Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0043_vertices_all

theorem w150D6Packet0043_planes01 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes02 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes03 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes04 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes05 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes06 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0043_planes07 : sliceAll w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0043_planes_all : sliceLedger w150D6Packet0043Packet.geometry.planes (fun G => G.check w150D6Packet0043Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_planes01, w150D6Packet0043_planes02, w150D6Packet0043_planes03, w150D6Packet0043_planes04, w150D6Packet0043_planes05, w150D6Packet0043_planes06, w150D6Packet0043_planes07] <;> decide

theorem w150D6Packet0043_pairs01 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs02 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs03 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs04 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs05 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs06 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs07 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs08 : sliceAll (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0043_pairs_all : sliceLedger (List.range w150D6Packet0043Packet.geometry.faces.length) w150D6Packet0043Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_pairs01, w150D6Packet0043_pairs02, w150D6Packet0043_pairs03, w150D6Packet0043_pairs04, w150D6Packet0043_pairs05, w150D6Packet0043_pairs06, w150D6Packet0043_pairs07, w150D6Packet0043_pairs08] <;> decide

theorem w150D6Packet0043_volumes01 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes02 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes03 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes04 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes05 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes06 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes07 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes08 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes09 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes10 : sliceAll (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0043_volumes_all : sliceLedger (List.finRange w150D6Packet0043Packet.masses.length) (w150D6Packet0043Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0043_volumes01, w150D6Packet0043_volumes02, w150D6Packet0043_volumes03, w150D6Packet0043_volumes04, w150D6Packet0043_volumes05, w150D6Packet0043_volumes06, w150D6Packet0043_volumes07, w150D6Packet0043_volumes08, w150D6Packet0043_volumes09, w150D6Packet0043_volumes10] <;> decide

def w150D6Packet0043 : List (ChamberPacket 5) := [w150D6Packet0043Packet]

theorem w150D6Packet0043_checked : w150D6Packet0043.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0043_misc w150D6Packet0043_vertices_all_standard w150D6Packet0043_planes_all w150D6Packet0043_pairs_all w150D6Packet0043_volumes_all, rfl⟩

theorem w150D6Packet0043_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0043) 32651735040000000000000 14540659200 = true := by decide +kernel


end Goldbach.DS7.Finite
