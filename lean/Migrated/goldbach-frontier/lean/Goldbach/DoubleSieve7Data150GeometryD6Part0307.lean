import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part084
import Goldbach.DoubleSieve7Data150MassD6Part085
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0307Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8990, 9580, 10592, 11374, 12120, 12144], 18⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![480, 480, 636, 660, 672, 672], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![480, 558, 558, 660, 672, 672], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 8, 9, 7, 5], ![0, 10, 8, 6, 7, 5], ![0, 10, 8, 6, 4, 5], ![0, 10, 11, 6, 7, 5], ![0, 10, 11, 6, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 11, 14, 7, 5], ![0, 10, 11, 14, 13, 5], ![0, 10, 15, 9, 7, 5], ![0, 10, 15, 14, 7, 5], ![0, 10, 15, 14, 13, 5], ![0, 16, 2, 3, 4, 5], ![0, 16, 2, 6, 7, 5], ![0, 16, 2, 6, 4, 5], ![0, 16, 17, 3, 4, 5], ![0, 16, 17, 12, 4, 5], ![0, 16, 17, 12, 13, 5], ![0, 16, 11, 6, 7, 5], ![0, 16, 11, 6, 4, 5], ![0, 16, 11, 12, 4, 5], ![0, 16, 11, 12, 13, 5], ![0, 16, 11, 14, 7, 5], ![0, 16, 11, 14, 13, 5]], [
      ⟨⟨![⟨41, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨152568, 0⟩⟩, [0, 18], [1, 2, 19, 20]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨43, 0⟩, ⟨41, 0⟩], ⟨122328, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 15], [9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 86⟩], ⟨0, 152568⟩⟩, [1, 4, 7, 9, 19, 24], [2, 5, 8, 10, 20, 25]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩, ⟨0, 43⟩, ⟨0, 41⟩], ⟨0, 122328⟩⟩, [3, 6], [4, 5, 7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨24720, 0⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 41⟩, ⟨0, 39⟩], ⟨0, 115356⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [9, 10, 13, 16, 18, 19, 20, 24, 25, 28], [11, 12, 14, 17, 21, 22, 23, 26, 27, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [9, 10, 24, 25], [13, 14, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨115356, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [11, 22, 26], [12, 23, 27]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [11, 12, 26, 27], [13, 14, 28, 29]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 69084⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨82, 0⟩], ⟨144252, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 3, 3, 3, 3, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [4, 8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 12, 12, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [12, 12, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 8, 8, 8, 13, 13, 13, 13, 13, 13], [4, 8, 8, 8, 13, 13, 13, 13, 13, 13], [8, 8, 8, 13, 13, 13, 13, 13, 13], [14, 14, 15, 15, 15, 15, 15, 15], [11, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15], [4, 8, 8, 9, 9], [8, 8, 9, 9], [11, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0504 w150MassD6Chunk0504_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0505 w150MassD6Chunk0505_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0506 w150MassD6Chunk0506_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476655364524677730203179178704658711146408524837289984⟩

theorem w150D6Packet0307_misc : w150D6Packet0307Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0307_vertices01 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0307_vertices02 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0307_vertices03 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0307_vertices04 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0307_vertices05 : sliceAll w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0307_vertices_all : sliceLedger w150D6Packet0307Packet.geometry.vertices (fastVertexTest w150D6Packet0307Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_vertices01, w150D6Packet0307_vertices02, w150D6Packet0307_vertices03, w150D6Packet0307_vertices04, w150D6Packet0307_vertices05] <;> decide

theorem w150D6Packet0307_vertices_all_standard : sliceLedger w150D6Packet0307Packet.geometry.vertices (w150D6Packet0307Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0307_vertices_all

theorem w150D6Packet0307_planes01 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0307_planes02 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0307_planes03 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0307_planes04 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0307_planes05 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0307_planes06 : sliceAll w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0307_planes_all : sliceLedger w150D6Packet0307Packet.geometry.planes (fun G => G.check w150D6Packet0307Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_planes01, w150D6Packet0307_planes02, w150D6Packet0307_planes03, w150D6Packet0307_planes04, w150D6Packet0307_planes05, w150D6Packet0307_planes06] <;> decide

theorem w150D6Packet0307_pairs01 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs02 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs03 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs04 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs05 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs06 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs07 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs08 : sliceAll (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0307_pairs_all : sliceLedger (List.range w150D6Packet0307Packet.geometry.faces.length) w150D6Packet0307Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_pairs01, w150D6Packet0307_pairs02, w150D6Packet0307_pairs03, w150D6Packet0307_pairs04, w150D6Packet0307_pairs05, w150D6Packet0307_pairs06, w150D6Packet0307_pairs07, w150D6Packet0307_pairs08] <;> decide

theorem w150D6Packet0307_volumes01 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes02 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes03 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes04 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes05 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes06 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes07 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes08 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes09 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes10 : sliceAll (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0307_volumes_all : sliceLedger (List.finRange w150D6Packet0307Packet.masses.length) (w150D6Packet0307Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0307_volumes01, w150D6Packet0307_volumes02, w150D6Packet0307_volumes03, w150D6Packet0307_volumes04, w150D6Packet0307_volumes05, w150D6Packet0307_volumes06, w150D6Packet0307_volumes07, w150D6Packet0307_volumes08, w150D6Packet0307_volumes09, w150D6Packet0307_volumes10] <;> decide

def w150D6Packet0307 : List (ChamberPacket 5) := [w150D6Packet0307Packet]

theorem w150D6Packet0307_checked : w150D6Packet0307.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0307_misc w150D6Packet0307_vertices_all_standard w150D6Packet0307_planes_all w150D6Packet0307_pairs_all w150D6Packet0307_volumes_all, rfl⟩

theorem w150D6Packet0307_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0307) 32651735040000000000000 14305536000 = true := by decide +kernel


end Goldbach.DS7.Finite
