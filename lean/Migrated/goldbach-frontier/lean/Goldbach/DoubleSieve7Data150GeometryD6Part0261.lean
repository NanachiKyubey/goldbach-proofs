import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part070
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0261Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9060, 9588, 10548, 11400, 11988, 12216], 18⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 11, 6, 4], ![0, 1, 8, 11, 9, 4], ![0, 1, 12, 7, 6, 4], ![0, 1, 12, 11, 6, 4], ![0, 1, 12, 11, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 4], ![0, 13, 2, 7, 6, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 8, 3, 4, 5], ![0, 16, 8, 3, 6, 4], ![0, 16, 8, 9, 4, 5], ![0, 16, 8, 9, 10, 5], ![0, 16, 8, 11, 6, 4], ![0, 16, 8, 11, 9, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 9, 4, 5], ![0, 16, 17, 9, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 3, 12, 15, 18, 24], [1, 4, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [0, 1, 2, 3, 4, 18, 19], [7, 8, 9, 10, 11, 22, 23]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [3, 4, 18, 19], [5, 6, 20, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨48396, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 65556⟩⟩, [5, 20], [6, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨37, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨48396, 0⟩⟩, [5, 6, 20, 21], [7, 8, 22, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 35076⟩⟩, [7, 10, 22], [8, 11, 23]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 35076⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [27], [28]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [1, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13], [0, 6, 6, 3, 3, 4, 4, 4, 15, 15, 15], [6, 6, 3, 3, 4, 4, 4, 15, 15, 15], [8, 9, 9, 4, 4, 4, 15, 15, 15], [9, 9, 4, 4, 4, 15, 15, 15], [10, 4, 4, 4, 15, 15, 15], [4, 4, 4, 15, 15, 15], [0, 14, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [17, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0418 w150MassD6Chunk0418_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0419 w150MassD6Chunk0419_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498887608714126928905122920202654858798481866227712⟩

theorem w150D6Packet0261_misc : w150D6Packet0261Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0261_vertices01 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0261_vertices02 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0261_vertices03 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0261_vertices04 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0261_vertices05 : sliceAll w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0261_vertices_all : sliceLedger w150D6Packet0261Packet.geometry.vertices (fastVertexTest w150D6Packet0261Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_vertices01, w150D6Packet0261_vertices02, w150D6Packet0261_vertices03, w150D6Packet0261_vertices04, w150D6Packet0261_vertices05] <;> decide

theorem w150D6Packet0261_vertices_all_standard : sliceLedger w150D6Packet0261Packet.geometry.vertices (w150D6Packet0261Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0261_vertices_all

theorem w150D6Packet0261_planes01 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes02 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes03 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes04 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes05 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes06 : sliceAll w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0261_planes_all : sliceLedger w150D6Packet0261Packet.geometry.planes (fun G => G.check w150D6Packet0261Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_planes01, w150D6Packet0261_planes02, w150D6Packet0261_planes03, w150D6Packet0261_planes04, w150D6Packet0261_planes05, w150D6Packet0261_planes06] <;> decide

theorem w150D6Packet0261_pairs01 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs02 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs03 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs04 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs05 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs06 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs07 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs08 : sliceAll (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0261_pairs_all : sliceLedger (List.range w150D6Packet0261Packet.geometry.faces.length) w150D6Packet0261Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_pairs01, w150D6Packet0261_pairs02, w150D6Packet0261_pairs03, w150D6Packet0261_pairs04, w150D6Packet0261_pairs05, w150D6Packet0261_pairs06, w150D6Packet0261_pairs07, w150D6Packet0261_pairs08] <;> decide

theorem w150D6Packet0261_volumes01 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes02 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes03 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes04 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes05 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes06 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes07 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes08 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes09 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes10 : sliceAll (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0261_volumes_all : sliceLedger (List.finRange w150D6Packet0261Packet.masses.length) (w150D6Packet0261Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0261_volumes01, w150D6Packet0261_volumes02, w150D6Packet0261_volumes03, w150D6Packet0261_volumes04, w150D6Packet0261_volumes05, w150D6Packet0261_volumes06, w150D6Packet0261_volumes07, w150D6Packet0261_volumes08, w150D6Packet0261_volumes09, w150D6Packet0261_volumes10] <;> decide

def w150D6Packet0261 : List (ChamberPacket 5) := [w150D6Packet0261Packet]

theorem w150D6Packet0261_checked : w150D6Packet0261.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0261_misc w150D6Packet0261_vertices_all_standard w150D6Packet0261_planes_all w150D6Packet0261_pairs_all w150D6Packet0261_volumes_all, rfl⟩

theorem w150D6Packet0261_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0261) 32651735040000000000000 66507264000 = true := by decide +kernel


end Goldbach.DS7.Finite
