import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part084
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0305Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8830, 9644, 10720, 11342, 12120, 12144], 18⟩, [⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 9, 7, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 12, 13, 3], ![0, 10, 11, 12, 3, 4], ![0, 10, 11, 3, 4, 5], ![0, 10, 14, 15, 2, 3], ![0, 10, 14, 15, 13, 3], ![0, 10, 14, 2, 3, 4], ![0, 10, 14, 2, 6, 4], ![0, 10, 14, 12, 13, 3], ![0, 10, 14, 12, 3, 4], ![0, 16, 17, 1, 2, 3], ![0, 16, 17, 15, 2, 3], ![0, 16, 17, 15, 13, 3], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 6, 4], ![0, 16, 1, 8, 6, 4], ![0, 16, 14, 15, 2, 3], ![0, 16, 14, 15, 13, 3], ![0, 16, 14, 2, 3, 4], ![0, 16, 14, 2, 6, 4], ![0, 16, 14, 12, 13, 3], ![0, 16, 14, 12, 3, 4]], [
      ⟨⟨![⟨42, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨44, 0⟩, ⟨73, 0⟩], ⟨129168, 0⟩⟩, [0, 21], [1, 2, 22]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨14, 0⟩], ⟨49464, 0⟩⟩, [0, 1, 2, 21, 22], [3, 4, 5, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 18, 21, 22, 23], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨29232, 0⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 44⟩, ⟨0, 73⟩], ⟨0, 129168⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 29⟩, ⟨0, 27⟩, ⟨0, 44⟩, ⟨0, 28⟩], ⟨0, 98928⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨135, 0⟩, ⟨90, 0⟩, ⟨90, 0⟩, ⟨139, 0⟩, ⟨180, 0⟩], ⟨376860, 0⟩⟩, [6, 14, 26], [7, 8, 15, 27]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8, 12, 14, 15, 19, 24, 26, 27], [9, 10, 11, 13, 16, 17, 20, 25, 28, 29]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 60060⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133812, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 135⟩, ⟨0, 92⟩, ⟨0, 88⟩, ⟨0, 139⟩, ⟨0, 180⟩], ⟨0, 376860⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨12936, 0⟩⟩, [9, 16, 28], [10, 17, 29]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨25872, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨92, 0⟩], ⟨165396, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨60060, 0⟩⟩, [12, 13, 24, 25], [14, 15, 26, 27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 92⟩], ⟨0, 165396⟩⟩, [12, 13, 24, 25], [16, 17, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 133812⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 13, 13, 13, 13, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [2, 2, 16, 16, 16, 17, 17, 17, 17, 17, 17], [7, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [0, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [7, 14, 14, 15, 15], [14, 14, 15, 15], [6, 7, 7], [7, 7], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0500 w150MassD6Chunk0500_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0501 w150MassD6Chunk0501_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0502 w150MassD6Chunk0502_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0503 w150MassD6Chunk0503_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072661325749482143655382903321681476652442235026914750322553446496861004109727666274304⟩

theorem w150D6Packet0305_misc : w150D6Packet0305Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0305_vertices01 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0305_vertices02 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0305_vertices03 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0305_vertices04 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0305_vertices05 : sliceAll w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0305_vertices_all : sliceLedger w150D6Packet0305Packet.geometry.vertices (fastVertexTest w150D6Packet0305Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_vertices01, w150D6Packet0305_vertices02, w150D6Packet0305_vertices03, w150D6Packet0305_vertices04, w150D6Packet0305_vertices05] <;> decide

theorem w150D6Packet0305_vertices_all_standard : sliceLedger w150D6Packet0305Packet.geometry.vertices (w150D6Packet0305Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0305_vertices_all

theorem w150D6Packet0305_planes01 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes02 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes03 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes04 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes05 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes06 : sliceAll w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0305_planes_all : sliceLedger w150D6Packet0305Packet.geometry.planes (fun G => G.check w150D6Packet0305Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_planes01, w150D6Packet0305_planes02, w150D6Packet0305_planes03, w150D6Packet0305_planes04, w150D6Packet0305_planes05, w150D6Packet0305_planes06] <;> decide

theorem w150D6Packet0305_pairs01 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs02 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs03 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs04 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs05 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs06 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs07 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs08 : sliceAll (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0305_pairs_all : sliceLedger (List.range w150D6Packet0305Packet.geometry.faces.length) w150D6Packet0305Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_pairs01, w150D6Packet0305_pairs02, w150D6Packet0305_pairs03, w150D6Packet0305_pairs04, w150D6Packet0305_pairs05, w150D6Packet0305_pairs06, w150D6Packet0305_pairs07, w150D6Packet0305_pairs08] <;> decide

theorem w150D6Packet0305_volumes01 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes02 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes03 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes04 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes05 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes06 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes07 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes08 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes09 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes10 : sliceAll (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0305_volumes_all : sliceLedger (List.finRange w150D6Packet0305Packet.masses.length) (w150D6Packet0305Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0305_volumes01, w150D6Packet0305_volumes02, w150D6Packet0305_volumes03, w150D6Packet0305_volumes04, w150D6Packet0305_volumes05, w150D6Packet0305_volumes06, w150D6Packet0305_volumes07, w150D6Packet0305_volumes08, w150D6Packet0305_volumes09, w150D6Packet0305_volumes10] <;> decide

def w150D6Packet0305 : List (ChamberPacket 5) := [w150D6Packet0305Packet]

theorem w150D6Packet0305_checked : w150D6Packet0305.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0305_misc w150D6Packet0305_vertices_all_standard w150D6Packet0305_planes_all w150D6Packet0305_pairs_all w150D6Packet0305_volumes_all, rfl⟩

theorem w150D6Packet0305_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0305) 32651735040000000000000 16180416000 = true := by decide +kernel


end Goldbach.DS7.Finite
