import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part010
import Goldbach.DoubleSieve7Data150MassD6Part011
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0044Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11608, 11952, 13328, 13490, 13986, 14836], 22⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩, ⟨![1674, 1674, 1808, 1808, 1808, 2028], 3⟩, ⟨![558, 558, 574, 574, 660, 676], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 5, 10], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 7, 5, 10], ![0, 1, 11, 7, 12, 10], ![0, 1, 11, 6, 7, 5], ![0, 1, 11, 6, 4, 5], ![0, 1, 11, 9, 5, 10], ![0, 1, 11, 9, 4, 5], ![0, 13, 8, 3, 4, 5], ![0, 13, 8, 9, 5, 10], ![0, 13, 8, 9, 4, 5], ![0, 13, 14, 9, 5, 10], ![0, 13, 14, 9, 4, 5], ![0, 13, 14, 15, 5, 10], ![0, 16, 11, 7, 5, 10], ![0, 16, 11, 7, 12, 10], ![0, 16, 11, 6, 7, 5], ![0, 16, 11, 6, 4, 5], ![0, 16, 11, 9, 5, 10], ![0, 16, 11, 9, 4, 5], ![0, 16, 17, 7, 5, 10], ![0, 16, 17, 7, 12, 10], ![0, 16, 17, 15, 5, 10], ![0, 16, 14, 9, 5, 10], ![0, 16, 14, 9, 4, 5], ![0, 16, 14, 15, 5, 10]], [
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨111552, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 12372⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 37⟩, ⟨0, 41⟩], ⟨0, 114192⟩⟩, [1, 8, 20], [2, 9, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [3, 12], [4, 5, 13, 14]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩], ⟨123924, 0⟩⟩, [3, 4, 5, 12, 13, 14, 15, 16, 17], [6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨47, 0⟩, ⟨0, 8⟩], ⟨0, 0⟩⟩, [4, 10, 13, 15, 22, 27], [5, 11, 14, 16, 23, 28]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨56, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩], ⟨125904, 0⟩⟩, [6, 18], [7, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨11, 0⟩], ⟨38064, 0⟩⟩, [6, 7, 18, 19], [8, 9, 20, 21]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 45⟩], ⟨0, 125904⟩⟩, [6, 7, 18, 19, 24, 25, 26], [10, 11, 22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 57⟩, ⟨0, 57⟩], ⟨0, 161040⟩⟩, [8, 9, 20, 21], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 36300⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 43⟩, ⟨39, 0⟩, ⟨0, 47⟩, ⟨8, 0⟩], ⟨0, 0⟩⟩, [15, 16, 27, 28], [17, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 11⟩], ⟨0, 38064⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 58⟩, ⟨0, 51⟩, ⟨0, 57⟩, ⟨0, 57⟩], ⟨0, 161040⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨11712, 0⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 11712⟩⟩, [24, 25], [26]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [13, 13, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 11, 11, 15, 15, 15, 16, 16, 16], [10, 10, 11, 11, 15, 15, 15, 16, 16, 16], [5, 12, 12, 15, 15, 15, 16, 16, 16], [12, 12, 15, 15, 15, 16, 16, 16], [8, 15, 15, 15, 16, 16, 16], [15, 15, 15, 16, 16, 16], [17, 18, 11, 11, 11], [18, 11, 11, 11], [11, 11, 11], [8, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0059 w150MassD6Chunk0059_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0060 w150MassD6Chunk0060_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0061 w150MassD6Chunk0061_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0062 w150MassD6Chunk0062_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882225568304855315975561200836749077577799781536759808⟩

theorem w150D6Packet0044_misc : w150D6Packet0044Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0044_vertices01 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0044_vertices02 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0044_vertices03 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0044_vertices04 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0044_vertices05 : sliceAll w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0044_vertices_all : sliceLedger w150D6Packet0044Packet.geometry.vertices (fastVertexTest w150D6Packet0044Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_vertices01, w150D6Packet0044_vertices02, w150D6Packet0044_vertices03, w150D6Packet0044_vertices04, w150D6Packet0044_vertices05] <;> decide

theorem w150D6Packet0044_vertices_all_standard : sliceLedger w150D6Packet0044Packet.geometry.vertices (w150D6Packet0044Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0044_vertices_all

theorem w150D6Packet0044_planes01 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes02 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes03 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes04 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes05 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes06 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0044_planes07 : sliceAll w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0044_planes_all : sliceLedger w150D6Packet0044Packet.geometry.planes (fun G => G.check w150D6Packet0044Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_planes01, w150D6Packet0044_planes02, w150D6Packet0044_planes03, w150D6Packet0044_planes04, w150D6Packet0044_planes05, w150D6Packet0044_planes06, w150D6Packet0044_planes07] <;> decide

theorem w150D6Packet0044_pairs01 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs02 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs03 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs04 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs05 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs06 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs07 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs08 : sliceAll (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0044_pairs_all : sliceLedger (List.range w150D6Packet0044Packet.geometry.faces.length) w150D6Packet0044Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_pairs01, w150D6Packet0044_pairs02, w150D6Packet0044_pairs03, w150D6Packet0044_pairs04, w150D6Packet0044_pairs05, w150D6Packet0044_pairs06, w150D6Packet0044_pairs07, w150D6Packet0044_pairs08] <;> decide

theorem w150D6Packet0044_volumes01 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes02 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes03 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes04 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes05 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes06 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes07 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes08 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes09 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes10 : sliceAll (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0044_volumes_all : sliceLedger (List.finRange w150D6Packet0044Packet.masses.length) (w150D6Packet0044Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0044_volumes01, w150D6Packet0044_volumes02, w150D6Packet0044_volumes03, w150D6Packet0044_volumes04, w150D6Packet0044_volumes05, w150D6Packet0044_volumes06, w150D6Packet0044_volumes07, w150D6Packet0044_volumes08, w150D6Packet0044_volumes09, w150D6Packet0044_volumes10] <;> decide

def w150D6Packet0044 : List (ChamberPacket 5) := [w150D6Packet0044Packet]

theorem w150D6Packet0044_checked : w150D6Packet0044.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0044_misc w150D6Packet0044_vertices_all_standard w150D6Packet0044_planes_all w150D6Packet0044_pairs_all w150D6Packet0044_volumes_all, rfl⟩

theorem w150D6Packet0044_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0044) 32651735040000000000000 122136272000 = true := by decide +kernel


end Goldbach.DS7.Finite
