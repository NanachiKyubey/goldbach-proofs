import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part008
import Goldbach.DoubleSieve7Data150MassD6Part009
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0041Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11268, 12324, 13360, 13436, 13976, 14836], 22⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 7, 3, 6], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 9, 11, 4, 5], ![0, 1, 9, 11, 12, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 5, 6], ![0, 1, 9, 12, 5, 6], ![0, 1, 9, 12, 10, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 7, 3, 6], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 7, 3], ![0, 13, 14, 15, 3, 4], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 7, 3], ![0, 16, 1, 9, 11, 4], ![0, 16, 1, 9, 3, 4], ![0, 16, 1, 8, 7, 3], ![0, 16, 1, 8, 9, 3], ![0, 16, 14, 2, 3, 4], ![0, 16, 14, 2, 7, 3], ![0, 16, 14, 15, 3, 4], ![0, 16, 17, 9, 11, 4], ![0, 16, 17, 9, 3, 4], ![0, 16, 17, 15, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [0, 12, 15, 18, 24], [1, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 91⟩, ⟨0, 9⟩, ⟨0, 95⟩, ⟨0, 90⟩], ⟨0, 171720⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨129, 0⟩, ⟨136, 0⟩, ⟨133, 0⟩, ⟨133, 0⟩, ⟨126, 0⟩], ⟨384372, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 18⟩], ⟨0, 54432⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 12600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨47736, 0⟩⟩, [4, 6, 8, 9], [5, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 156⟩, ⟨0, 247⟩, ⟨0, 169⟩, ⟨0, 247⟩, ⟨0, 252⟩], ⟨0, 632448⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 1980⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨95, 0⟩, ⟨147, 0⟩, ⟨13, 0⟩, ⟨78, 0⟩], ⟨230760, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨52, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨6192, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [18, 19, 22, 24, 25, 26], [20, 21, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨40, 0⟩], ⟨123924, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 20⟩], ⟨0, 61404⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 20412⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 39⟩, ⟨0, 29⟩], ⟨0, 78108⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩, ⟨2, 0⟩, ⟨12, 0⟩], ⟨41940, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 118932⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 40⟩, ⟨0, 40⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 38⟩], ⟨0, 116952⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 8, 8, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [0, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19], [16, 16, 17, 17, 18, 18, 18, 19, 19, 19], [20, 21, 21, 18, 18, 18, 19, 19, 19], [21, 21, 18, 18, 18, 19, 19, 19], [16, 18, 18, 18, 19, 19, 19], [18, 18, 18, 19, 19, 19], [0, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [22, 23], [23], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0048 w150MassD6Chunk0048_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0049 w150MassD6Chunk0049_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0050 w150MassD6Chunk0050_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0051 w150MassD6Chunk0051_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722716428517434037901374116000882222645256979163772666082523898291152934873656721408⟩

theorem w150D6Packet0041_misc : w150D6Packet0041Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0041_vertices01 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0041_vertices02 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0041_vertices03 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0041_vertices04 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0041_vertices05 : sliceAll w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0041_vertices_all : sliceLedger w150D6Packet0041Packet.geometry.vertices (fastVertexTest w150D6Packet0041Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_vertices01, w150D6Packet0041_vertices02, w150D6Packet0041_vertices03, w150D6Packet0041_vertices04, w150D6Packet0041_vertices05] <;> decide

theorem w150D6Packet0041_vertices_all_standard : sliceLedger w150D6Packet0041Packet.geometry.vertices (w150D6Packet0041Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0041_vertices_all

theorem w150D6Packet0041_planes01 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes02 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes03 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes04 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes05 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes06 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes07 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes08 : sliceAll w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0041_planes_all : sliceLedger w150D6Packet0041Packet.geometry.planes (fun G => G.check w150D6Packet0041Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_planes01, w150D6Packet0041_planes02, w150D6Packet0041_planes03, w150D6Packet0041_planes04, w150D6Packet0041_planes05, w150D6Packet0041_planes06, w150D6Packet0041_planes07, w150D6Packet0041_planes08] <;> decide

theorem w150D6Packet0041_pairs01 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs02 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs03 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs04 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs05 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs06 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs07 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs08 : sliceAll (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0041_pairs_all : sliceLedger (List.range w150D6Packet0041Packet.geometry.faces.length) w150D6Packet0041Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_pairs01, w150D6Packet0041_pairs02, w150D6Packet0041_pairs03, w150D6Packet0041_pairs04, w150D6Packet0041_pairs05, w150D6Packet0041_pairs06, w150D6Packet0041_pairs07, w150D6Packet0041_pairs08] <;> decide

theorem w150D6Packet0041_volumes01 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes02 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes03 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes04 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes05 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes06 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes07 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes08 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes09 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes10 : sliceAll (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0041_volumes_all : sliceLedger (List.finRange w150D6Packet0041Packet.masses.length) (w150D6Packet0041Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0041_volumes01, w150D6Packet0041_volumes02, w150D6Packet0041_volumes03, w150D6Packet0041_volumes04, w150D6Packet0041_volumes05, w150D6Packet0041_volumes06, w150D6Packet0041_volumes07, w150D6Packet0041_volumes08, w150D6Packet0041_volumes09, w150D6Packet0041_volumes10] <;> decide

def w150D6Packet0041 : List (ChamberPacket 5) := [w150D6Packet0041Packet]

theorem w150D6Packet0041_checked : w150D6Packet0041.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0041_misc w150D6Packet0041_vertices_all_standard w150D6Packet0041_planes_all w150D6Packet0041_pairs_all w150D6Packet0041_volumes_all, rfl⟩

theorem w150D6Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0041) 32651735040000000000000 23214720000 = true := by decide +kernel


end Goldbach.DS7.Finite
