import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part007
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0036Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10712, 12400, 13360, 13916, 13976, 14836], 22⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 10, 5, 6], ![0, 1, 8, 10, 11, 6], ![0, 1, 10, 5, 6, 7], ![0, 1, 10, 11, 6, 7], ![0, 1, 10, 11, 12, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 5, 6, 7], ![0, 13, 14, 2, 3, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 12, 7], ![0, 16, 17, 15, 2, 7], ![0, 16, 14, 2, 3, 6], ![0, 16, 14, 2, 6, 7], ![0, 16, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 6], ![0, 16, 1, 2, 6, 7], ![0, 16, 1, 8, 3, 6], ![0, 16, 1, 8, 11, 6], ![0, 16, 1, 11, 6, 7], ![0, 16, 1, 11, 12, 7]], [
      ⟨⟨![⟨4, 0⟩, ⟨28, 0⟩, ⟨32, 0⟩, ⟨0, 11⟩, ⟨39, 0⟩], ⟨54864, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨0, 11⟩, ⟨39, 0⟩], ⟨54864, 0⟩⟩, [0, 1, 24], [2, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨92616, 0⟩⟩, [0, 1, 2, 24, 25], [3, 4, 5, 6, 7, 8, 26, 27]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [0, 1, 2, 3, 4, 5, 18, 24, 25, 26], [6, 7, 8, 9, 10, 11, 19, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19], [12, 13, 14, 15, 16, 17, 20]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨13716, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨92616, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [3, 4, 5, 6, 7, 8, 26, 27], [9, 10, 11, 28, 29]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 3⟩], ⟨0, 16488⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨20, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨48852, 0⟩⟩, [7, 9], [8, 10, 11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨26, 0⟩, ⟨36, 0⟩], ⟨97704, 0⟩⟩, [10, 28], [11, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 49716⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 49716⟩⟩, [12, 13, 15, 21], [14, 16, 22]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 49716⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 49716⟩⟩, [15, 16, 21, 22], [17, 23]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 42⟩, ⟨0, 42⟩], ⟨0, 125040⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 27432⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 8, 8, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [12, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [3, 4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [4, 16, 16, 16, 17, 17, 17, 17, 17, 17], [16, 16, 16, 17, 17, 17, 17, 17, 17], [12, 15, 18, 18, 18, 18, 18, 18], [15, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18], [1, 2, 2, 3, 3], [2, 2, 3, 3], [3, 7, 7], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0039 w150MassD6Chunk0039_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0040 w150MassD6Chunk0040_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0041 w150MassD6Chunk0041_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547498728572469249826590004920045221677151279728634406954336256⟩

theorem w150D6Packet0036_misc : w150D6Packet0036Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0036_vertices01 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0036_vertices02 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0036_vertices03 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0036_vertices04 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0036_vertices05 : sliceAll w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0036_vertices_all : sliceLedger w150D6Packet0036Packet.geometry.vertices (fastVertexTest w150D6Packet0036Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_vertices01, w150D6Packet0036_vertices02, w150D6Packet0036_vertices03, w150D6Packet0036_vertices04, w150D6Packet0036_vertices05] <;> decide

theorem w150D6Packet0036_vertices_all_standard : sliceLedger w150D6Packet0036Packet.geometry.vertices (w150D6Packet0036Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0036_vertices_all

theorem w150D6Packet0036_planes01 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes02 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes03 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes04 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes05 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes06 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0036_planes07 : sliceAll w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0036_planes_all : sliceLedger w150D6Packet0036Packet.geometry.planes (fun G => G.check w150D6Packet0036Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_planes01, w150D6Packet0036_planes02, w150D6Packet0036_planes03, w150D6Packet0036_planes04, w150D6Packet0036_planes05, w150D6Packet0036_planes06, w150D6Packet0036_planes07] <;> decide

theorem w150D6Packet0036_pairs01 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs02 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs03 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs04 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs05 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs06 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs07 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs08 : sliceAll (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0036_pairs_all : sliceLedger (List.range w150D6Packet0036Packet.geometry.faces.length) w150D6Packet0036Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_pairs01, w150D6Packet0036_pairs02, w150D6Packet0036_pairs03, w150D6Packet0036_pairs04, w150D6Packet0036_pairs05, w150D6Packet0036_pairs06, w150D6Packet0036_pairs07, w150D6Packet0036_pairs08] <;> decide

theorem w150D6Packet0036_volumes01 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes02 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes03 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes04 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes05 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes06 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes07 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes08 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes09 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes10 : sliceAll (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0036_volumes_all : sliceLedger (List.finRange w150D6Packet0036Packet.masses.length) (w150D6Packet0036Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0036_volumes01, w150D6Packet0036_volumes02, w150D6Packet0036_volumes03, w150D6Packet0036_volumes04, w150D6Packet0036_volumes05, w150D6Packet0036_volumes06, w150D6Packet0036_volumes07, w150D6Packet0036_volumes08, w150D6Packet0036_volumes09, w150D6Packet0036_volumes10] <;> decide

def w150D6Packet0036 : List (ChamberPacket 5) := [w150D6Packet0036Packet]

theorem w150D6Packet0036_checked : w150D6Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0036_misc w150D6Packet0036_vertices_all_standard w150D6Packet0036_planes_all w150D6Packet0036_pairs_all w150D6Packet0036_volumes_all, rfl⟩

theorem w150D6Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0036) 32651735040000000000000 23214720000 = true := by decide +kernel


end Goldbach.DS7.Finite
