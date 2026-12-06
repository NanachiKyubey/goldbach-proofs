import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part005
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0025Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9576, 9684, 10620, 11259, 11673, 11988], 18⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 4, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 3, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 4, 5, 7], ![0, 13, 14, 2, 6, 5], ![0, 13, 14, 2, 5, 7], ![0, 13, 14, 15, 2, 7], ![0, 16, 1, 2, 3, 4], ![0, 16, 1, 2, 4, 7], ![0, 16, 1, 12, 3, 4], ![0, 16, 1, 12, 9, 4], ![0, 16, 1, 9, 4, 7], ![0, 16, 1, 9, 10, 7], ![0, 16, 13, 2, 3, 4], ![0, 16, 13, 2, 4, 7], ![0, 16, 13, 15, 2, 7], ![0, 16, 17, 1, 2, 7], ![0, 16, 17, 1, 10, 7], ![0, 16, 17, 15, 2, 7]], [
      ⟨⟨![⟨15, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 5⟩], ⟨0, 16200⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [0, 1, 18], [2, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [0, 1, 2, 6, 7, 10, 18, 19, 20, 27], [3, 4, 5, 8, 9, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨28, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54960, 0⟩⟩, [0, 1, 2, 18, 19], [6, 7, 8, 9, 10, 11, 20, 21]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨48540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨53820, 0⟩⟩, [4, 22], [5, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 35580⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨14, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨35580, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8160, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨32940, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 21⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [12, 13, 15, 24], [14, 16, 25]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 41976⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 2, 2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [1, 3, 3, 2, 2, 4, 4, 4, 18, 18, 18], [3, 3, 2, 2, 4, 4, 4, 18, 18, 18], [2, 19, 19, 4, 4, 4, 18, 18, 18], [19, 19, 4, 4, 4, 18, 18, 18], [8, 4, 4, 4, 18, 18, 18], [4, 4, 4, 18, 18, 18], [14, 17, 20, 20, 20], [17, 20, 20, 20], [20, 20, 20], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0027 w150MassD6Chunk0027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0028 w150MassD6Chunk0028_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396908680617693606450208393296669488058028838092800⟩

theorem w150D6Packet0025_misc : w150D6Packet0025Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0025_vertices01 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0025_vertices02 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0025_vertices03 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0025_vertices04 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0025_vertices05 : sliceAll w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0025_vertices_all : sliceLedger w150D6Packet0025Packet.geometry.vertices (fastVertexTest w150D6Packet0025Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_vertices01, w150D6Packet0025_vertices02, w150D6Packet0025_vertices03, w150D6Packet0025_vertices04, w150D6Packet0025_vertices05] <;> decide

theorem w150D6Packet0025_vertices_all_standard : sliceLedger w150D6Packet0025Packet.geometry.vertices (w150D6Packet0025Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0025_vertices_all

theorem w150D6Packet0025_planes01 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes02 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes03 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes04 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes05 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes06 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes07 : sliceAll w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0025_planes_all : sliceLedger w150D6Packet0025Packet.geometry.planes (fun G => G.check w150D6Packet0025Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_planes01, w150D6Packet0025_planes02, w150D6Packet0025_planes03, w150D6Packet0025_planes04, w150D6Packet0025_planes05, w150D6Packet0025_planes06, w150D6Packet0025_planes07] <;> decide

theorem w150D6Packet0025_pairs01 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs02 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs03 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs04 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs05 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs06 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs07 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs08 : sliceAll (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0025_pairs_all : sliceLedger (List.range w150D6Packet0025Packet.geometry.faces.length) w150D6Packet0025Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_pairs01, w150D6Packet0025_pairs02, w150D6Packet0025_pairs03, w150D6Packet0025_pairs04, w150D6Packet0025_pairs05, w150D6Packet0025_pairs06, w150D6Packet0025_pairs07, w150D6Packet0025_pairs08] <;> decide

theorem w150D6Packet0025_volumes01 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes02 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes03 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes04 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes05 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes06 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes07 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes08 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes09 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes10 : sliceAll (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0025_volumes_all : sliceLedger (List.finRange w150D6Packet0025Packet.masses.length) (w150D6Packet0025Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0025_volumes01, w150D6Packet0025_volumes02, w150D6Packet0025_volumes03, w150D6Packet0025_volumes04, w150D6Packet0025_volumes05, w150D6Packet0025_volumes06, w150D6Packet0025_volumes07, w150D6Packet0025_volumes08, w150D6Packet0025_volumes09, w150D6Packet0025_volumes10] <;> decide

def w150D6Packet0025 : List (ChamberPacket 5) := [w150D6Packet0025Packet]

theorem w150D6Packet0025_checked : w150D6Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0025_misc w150D6Packet0025_vertices_all_standard w150D6Packet0025_planes_all w150D6Packet0025_pairs_all w150D6Packet0025_volumes_all, rfl⟩

theorem w150D6Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0025) 32651735040000000000000 127678809600 = true := by decide +kernel


end Goldbach.DS7.Finite
