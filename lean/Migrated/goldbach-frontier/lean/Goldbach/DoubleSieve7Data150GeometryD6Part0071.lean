import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part015
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0071Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10807, 11608, 12496, 13403, 14085, 16801], 22⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 7, 1, 2, 3, 4], ![0, 7, 1, 2, 6, 4], ![0, 7, 8, 9, 10, 1], ![0, 7, 8, 9, 11, 10], ![0, 7, 8, 12, 9, 11], ![0, 7, 8, 13, 10, 1], ![0, 7, 9, 1, 3, 4], ![0, 7, 9, 14, 1, 4], ![0, 7, 9, 14, 10, 1], ![0, 7, 9, 14, 11, 10], ![0, 7, 15, 1, 2, 3], ![0, 7, 15, 9, 1, 3], ![0, 7, 15, 8, 9, 1], ![0, 7, 15, 8, 12, 9], ![0, 16, 8, 9, 10, 1], ![0, 16, 8, 9, 11, 10], ![0, 16, 8, 12, 9, 11], ![0, 16, 8, 13, 10, 1], ![0, 16, 17, 12, 9, 11]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [0, 16, 17], [1, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩], ⟨39528, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [2, 3], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 21⟩], ⟨0, 35064⟩⟩, [2, 3], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 153⟩, ⟨0, 36⟩, ⟨0, 101⟩, ⟨0, 36⟩], ⟨0, 176652⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 36⟩, ⟨81, 0⟩, ⟨0, 49⟩, ⟨0, 153⟩], ⟨0, 65268⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨9, 0⟩], ⟨0, 2988⟩⟩, [4, 5], [7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 9⟩], ⟨32004, 0⟩⟩, [4, 5, 6, 7], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨9, 0⟩], ⟨1476, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 26988⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 347⟩, ⟨0, 48⟩, ⟨0, 331⟩, ⟨0, 136⟩], ⟨0, 512724⟩⟩, [8], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24252⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 44640⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 65844⟩⟩, [12], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 27900⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 23436⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 32364⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 42408⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 56556⟩⟩, [16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨62496, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 2, 2, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6], [2, 2, 2, 2, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6], [7, 8, 9, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [8, 9, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [12, 10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [10, 10, 10, 10, 11, 11, 11, 11, 6, 6, 6, 6, 6], [13, 13, 14, 15, 15, 15, 15, 6, 6, 6, 6, 6], [16, 17, 15, 15, 15, 15, 6, 6, 6, 6, 6], [17, 15, 15, 15, 15, 6, 6, 6, 6, 6], [15, 15, 15, 15, 6, 6, 6, 6, 6], [18, 19, 19, 6, 6, 6, 6, 6], [20, 20, 6, 6, 6, 6, 6], [21, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6], [22, 23, 0, 24], [23, 0, 24], [25, 24], [24], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0086 w150MassD6Chunk0086_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0087 w150MassD6Chunk0087_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0088 w150MassD6Chunk0088_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722242144119921657370322047567577307960748709970391928261620144031613373320680964096⟩

theorem w150D6Packet0071_misc : w150D6Packet0071Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0071_vertices01 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0071_vertices02 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0071_vertices03 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0071_vertices04 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0071_vertices05 : sliceAll w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0071_vertices_all : sliceLedger w150D6Packet0071Packet.geometry.vertices (fastVertexTest w150D6Packet0071Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_vertices01, w150D6Packet0071_vertices02, w150D6Packet0071_vertices03, w150D6Packet0071_vertices04, w150D6Packet0071_vertices05] <;> decide

theorem w150D6Packet0071_vertices_all_standard : sliceLedger w150D6Packet0071Packet.geometry.vertices (w150D6Packet0071Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0071_vertices_all

theorem w150D6Packet0071_planes01 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes02 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes03 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes04 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes05 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes06 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes07 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes08 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0071_planes09 : sliceAll w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 24 2 = true := by
  decide +kernel

theorem w150D6Packet0071_planes_all : sliceLedger w150D6Packet0071Packet.geometry.planes (fun G => G.check w150D6Packet0071Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_planes01, w150D6Packet0071_planes02, w150D6Packet0071_planes03, w150D6Packet0071_planes04, w150D6Packet0071_planes05, w150D6Packet0071_planes06, w150D6Packet0071_planes07, w150D6Packet0071_planes08, w150D6Packet0071_planes09] <;> decide

theorem w150D6Packet0071_pairs01 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs02 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs03 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs04 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs05 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs06 : sliceAll (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0071_pairs_all : sliceLedger (List.range w150D6Packet0071Packet.geometry.faces.length) w150D6Packet0071Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_pairs01, w150D6Packet0071_pairs02, w150D6Packet0071_pairs03, w150D6Packet0071_pairs04, w150D6Packet0071_pairs05, w150D6Packet0071_pairs06] <;> decide

theorem w150D6Packet0071_volumes01 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes02 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes03 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes04 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes05 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes06 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes07 : sliceAll (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0071_volumes_all : sliceLedger (List.finRange w150D6Packet0071Packet.masses.length) (w150D6Packet0071Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0071_volumes01, w150D6Packet0071_volumes02, w150D6Packet0071_volumes03, w150D6Packet0071_volumes04, w150D6Packet0071_volumes05, w150D6Packet0071_volumes06, w150D6Packet0071_volumes07] <;> decide

def w150D6Packet0071 : List (ChamberPacket 5) := [w150D6Packet0071Packet]

theorem w150D6Packet0071_checked : w150D6Packet0071.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0071_misc w150D6Packet0071_vertices_all_standard w150D6Packet0071_planes_all w150D6Packet0071_pairs_all w150D6Packet0071_volumes_all, rfl⟩

theorem w150D6Packet0071_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0071) 32651735040000000000000 2316217991040 = true := by decide +kernel


end Goldbach.DS7.Finite
