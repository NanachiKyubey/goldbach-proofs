import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part013
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0060Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7521, 8571, 9555, 9729, 10119, 12105], 16⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 7, 3, 4], ![0, 9, 10, 11, 1, 2], ![0, 9, 10, 11, 12, 2], ![0, 9, 10, 13, 12, 2], ![0, 9, 14, 13, 12, 2], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 3], ![0, 10, 1, 8, 7, 3], ![0, 10, 15, 1, 2, 6], ![0, 10, 15, 11, 1, 2], ![0, 10, 15, 11, 12, 2], ![0, 10, 13, 2, 3, 6], ![0, 10, 13, 2, 7, 3], ![0, 10, 13, 15, 3, 6], ![0, 10, 13, 15, 2, 6], ![0, 10, 13, 15, 12, 2]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2388⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23436⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 23436⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 4104⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 37584⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨37764, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨21, 0⟩, ⟨13, 0⟩], ⟨37764, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [8, 9, 10, 14, 15], [11, 12, 13, 17, 18]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 34⟩, ⟨0, 13⟩], ⟨0, 37764⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 56916⟩⟩, [11, 17], [12, 13, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨10, 0⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨18972, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 17⟩], ⟨0, 37764⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 56916⟩⟩, [16], [17, 18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14], [5, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [9, 15, 11, 11], [15, 11, 11], [16, 16], [13], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0073 w150MassD6Chunk0073_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0074 w150MassD6Chunk0074_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951555124680213315381667237175983437469267787776⟩

theorem w150D6Packet0060_misc : w150D6Packet0060Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0060_vertices01 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0060_vertices02 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0060_vertices03 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0060_vertices04 : sliceAll w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0060_vertices_all : sliceLedger w150D6Packet0060Packet.geometry.vertices (fastVertexTest w150D6Packet0060Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_vertices01, w150D6Packet0060_vertices02, w150D6Packet0060_vertices03, w150D6Packet0060_vertices04] <;> decide

theorem w150D6Packet0060_vertices_all_standard : sliceLedger w150D6Packet0060Packet.geometry.vertices (w150D6Packet0060Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0060_vertices_all

theorem w150D6Packet0060_planes01 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0060_planes02 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0060_planes03 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0060_planes04 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0060_planes05 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0060_planes06 : sliceAll w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0060_planes_all : sliceLedger w150D6Packet0060Packet.geometry.planes (fun G => G.check w150D6Packet0060Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_planes01, w150D6Packet0060_planes02, w150D6Packet0060_planes03, w150D6Packet0060_planes04, w150D6Packet0060_planes05, w150D6Packet0060_planes06] <;> decide

theorem w150D6Packet0060_pairs01 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0060_pairs02 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0060_pairs03 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0060_pairs04 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0060_pairs05 : sliceAll (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 16 3 = true := by
  decide +kernel

theorem w150D6Packet0060_pairs_all : sliceLedger (List.range w150D6Packet0060Packet.geometry.faces.length) w150D6Packet0060Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_pairs01, w150D6Packet0060_pairs02, w150D6Packet0060_pairs03, w150D6Packet0060_pairs04, w150D6Packet0060_pairs05] <;> decide

theorem w150D6Packet0060_volumes01 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes02 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes03 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes04 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes05 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes06 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes07 : sliceAll (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0060_volumes_all : sliceLedger (List.finRange w150D6Packet0060Packet.masses.length) (w150D6Packet0060Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0060_volumes01, w150D6Packet0060_volumes02, w150D6Packet0060_volumes03, w150D6Packet0060_volumes04, w150D6Packet0060_volumes05, w150D6Packet0060_volumes06, w150D6Packet0060_volumes07] <;> decide

def w150D6Packet0060 : List (ChamberPacket 5) := [w150D6Packet0060Packet]

theorem w150D6Packet0060_checked : w150D6Packet0060.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0060_misc w150D6Packet0060_vertices_all_standard w150D6Packet0060_planes_all w150D6Packet0060_pairs_all w150D6Packet0060_volumes_all, rfl⟩

theorem w150D6Packet0060_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0060) 32651735040000000000000 2742439388400 = true := by decide +kernel


end Goldbach.DS7.Finite
