import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part013
import Goldbach.DoubleSieve7Data150MassD6Part014
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0065Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8432, 8696, 9893, 10118, 10891, 13170], 17⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 7, 8, 6, 5], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 8, 6, 5], ![0, 1, 9, 10, 11, 8], ![0, 1, 9, 10, 4, 5], ![0, 1, 9, 10, 8, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 3, 6, 5], ![0, 12, 9, 8, 6, 5], ![0, 12, 9, 10, 11, 8], ![0, 12, 9, 10, 4, 5], ![0, 12, 9, 10, 8, 5], ![0, 12, 13, 10, 11, 8], ![0, 12, 13, 10, 4, 5], ![0, 12, 13, 10, 8, 5], ![0, 12, 13, 14, 11, 8], ![0, 12, 13, 15, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [0, 4, 10], [1, 5, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0, 1, 2, 4, 5, 10, 11], [3, 6, 12]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 26⟩], ⟨0, 66960⟩⟩, [4, 5, 10, 11], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46872⟩⟩, [6, 12], [7, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨26, 0⟩], ⟨29016, 0⟩⟩, [7, 13, 16], [8, 14, 17]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [7, 13, 16], [9, 15, 18]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 8⟩], ⟨0, 8928⟩⟩, [8, 14, 17], [9, 15, 18]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 61020⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨8, 0⟩, ⟨0, 17⟩], ⟨0, 33120⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨8, 0⟩], ⟨0, 44520⟩⟩, [16, 17, 18], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [19], [20]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 2, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 6, 6, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 9, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 2, 6, 6, 6, 11, 11, 11, 11, 11], [2, 6, 6, 6, 11, 11, 11, 11, 11], [7, 7, 7, 11, 11, 11, 11, 11], [8, 9, 11, 11, 11, 11, 11], [10, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [8, 9, 12, 13], [10, 12, 13], [12, 13], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0079 w150MassD6Chunk0079_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0080 w150MassD6Chunk0080_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657373613056682219720045058648335506629271585615762880533047378182144⟩

theorem w150D6Packet0065_misc : w150D6Packet0065Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0065_vertices01 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0065_vertices02 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0065_vertices03 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0065_vertices04 : sliceAll w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0065_vertices_all : sliceLedger w150D6Packet0065Packet.geometry.vertices (fastVertexTest w150D6Packet0065Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_vertices01, w150D6Packet0065_vertices02, w150D6Packet0065_vertices03, w150D6Packet0065_vertices04] <;> decide

theorem w150D6Packet0065_vertices_all_standard : sliceLedger w150D6Packet0065Packet.geometry.vertices (w150D6Packet0065Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0065_vertices_all

theorem w150D6Packet0065_planes01 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0065_planes02 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0065_planes03 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0065_planes04 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0065_planes05 : sliceAll w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0065_planes_all : sliceLedger w150D6Packet0065Packet.geometry.planes (fun G => G.check w150D6Packet0065Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_planes01, w150D6Packet0065_planes02, w150D6Packet0065_planes03, w150D6Packet0065_planes04, w150D6Packet0065_planes05] <;> decide

theorem w150D6Packet0065_pairs01 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs02 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs03 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs04 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs05 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs06 : sliceAll (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0065_pairs_all : sliceLedger (List.range w150D6Packet0065Packet.geometry.faces.length) w150D6Packet0065Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_pairs01, w150D6Packet0065_pairs02, w150D6Packet0065_pairs03, w150D6Packet0065_pairs04, w150D6Packet0065_pairs05, w150D6Packet0065_pairs06] <;> decide

theorem w150D6Packet0065_volumes01 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes02 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes03 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes04 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes05 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes06 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes07 : sliceAll (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0065_volumes_all : sliceLedger (List.finRange w150D6Packet0065Packet.masses.length) (w150D6Packet0065Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0065_volumes01, w150D6Packet0065_volumes02, w150D6Packet0065_volumes03, w150D6Packet0065_volumes04, w150D6Packet0065_volumes05, w150D6Packet0065_volumes06, w150D6Packet0065_volumes07] <;> decide

def w150D6Packet0065 : List (ChamberPacket 5) := [w150D6Packet0065Packet]

theorem w150D6Packet0065_checked : w150D6Packet0065.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0065_misc w150D6Packet0065_vertices_all_standard w150D6Packet0065_planes_all w150D6Packet0065_pairs_all w150D6Packet0065_volumes_all, rfl⟩

theorem w150D6Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0065) 32651735040000000000000 945693427500 = true := by decide +kernel


end Goldbach.DS7.Finite
