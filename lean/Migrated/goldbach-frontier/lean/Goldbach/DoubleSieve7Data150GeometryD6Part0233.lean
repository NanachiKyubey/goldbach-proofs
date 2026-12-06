import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150MassD6Part056
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0233Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9356, 9620, 9752, 10136, 11988, 13948], 18⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![1071, 1071, 1071, 1071, 1344, 1572], 2⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![468, 558, 558, 558, 672, 786], 1⟩, ⟨![513, 513, 558, 558, 672, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 5⟩], ⟨9624, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩], ⟨32064, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩], ⟨0, 7260⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨53, 0⟩, ⟨23, 0⟩, ⟨34, 0⟩], ⟨95676, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩], ⟨0, 4272⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨19, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1320, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨9900, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 9, 9, 9, 9, 9, 9, 10, 10, 10], [9, 9, 9, 9, 9, 9, 10, 10, 10], [4, 11, 11, 12, 12, 13, 13, 13], [11, 11, 12, 12, 13, 13, 13], [8, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [11, 13, 13, 13], [13, 13, 13], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0330 w150MassD6Chunk0330_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0331 w150MassD6Chunk0331_checked ⟨8, by decide⟩],
    161390602950985728260060282036149901347981691429725768445863119119040933579961097748984193666749445365558629871275474944⟩

theorem w150D6Packet0233_misc : w150D6Packet0233Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0233_vertices01 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0233_vertices02 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0233_vertices03 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0233_vertices04 : sliceAll w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0233_vertices_all : sliceLedger w150D6Packet0233Packet.geometry.vertices (fastVertexTest w150D6Packet0233Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_vertices01, w150D6Packet0233_vertices02, w150D6Packet0233_vertices03, w150D6Packet0233_vertices04] <;> decide

theorem w150D6Packet0233_vertices_all_standard : sliceLedger w150D6Packet0233Packet.geometry.vertices (w150D6Packet0233Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0233_vertices_all

theorem w150D6Packet0233_planes01 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0233_planes02 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0233_planes03 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0233_planes04 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0233_planes05 : sliceAll w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0233_planes_all : sliceLedger w150D6Packet0233Packet.geometry.planes (fun G => G.check w150D6Packet0233Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_planes01, w150D6Packet0233_planes02, w150D6Packet0233_planes03, w150D6Packet0233_planes04, w150D6Packet0233_planes05] <;> decide

theorem w150D6Packet0233_pairs01 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0233_pairs02 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0233_pairs03 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0233_pairs04 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0233_pairs05 : sliceAll (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0233_pairs_all : sliceLedger (List.range w150D6Packet0233Packet.geometry.faces.length) w150D6Packet0233Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_pairs01, w150D6Packet0233_pairs02, w150D6Packet0233_pairs03, w150D6Packet0233_pairs04, w150D6Packet0233_pairs05] <;> decide

theorem w150D6Packet0233_volumes01 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes02 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes03 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes04 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes05 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes06 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes07 : sliceAll (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0233_volumes_all : sliceLedger (List.finRange w150D6Packet0233Packet.masses.length) (w150D6Packet0233Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0233_volumes01, w150D6Packet0233_volumes02, w150D6Packet0233_volumes03, w150D6Packet0233_volumes04, w150D6Packet0233_volumes05, w150D6Packet0233_volumes06, w150D6Packet0233_volumes07] <;> decide

def w150D6Packet0233 : List (ChamberPacket 5) := [w150D6Packet0233Packet]

theorem w150D6Packet0233_checked : w150D6Packet0233.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0233_misc w150D6Packet0233_vertices_all_standard w150D6Packet0233_planes_all w150D6Packet0233_pairs_all w150D6Packet0233_volumes_all, rfl⟩

theorem w150D6Packet0233_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0233) 32651735040000000000000 164630264400 = true := by decide +kernel


end Goldbach.DS7.Finite
