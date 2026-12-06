import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part017
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0078Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10234, 10914, 11334, 13467, 13629, 16022], 21⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![1014, 1014, 1014, 1293, 1293, 1572], 2⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 2, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 1, 6, 2, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 6, 2, 4], ![0, 13, 14, 11, 2, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 2, 4], ![0, 13, 10, 11, 12, 4]], [
      ⟨⟨![⟨81, 0⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨185, 0⟩, ⟨49, 0⟩], ⟨154008, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨81, 0⟩, ⟨16, 0⟩, ⟨0, 88⟩, ⟨185, 0⟩, ⟨185, 0⟩], ⟨243768, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 81⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨0, 185⟩, ⟨0, 185⟩], ⟨0, 243768⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 27456⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 12276⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 35⟩, ⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 56⟩], ⟨0, 84348⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 29⟩], ⟨0, 37800⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨16, 0⟩, ⟨8, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨35, 0⟩, ⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩], ⟨61908, 0⟩⟩, [9, 11], [10, 12]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨67, 0⟩, ⟨25, 0⟩, ⟨12, 0⟩, ⟨46, 0⟩], ⟨91500, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 21300⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5172, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4512⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩], ⟨0, 3252⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 10, 10, 10, 10, 10, 10, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11], [12, 13, 13, 14, 14, 15, 15, 15], [13, 13, 14, 14, 15, 15, 15], [8, 16, 16, 15, 15, 15], [16, 16, 15, 15, 15], [17, 15, 15, 15], [15, 15, 15], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0100 w150MassD6Chunk0100_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0101 w150MassD6Chunk0101_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664057652568520958663278498866393067321800476830986395444239805710336⟩

theorem w150D6Packet0078_misc : w150D6Packet0078Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0078_vertices01 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0078_vertices02 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0078_vertices03 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0078_vertices04 : sliceAll w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0078_vertices_all : sliceLedger w150D6Packet0078Packet.geometry.vertices (fastVertexTest w150D6Packet0078Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_vertices01, w150D6Packet0078_vertices02, w150D6Packet0078_vertices03, w150D6Packet0078_vertices04] <;> decide

theorem w150D6Packet0078_vertices_all_standard : sliceLedger w150D6Packet0078Packet.geometry.vertices (w150D6Packet0078Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0078_vertices_all

theorem w150D6Packet0078_planes01 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes02 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes03 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes04 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes05 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes06 : sliceAll w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0078_planes_all : sliceLedger w150D6Packet0078Packet.geometry.planes (fun G => G.check w150D6Packet0078Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_planes01, w150D6Packet0078_planes02, w150D6Packet0078_planes03, w150D6Packet0078_planes04, w150D6Packet0078_planes05, w150D6Packet0078_planes06] <;> decide

theorem w150D6Packet0078_pairs01 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0078_pairs02 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0078_pairs03 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0078_pairs04 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0078_pairs05 : sliceAll (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0078_pairs_all : sliceLedger (List.range w150D6Packet0078Packet.geometry.faces.length) w150D6Packet0078Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_pairs01, w150D6Packet0078_pairs02, w150D6Packet0078_pairs03, w150D6Packet0078_pairs04, w150D6Packet0078_pairs05] <;> decide

theorem w150D6Packet0078_volumes01 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes02 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes03 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes04 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes05 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes06 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes07 : sliceAll (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0078_volumes_all : sliceLedger (List.finRange w150D6Packet0078Packet.masses.length) (w150D6Packet0078Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0078_volumes01, w150D6Packet0078_volumes02, w150D6Packet0078_volumes03, w150D6Packet0078_volumes04, w150D6Packet0078_volumes05, w150D6Packet0078_volumes06, w150D6Packet0078_volumes07] <;> decide

def w150D6Packet0078 : List (ChamberPacket 5) := [w150D6Packet0078Packet]

theorem w150D6Packet0078_checked : w150D6Packet0078.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0078_misc w150D6Packet0078_vertices_all_standard w150D6Packet0078_planes_all w150D6Packet0078_pairs_all w150D6Packet0078_volumes_all, rfl⟩

theorem w150D6Packet0078_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0078) 32651735040000000000000 789555643740 = true := by decide +kernel


end Goldbach.DS7.Finite
