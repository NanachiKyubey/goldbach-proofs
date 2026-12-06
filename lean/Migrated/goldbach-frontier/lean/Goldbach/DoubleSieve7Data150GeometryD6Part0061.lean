import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part013
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0061Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8227, 9529, 9847, 10021, 10427, 13149], 17⟩, [⟨![912, 1179, 1179, 1179, 1179, 1572], 2⟩, ⟨![456, 558, 558, 621, 621, 786], 1⟩, ⟨![456, 600, 600, 600, 600, 744], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩, ⟨![498, 516, 600, 600, 600, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![456, 558, 570, 570, 660, 786], 1⟩, ⟨![456, 558, 600, 600, 600, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![534, 534, 582, 582, 582, 786], 1⟩, ⟨![534, 558, 558, 582, 582, 786], 1⟩, ⟨![456, 566, 566, 566, 660, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 8, 5], ![0, 1, 2, 9, 4, 5], ![0, 1, 2, 9, 8, 5], ![0, 1, 10, 6, 7, 3], ![0, 1, 10, 6, 3, 5], ![0, 1, 10, 6, 8, 5], ![0, 1, 10, 7, 3, 11], ![0, 12, 1, 3, 4, 5], ![0, 12, 1, 10, 3, 5], ![0, 12, 1, 10, 3, 11], ![0, 12, 13, 1, 10, 11], ![0, 14, 10, 6, 7, 3], ![0, 14, 10, 6, 3, 5], ![0, 14, 10, 6, 8, 5], ![0, 14, 10, 7, 3, 11], ![0, 14, 12, 10, 3, 5], ![0, 14, 12, 10, 3, 11], ![0, 14, 12, 13, 10, 11], ![0, 14, 15, 7, 3, 11], ![0, 14, 15, 12, 3, 11], ![0, 14, 15, 12, 13, 11]], [
      ⟨⟨![⟨21, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨9576, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [0, 2, 7, 15], [3, 4, 5, 8, 16]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17], [10, 11, 12, 13, 18, 19, 20]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 26⟩], ⟨0, 61164⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3192⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [1, 6, 14], [3, 8, 16]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 23256⟩⟩, [1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 4104⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 20⟩, ⟨0, 10⟩, ⟨0, 10⟩], ⟨0, 20388⟩⟩, [6, 7, 8, 14, 15, 16], [9, 17]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 18864⟩⟩, [10, 11, 12, 18, 19], [13, 20]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨99324, 0⟩⟩, [10, 11, 12, 13], [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [11, 18], [12, 19]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 30⟩], ⟨0, 61164⟩⟩, [14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩, ⟨34, 0⟩], ⟨99324, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 59⟩, ⟨0, 16⟩, ⟨0, 42⟩], ⟨0, 118188⟩⟩, [21], [22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 34⟩, ⟨0, 8⟩, ⟨0, 21⟩], ⟨0, 59094⟩⟩, [22], [23]⟩]⟩,
    [[0, 0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [5, 6, 9, 3, 3, 3, 14, 14, 14], [1, 9, 3, 3, 3, 14, 14, 14], [9, 3, 3, 3, 14, 14, 14], [3, 3, 3, 14, 14, 14], [13, 11, 15, 15, 15], [11, 15, 15, 15], [15, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0075 w150MassD6Chunk0075_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0076 w150MassD6Chunk0076_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921441690748710374718914951555298904784529865053213570328876222550900736⟩

theorem w150D6Packet0061_misc : w150D6Packet0061Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0061_vertices01 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0061_vertices02 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0061_vertices03 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0061_vertices04 : sliceAll w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0061_vertices_all : sliceLedger w150D6Packet0061Packet.geometry.vertices (fastVertexTest w150D6Packet0061Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_vertices01, w150D6Packet0061_vertices02, w150D6Packet0061_vertices03, w150D6Packet0061_vertices04] <;> decide

theorem w150D6Packet0061_vertices_all_standard : sliceLedger w150D6Packet0061Packet.geometry.vertices (w150D6Packet0061Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0061_vertices_all

theorem w150D6Packet0061_planes01 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes02 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes03 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes04 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes05 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes06 : sliceAll w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0061_planes_all : sliceLedger w150D6Packet0061Packet.geometry.planes (fun G => G.check w150D6Packet0061Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_planes01, w150D6Packet0061_planes02, w150D6Packet0061_planes03, w150D6Packet0061_planes04, w150D6Packet0061_planes05, w150D6Packet0061_planes06] <;> decide

theorem w150D6Packet0061_pairs01 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs02 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs03 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs04 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs05 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs06 : sliceAll (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0061_pairs_all : sliceLedger (List.range w150D6Packet0061Packet.geometry.faces.length) w150D6Packet0061Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_pairs01, w150D6Packet0061_pairs02, w150D6Packet0061_pairs03, w150D6Packet0061_pairs04, w150D6Packet0061_pairs05, w150D6Packet0061_pairs06] <;> decide

theorem w150D6Packet0061_volumes01 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes02 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes03 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes04 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes05 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes06 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes07 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes08 : sliceAll (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0061_volumes_all : sliceLedger (List.finRange w150D6Packet0061Packet.masses.length) (w150D6Packet0061Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0061_volumes01, w150D6Packet0061_volumes02, w150D6Packet0061_volumes03, w150D6Packet0061_volumes04, w150D6Packet0061_volumes05, w150D6Packet0061_volumes06, w150D6Packet0061_volumes07, w150D6Packet0061_volumes08] <;> decide

def w150D6Packet0061 : List (ChamberPacket 5) := [w150D6Packet0061Packet]

theorem w150D6Packet0061_checked : w150D6Packet0061.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0061_misc w150D6Packet0061_vertices_all_standard w150D6Packet0061_planes_all w150D6Packet0061_pairs_all w150D6Packet0061_volumes_all, rfl⟩

theorem w150D6Packet0061_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0061) 32651735040000000000000 1381172974200 = true := by decide +kernel


end Goldbach.DS7.Finite
