import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part033
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0137Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8348, 8702, 9821, 10031, 10870, 13428], 17⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![480, 534, 582, 582, 636, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![1014, 1014, 1191, 1191, 1218, 1572], 2⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 6, 8, 4, 5], ![0, 1, 6, 8, 9, 10], ![0, 1, 6, 8, 10, 5], ![0, 1, 6, 8, 7, 4], ![0, 1, 11, 12, 8, 9], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 8, 4, 5], ![0, 1, 11, 8, 9, 10], ![0, 1, 11, 8, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 15, 12, 8, 9], ![0, 13, 11, 12, 8, 9], ![0, 13, 11, 3, 4, 5], ![0, 13, 11, 8, 4, 5], ![0, 13, 11, 8, 9, 10], ![0, 13, 11, 8, 10, 5]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 39⟩, ⟨0, 13⟩, ⟨0, 30⟩], ⟨0, 75492⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2232⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩], ⟨17460, 0⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩], ⟨0, 37944⟩⟩, [3], [5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨25, 0⟩, ⟨8, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46872, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨5, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨17, 0⟩], ⟨18972, 0⟩⟩, [4, 10, 17], [5, 11, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 47⟩, ⟨0, 4⟩], ⟨0, 55404⟩⟩, [7, 14], [8, 15]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 30⟩, ⟨0, 22⟩, ⟨0, 38⟩, ⟨0, 13⟩], ⟨0, 65448⟩⟩, [7, 14], [9, 10, 11, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 30⟩, ⟨0, 47⟩, ⟨0, 13⟩, ⟨0, 38⟩], ⟨0, 93348⟩⟩, [8, 15], [9, 10, 11, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 529⟩, ⟨0, 240⟩, ⟨0, 376⟩, ⟨0, 104⟩, ⟨0, 529⟩], ⟨0, 997884⟩⟩, [9, 16], [10, 17]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 255⟩, ⟨0, 287⟩, ⟨0, 223⟩, ⟨0, 323⟩], ⟨0, 793458⟩⟩, [9, 16], [11, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 38⟩], ⟨0, 39900⟩⟩, [12], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 13⟩], ⟨0, 51300⟩⟩, [13], [14, 15, 16, 17, 18]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [5, 6, 7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [9, 7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3], [10, 11, 11, 11, 3, 3, 3, 3, 3, 3, 3], [12, 12, 12, 3, 3, 3, 3, 3, 3, 3], [13, 14, 3, 3, 3, 3, 3, 3, 3], [9, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3], [15, 16, 16, 16, 16, 16], [17, 17, 17, 17, 17], [10, 11, 11, 11], [12, 12, 12], [13, 14], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0196 w150MassD6Chunk0196_checked ⟨19, by decide⟩],
    161390602950985728260060282036213558722005001921163633805385583304921927209775151406911397396432806630832326957875593216⟩

theorem w150D6Packet0137_misc : w150D6Packet0137Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0137_vertices01 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0137_vertices02 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0137_vertices03 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0137_vertices04 : sliceAll w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0137_vertices_all : sliceLedger w150D6Packet0137Packet.geometry.vertices (fastVertexTest w150D6Packet0137Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_vertices01, w150D6Packet0137_vertices02, w150D6Packet0137_vertices03, w150D6Packet0137_vertices04] <;> decide

theorem w150D6Packet0137_vertices_all_standard : sliceLedger w150D6Packet0137Packet.geometry.vertices (w150D6Packet0137Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0137_vertices_all

theorem w150D6Packet0137_planes01 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes02 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes03 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes04 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes05 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes06 : sliceAll w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0137_planes_all : sliceLedger w150D6Packet0137Packet.geometry.planes (fun G => G.check w150D6Packet0137Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_planes01, w150D6Packet0137_planes02, w150D6Packet0137_planes03, w150D6Packet0137_planes04, w150D6Packet0137_planes05, w150D6Packet0137_planes06] <;> decide

theorem w150D6Packet0137_pairs01 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0137_pairs02 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0137_pairs03 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0137_pairs04 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0137_pairs05 : sliceAll (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 16 3 = true := by
  decide +kernel

theorem w150D6Packet0137_pairs_all : sliceLedger (List.range w150D6Packet0137Packet.geometry.faces.length) w150D6Packet0137Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_pairs01, w150D6Packet0137_pairs02, w150D6Packet0137_pairs03, w150D6Packet0137_pairs04, w150D6Packet0137_pairs05] <;> decide

theorem w150D6Packet0137_volumes01 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes02 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes03 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes04 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes05 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes06 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes07 : sliceAll (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0137_volumes_all : sliceLedger (List.finRange w150D6Packet0137Packet.masses.length) (w150D6Packet0137Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0137_volumes01, w150D6Packet0137_volumes02, w150D6Packet0137_volumes03, w150D6Packet0137_volumes04, w150D6Packet0137_volumes05, w150D6Packet0137_volumes06, w150D6Packet0137_volumes07] <;> decide

def w150D6Packet0137 : List (ChamberPacket 5) := [w150D6Packet0137Packet]

theorem w150D6Packet0137_checked : w150D6Packet0137.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0137_misc w150D6Packet0137_vertices_all_standard w150D6Packet0137_planes_all w150D6Packet0137_pairs_all w150D6Packet0137_volumes_all, rfl⟩

theorem w150D6Packet0137_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0137) 32651735040000000000000 117188572500 = true := by decide +kernel


end Goldbach.DS7.Finite
