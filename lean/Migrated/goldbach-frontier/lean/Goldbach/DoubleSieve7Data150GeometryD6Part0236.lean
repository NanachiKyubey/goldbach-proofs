import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part056
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0236Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8108, 8336, 8594, 9406, 10656, 12500], 16⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![513, 513, 546, 570, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 7⟩], ⟨3840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 8, 9, 10, 11, 12, 15], [4, 5, 6, 7, 13, 14, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [2, 9, 11], [3, 10, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨6, 0⟩], ⟨0, 2088⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨11, 0⟩], ⟨13956, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 6⟩, ⟨0, 11⟩], ⟨0, 13956⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 9, 9, 9, 9, 9, 9, 1, 1, 1], [9, 9, 9, 9, 9, 9, 1, 1, 1], [4, 1, 1, 10, 10, 11, 11, 11], [1, 1, 10, 10, 11, 11, 11], [8, 12, 12, 11, 11, 11], [12, 12, 11, 11, 11], [1, 11, 11, 11], [11, 11, 11], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0333 w150MassD6Chunk0333_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0334 w150MassD6Chunk0334_checked ⟨10, by decide⟩],
    161390602950985728260060282036149901347981691429725775185836930402346810324510533807153132775215373376751487804478849024⟩

theorem w150D6Packet0236_misc : w150D6Packet0236Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0236_vertices01 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0236_vertices02 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0236_vertices03 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0236_vertices04 : sliceAll w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0236_vertices_all : sliceLedger w150D6Packet0236Packet.geometry.vertices (fastVertexTest w150D6Packet0236Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_vertices01, w150D6Packet0236_vertices02, w150D6Packet0236_vertices03, w150D6Packet0236_vertices04] <;> decide

theorem w150D6Packet0236_vertices_all_standard : sliceLedger w150D6Packet0236Packet.geometry.vertices (w150D6Packet0236Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0236_vertices_all

theorem w150D6Packet0236_planes01 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0236_planes02 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0236_planes03 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0236_planes04 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0236_planes05 : sliceAll w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0236_planes_all : sliceLedger w150D6Packet0236Packet.geometry.planes (fun G => G.check w150D6Packet0236Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_planes01, w150D6Packet0236_planes02, w150D6Packet0236_planes03, w150D6Packet0236_planes04, w150D6Packet0236_planes05] <;> decide

theorem w150D6Packet0236_pairs01 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0236_pairs02 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0236_pairs03 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0236_pairs04 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0236_pairs05 : sliceAll (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0236_pairs_all : sliceLedger (List.range w150D6Packet0236Packet.geometry.faces.length) w150D6Packet0236Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_pairs01, w150D6Packet0236_pairs02, w150D6Packet0236_pairs03, w150D6Packet0236_pairs04, w150D6Packet0236_pairs05] <;> decide

theorem w150D6Packet0236_volumes01 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes02 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes03 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes04 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes05 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes06 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes07 : sliceAll (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0236_volumes_all : sliceLedger (List.finRange w150D6Packet0236Packet.masses.length) (w150D6Packet0236Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0236_volumes01, w150D6Packet0236_volumes02, w150D6Packet0236_volumes03, w150D6Packet0236_volumes04, w150D6Packet0236_volumes05, w150D6Packet0236_volumes06, w150D6Packet0236_volumes07] <;> decide

def w150D6Packet0236 : List (ChamberPacket 5) := [w150D6Packet0236Packet]

theorem w150D6Packet0236_checked : w150D6Packet0236.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0236_misc w150D6Packet0236_vertices_all_standard w150D6Packet0236_planes_all w150D6Packet0236_pairs_all w150D6Packet0236_volumes_all, rfl⟩

theorem w150D6Packet0236_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0236) 32651735040000000000000 30174768000 = true := by decide +kernel


end Goldbach.DS7.Finite
