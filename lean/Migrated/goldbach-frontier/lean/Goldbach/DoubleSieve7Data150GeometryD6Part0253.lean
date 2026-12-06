import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part066
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0253Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8212, 8284, 8356, 9716, 10656, 12376], 16⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 507, 633, 660, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 8, 9, 4, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 16884⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5664, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨25, 0⟩, ⟨3, 0⟩, ⟨12, 0⟩, ⟨0, 22⟩], ⟨11328, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨22, 0⟩], ⟨0, 11328⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 7⟩], ⟨8304, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨1, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨2328, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨11, 0⟩, ⟨0, 6⟩], ⟨2088, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2928, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [0, 0, 14, 14, 14, 14], [5, 14, 14, 14, 14], [14, 14, 14, 14], [15, 15, 15], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0392 w150MassD6Chunk0392_checked ⟨21, by decide⟩],
    161390602950985728260060282036149901347981691429725775129889775453425804891241581600203215605802353945209772450626142208⟩

theorem w150D6Packet0253_misc : w150D6Packet0253Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0253_vertices01 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0253_vertices02 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0253_vertices03 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0253_vertices04 : sliceAll w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0253_vertices_all : sliceLedger w150D6Packet0253Packet.geometry.vertices (fastVertexTest w150D6Packet0253Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_vertices01, w150D6Packet0253_vertices02, w150D6Packet0253_vertices03, w150D6Packet0253_vertices04] <;> decide

theorem w150D6Packet0253_vertices_all_standard : sliceLedger w150D6Packet0253Packet.geometry.vertices (w150D6Packet0253Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0253_vertices_all

theorem w150D6Packet0253_planes01 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes02 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes03 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes04 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes05 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes06 : sliceAll w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0253_planes_all : sliceLedger w150D6Packet0253Packet.geometry.planes (fun G => G.check w150D6Packet0253Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_planes01, w150D6Packet0253_planes02, w150D6Packet0253_planes03, w150D6Packet0253_planes04, w150D6Packet0253_planes05, w150D6Packet0253_planes06] <;> decide

theorem w150D6Packet0253_pairs01 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0253_pairs02 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0253_pairs03 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0253_pairs04 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0253_pairs05 : sliceAll (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0253_pairs_all : sliceLedger (List.range w150D6Packet0253Packet.geometry.faces.length) w150D6Packet0253Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_pairs01, w150D6Packet0253_pairs02, w150D6Packet0253_pairs03, w150D6Packet0253_pairs04, w150D6Packet0253_pairs05] <;> decide

theorem w150D6Packet0253_volumes01 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes02 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes03 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes04 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes05 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes06 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes07 : sliceAll (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0253_volumes_all : sliceLedger (List.finRange w150D6Packet0253Packet.masses.length) (w150D6Packet0253Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0253_volumes01, w150D6Packet0253_volumes02, w150D6Packet0253_volumes03, w150D6Packet0253_volumes04, w150D6Packet0253_volumes05, w150D6Packet0253_volumes06, w150D6Packet0253_volumes07] <;> decide

def w150D6Packet0253 : List (ChamberPacket 5) := [w150D6Packet0253Packet]

theorem w150D6Packet0253_checked : w150D6Packet0253.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0253_misc w150D6Packet0253_vertices_all_standard w150D6Packet0253_planes_all w150D6Packet0253_pairs_all w150D6Packet0253_volumes_all, rfl⟩

theorem w150D6Packet0253_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0253) 32651735040000000000000 8426073600 = true := by decide +kernel


end Goldbach.DS7.Finite
