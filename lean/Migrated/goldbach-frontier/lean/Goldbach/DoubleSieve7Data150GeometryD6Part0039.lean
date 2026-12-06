import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part008
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0039Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8324, 8686, 9250, 10137, 10419, 10784], 16⟩, [⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨35, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨35, 0⟩, ⟨39, 0⟩], ⟨106104, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨22440, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11], [9, 10, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨106104, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨106104, 0⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨22440, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 99132⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨22440, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 99132⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 37⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨34, 0⟩, ⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨99132, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 4⟩, ⟨4, 0⟩], ⟨0, 45756⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [4, 5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 2, 2, 2, 6, 6, 6, 6], [4, 2, 2, 7, 7, 8, 8, 8, 6, 6, 6, 6], [2, 2, 7, 7, 8, 8, 8, 6, 6, 6, 6], [9, 10, 10, 8, 8, 8, 6, 6, 6, 6], [10, 10, 8, 8, 8, 6, 6, 6, 6], [2, 8, 8, 8, 6, 6, 6, 6], [8, 8, 8, 6, 6, 6, 6], [11, 11, 6, 6, 6, 6], [9, 6, 6, 6, 6], [6, 6, 6, 6], [12, 12, 12], [11, 11], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0045 w150MassD6Chunk0045_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0046 w150MassD6Chunk0046_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775942945477768491951748262268145334572814932939636736⟩

theorem w150D6Packet0039_misc : w150D6Packet0039Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0039_vertices01 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0039_vertices02 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0039_vertices03 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0039_vertices04 : sliceAll w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0039_vertices_all : sliceLedger w150D6Packet0039Packet.geometry.vertices (fastVertexTest w150D6Packet0039Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_vertices01, w150D6Packet0039_vertices02, w150D6Packet0039_vertices03, w150D6Packet0039_vertices04] <;> decide

theorem w150D6Packet0039_vertices_all_standard : sliceLedger w150D6Packet0039Packet.geometry.vertices (w150D6Packet0039Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0039_vertices_all

theorem w150D6Packet0039_planes01 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0039_planes02 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0039_planes03 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0039_planes04 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0039_planes05 : sliceAll w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0039_planes_all : sliceLedger w150D6Packet0039Packet.geometry.planes (fun G => G.check w150D6Packet0039Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_planes01, w150D6Packet0039_planes02, w150D6Packet0039_planes03, w150D6Packet0039_planes04, w150D6Packet0039_planes05] <;> decide

theorem w150D6Packet0039_pairs01 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0039_pairs02 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0039_pairs03 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0039_pairs04 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0039_pairs05 : sliceAll (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0039_pairs_all : sliceLedger (List.range w150D6Packet0039Packet.geometry.faces.length) w150D6Packet0039Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_pairs01, w150D6Packet0039_pairs02, w150D6Packet0039_pairs03, w150D6Packet0039_pairs04, w150D6Packet0039_pairs05] <;> decide

theorem w150D6Packet0039_volumes01 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes02 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes03 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes04 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes05 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes06 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes07 : sliceAll (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0039_volumes_all : sliceLedger (List.finRange w150D6Packet0039Packet.masses.length) (w150D6Packet0039Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0039_volumes01, w150D6Packet0039_volumes02, w150D6Packet0039_volumes03, w150D6Packet0039_volumes04, w150D6Packet0039_volumes05, w150D6Packet0039_volumes06, w150D6Packet0039_volumes07] <;> decide

def w150D6Packet0039 : List (ChamberPacket 5) := [w150D6Packet0039Packet]

theorem w150D6Packet0039_checked : w150D6Packet0039.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0039_misc w150D6Packet0039_vertices_all_standard w150D6Packet0039_planes_all w150D6Packet0039_pairs_all w150D6Packet0039_volumes_all, rfl⟩

theorem w150D6Packet0039_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0039) 32651735040000000000000 62914752000 = true := by decide +kernel


end Goldbach.DS7.Finite
