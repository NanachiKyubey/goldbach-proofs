import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part139
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0492Packet : ChamberPacket 5 :=
  ⟨⟨⟨![6948, 7257, 7659, 9936, 10008, 12192], 15⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![480, 480, 480, 660, 660, 840], 1⟩, ⟨![480, 480, 534, 660, 660, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![480, 507, 507, 660, 660, 786], 1⟩, ⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 480, 480, 660, 660, 864], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 6], ![0, 1, 4, 6, 7, 8], ![0, 1, 4, 6, 9, 8], ![0, 1, 4, 5, 6, 9], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 4, 7], ![0, 10, 1, 4, 7, 8], ![0, 10, 11, 2, 3, 4], ![0, 10, 11, 2, 4, 7], ![0, 10, 11, 12, 2, 7], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 4, 6, 7], ![0, 11, 2, 4, 5, 6], ![0, 11, 13, 2, 3, 5], ![0, 11, 13, 2, 5, 6], ![0, 11, 13, 14, 2, 6], ![0, 11, 14, 2, 6, 7], ![0, 11, 14, 12, 2, 7]], [
      ⟨⟨![⟨13, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩], ⟨15360, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨11, 0⟩, ⟨0, 15⟩], ⟨0, 5628⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩], ⟨4104, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨11556, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 22776⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 15936⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [9, 12, 15], [10, 13, 14, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 34⟩], ⟨0, 37800⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 94⟩, ⟨26, 0⟩, ⟨0, 289⟩, ⟨0, 289⟩], ⟨0, 493836⟩⟩, [12, 13, 14], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 26⟩, ⟨185, 0⟩, ⟨0, 153⟩], ⟨2436, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 26544⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨5628, 0⟩⟩, [15, 16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩], ⟨0, 1212⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 12, 12, 12, 13, 13], [14, 12, 12, 12, 13, 13], [12, 12, 12, 13, 13], [10, 15, 16, 16], [15, 16, 16], [16, 16], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0829 w150MassD6Chunk0829_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0830 w150MassD6Chunk0830_checked ⟨5, by decide⟩],
    161390602950985728260058146049113980437662154209261582009547699371605655403143361915031888316555916798179610916147953664⟩

theorem w150D6Packet0492_misc : w150D6Packet0492Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0492_vertices01 : sliceAll w150D6Packet0492Packet.geometry.vertices (fastVertexTest w150D6Packet0492Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0492_vertices02 : sliceAll w150D6Packet0492Packet.geometry.vertices (fastVertexTest w150D6Packet0492Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0492_vertices03 : sliceAll w150D6Packet0492Packet.geometry.vertices (fastVertexTest w150D6Packet0492Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0492_vertices04 : sliceAll w150D6Packet0492Packet.geometry.vertices (fastVertexTest w150D6Packet0492Packet witness150Geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0492_vertices_all : sliceLedger w150D6Packet0492Packet.geometry.vertices (fastVertexTest w150D6Packet0492Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0492_vertices01, w150D6Packet0492_vertices02, w150D6Packet0492_vertices03, w150D6Packet0492_vertices04] <;> decide

theorem w150D6Packet0492_vertices_all_standard : sliceLedger w150D6Packet0492Packet.geometry.vertices (w150D6Packet0492Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0492_vertices_all

theorem w150D6Packet0492_planes01 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes02 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes03 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes04 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes05 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes06 : sliceAll w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0492_planes_all : sliceLedger w150D6Packet0492Packet.geometry.planes (fun G => G.check w150D6Packet0492Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0492_planes01, w150D6Packet0492_planes02, w150D6Packet0492_planes03, w150D6Packet0492_planes04, w150D6Packet0492_planes05, w150D6Packet0492_planes06] <;> decide

theorem w150D6Packet0492_pairs01 : sliceAll (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0492_pairs02 : sliceAll (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0492_pairs03 : sliceAll (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0492_pairs04 : sliceAll (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0492_pairs05 : sliceAll (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0492_pairs_all : sliceLedger (List.range w150D6Packet0492Packet.geometry.faces.length) w150D6Packet0492Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0492_pairs01, w150D6Packet0492_pairs02, w150D6Packet0492_pairs03, w150D6Packet0492_pairs04, w150D6Packet0492_pairs05] <;> decide

theorem w150D6Packet0492_volumes01 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes02 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes03 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes04 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes05 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes06 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes07 : sliceAll (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0492_volumes_all : sliceLedger (List.finRange w150D6Packet0492Packet.masses.length) (w150D6Packet0492Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0492_volumes01, w150D6Packet0492_volumes02, w150D6Packet0492_volumes03, w150D6Packet0492_volumes04, w150D6Packet0492_volumes05, w150D6Packet0492_volumes06, w150D6Packet0492_volumes07] <;> decide

def w150D6Packet0492 : List (ChamberPacket 5) := [w150D6Packet0492Packet]

theorem w150D6Packet0492_checked : w150D6Packet0492.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0492_misc w150D6Packet0492_vertices_all_standard w150D6Packet0492_planes_all w150D6Packet0492_pairs_all w150D6Packet0492_volumes_all, rfl⟩

theorem w150D6Packet0492_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0492) 32651735040000000000000 77262336000 = true := by decide +kernel


end Goldbach.DS7.Finite
