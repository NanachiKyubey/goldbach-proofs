import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part098
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0336Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10308, 10364, 10420, 12052, 13488, 15368], 20⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 4, 5, 10], ![0, 1, 3, 4, 9, 10], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 3, 8, 9], ![0, 1, 11, 3, 4, 9], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 4, 9], ![0, 13, 3, 8, 9, 10], ![0, 13, 3, 4, 5, 10], ![0, 13, 3, 4, 9, 10], ![0, 13, 14, 8, 9, 10], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 4], ![0, 15, 2, 6, 7, 4], ![0, 15, 13, 3, 4, 5]], [
      ⟨⟨![⟨0, 59⟩, ⟨0, 8⟩, ⟨31, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [0, 16], [1, 2, 17, 18]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨10, 0⟩, ⟨6, 0⟩, ⟨0, 45⟩], ⟨0, 17388⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 4], [5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨35, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 33768⟩⟩, [1, 6, 17], [2, 7, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 6⟩, ⟨11, 0⟩], ⟨0, 5460⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨9, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨37, 0⟩], ⟨12012, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨9, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨11, 0⟩], ⟨0, 5460⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨7, 0⟩, ⟨0, 4⟩, ⟨11, 0⟩, ⟨33, 0⟩], ⟨28296, 0⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨16020, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [2, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 8, 8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 14, 15, 15, 15, 15], [16, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [15, 15, 15, 15], [0, 0, 17], [5, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨22, by decide⟩],
    161390602950985728260060282036118072660851465084627830666008378919659375697590551346287025911281191737400970314592026624⟩

theorem w150D6Packet0336_misc : w150D6Packet0336Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0336_vertices01 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0336_vertices02 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0336_vertices03 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0336_vertices04 : sliceAll w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0336_vertices_all : sliceLedger w150D6Packet0336Packet.geometry.vertices (fastVertexTest w150D6Packet0336Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_vertices01, w150D6Packet0336_vertices02, w150D6Packet0336_vertices03, w150D6Packet0336_vertices04] <;> decide

theorem w150D6Packet0336_vertices_all_standard : sliceLedger w150D6Packet0336Packet.geometry.vertices (w150D6Packet0336Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0336_vertices_all

theorem w150D6Packet0336_planes01 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes02 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes03 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes04 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes05 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes06 : sliceAll w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0336_planes_all : sliceLedger w150D6Packet0336Packet.geometry.planes (fun G => G.check w150D6Packet0336Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_planes01, w150D6Packet0336_planes02, w150D6Packet0336_planes03, w150D6Packet0336_planes04, w150D6Packet0336_planes05, w150D6Packet0336_planes06] <;> decide

theorem w150D6Packet0336_pairs01 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0336_pairs02 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0336_pairs03 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0336_pairs04 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0336_pairs05 : sliceAll (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0336_pairs_all : sliceLedger (List.range w150D6Packet0336Packet.geometry.faces.length) w150D6Packet0336Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_pairs01, w150D6Packet0336_pairs02, w150D6Packet0336_pairs03, w150D6Packet0336_pairs04, w150D6Packet0336_pairs05] <;> decide

theorem w150D6Packet0336_volumes01 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes02 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes03 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes04 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes05 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes06 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes07 : sliceAll (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0336_volumes_all : sliceLedger (List.finRange w150D6Packet0336Packet.masses.length) (w150D6Packet0336Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0336_volumes01, w150D6Packet0336_volumes02, w150D6Packet0336_volumes03, w150D6Packet0336_volumes04, w150D6Packet0336_volumes05, w150D6Packet0336_volumes06, w150D6Packet0336_volumes07] <;> decide

def w150D6Packet0336 : List (ChamberPacket 5) := [w150D6Packet0336Packet]

theorem w150D6Packet0336_checked : w150D6Packet0336.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0336_misc w150D6Packet0336_vertices_all_standard w150D6Packet0336_planes_all w150D6Packet0336_pairs_all w150D6Packet0336_volumes_all, rfl⟩

theorem w150D6Packet0336_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0336) 32651735040000000000000 539251200 = true := by decide +kernel


end Goldbach.DS7.Finite
