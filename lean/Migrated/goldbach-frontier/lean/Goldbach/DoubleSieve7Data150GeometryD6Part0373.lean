import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part110
import Goldbach.DoubleSieve7Data150MassD6Part111
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0373Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7550, 7804, 8152, 10386, 10784, 12924], 16⟩, [⟨![456, 513, 513, 660, 672, 786], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![468, 507, 507, 660, 672, 786], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![456, 511, 511, 660, 676, 786], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 1, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 6, 4], ![0, 10, 1, 8, 2, 6], ![0, 10, 13, 2, 3, 4], ![0, 10, 13, 2, 6, 4], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 4], ![0, 10, 13, 14, 6, 4], ![0, 10, 13, 14, 12, 4], ![0, 10, 15, 8, 2, 6], ![0, 10, 15, 13, 2, 6], ![0, 10, 15, 13, 14, 6]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩], ⟨0, 34524⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 26⟩], ⟨0, 324⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 64524⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨0, 37620⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 53268⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 47988⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 637⟩], ⟨0, 449460⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 30⟩, ⟨8, 0⟩, ⟨0, 637⟩], ⟨0, 449460⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 645⟩, ⟨0, 128⟩, ⟨60, 0⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1438560⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 49⟩], ⟨0, 54360⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 86⟩, ⟨0, 180⟩, ⟨8, 0⟩, ⟨0, 86⟩, ⟨0, 2107⟩], ⟨0, 1600116⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 43⟩, ⟨98, 0⟩], ⟨21972, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 645⟩, ⟨0, 128⟩, ⟨60, 0⟩, ⟨0, 645⟩, ⟨0, 833⟩], ⟨0, 1314480⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 37212⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 34980⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 14508⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0660 w150MassD6Chunk0660_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0661 w150MassD6Chunk0661_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0662 w150MassD6Chunk0662_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660614322885869807097780905542361582862262278702723520841760535230920831742200774656⟩

theorem w150D6Packet0373_misc : w150D6Packet0373Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0373_vertices01 : sliceAll w150D6Packet0373Packet.geometry.vertices (fastVertexTest w150D6Packet0373Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0373_vertices02 : sliceAll w150D6Packet0373Packet.geometry.vertices (fastVertexTest w150D6Packet0373Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0373_vertices03 : sliceAll w150D6Packet0373Packet.geometry.vertices (fastVertexTest w150D6Packet0373Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0373_vertices04 : sliceAll w150D6Packet0373Packet.geometry.vertices (fastVertexTest w150D6Packet0373Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0373_vertices_all : sliceLedger w150D6Packet0373Packet.geometry.vertices (fastVertexTest w150D6Packet0373Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0373_vertices01, w150D6Packet0373_vertices02, w150D6Packet0373_vertices03, w150D6Packet0373_vertices04] <;> decide

theorem w150D6Packet0373_vertices_all_standard : sliceLedger w150D6Packet0373Packet.geometry.vertices (w150D6Packet0373Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0373_vertices_all

theorem w150D6Packet0373_planes01 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes02 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes03 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes04 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes05 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes06 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0373_planes07 : sliceAll w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0373_planes_all : sliceLedger w150D6Packet0373Packet.geometry.planes (fun G => G.check w150D6Packet0373Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0373_planes01, w150D6Packet0373_planes02, w150D6Packet0373_planes03, w150D6Packet0373_planes04, w150D6Packet0373_planes05, w150D6Packet0373_planes06, w150D6Packet0373_planes07] <;> decide

theorem w150D6Packet0373_pairs01 : sliceAll (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0373_pairs02 : sliceAll (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0373_pairs03 : sliceAll (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0373_pairs04 : sliceAll (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0373_pairs05 : sliceAll (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0373_pairs_all : sliceLedger (List.range w150D6Packet0373Packet.geometry.faces.length) w150D6Packet0373Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0373_pairs01, w150D6Packet0373_pairs02, w150D6Packet0373_pairs03, w150D6Packet0373_pairs04, w150D6Packet0373_pairs05] <;> decide

theorem w150D6Packet0373_volumes01 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes02 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes03 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes04 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes05 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes06 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes07 : sliceAll (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0373_volumes_all : sliceLedger (List.finRange w150D6Packet0373Packet.masses.length) (w150D6Packet0373Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0373_volumes01, w150D6Packet0373_volumes02, w150D6Packet0373_volumes03, w150D6Packet0373_volumes04, w150D6Packet0373_volumes05, w150D6Packet0373_volumes06, w150D6Packet0373_volumes07] <;> decide

def w150D6Packet0373 : List (ChamberPacket 5) := [w150D6Packet0373Packet]

theorem w150D6Packet0373_checked : w150D6Packet0373.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0373_misc w150D6Packet0373_vertices_all_standard w150D6Packet0373_planes_all w150D6Packet0373_pairs_all w150D6Packet0373_volumes_all, rfl⟩

theorem w150D6Packet0373_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0373) 32651735040000000000000 59129136000 = true := by decide +kernel


end Goldbach.DS7.Finite
