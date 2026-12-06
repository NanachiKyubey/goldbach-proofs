import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part108
import Goldbach.DoubleSieve7Data150MassD6Part109
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0364Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7719, 8445, 9008, 9048, 10784, 12596], 16⟩, [⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![460, 554, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 562, 562, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 7, 4], ![0, 1, 8, 11, 10, 4], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 9, 4, 5], ![0, 15, 12, 9, 10, 4]], [
      ⟨⟨![⟨0, 98⟩, ⟨0, 90⟩, ⟨0, 141⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 266844⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 9, 17], [3, 4, 5, 6, 7, 8, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [0, 1, 2, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨27000, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 43⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨8928, 0⟩⟩, [1, 3, 14], [2, 4, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 37392⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3, 4, 5, 10, 18], [6, 7, 8, 11, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨28, 0⟩, ⟨45, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨74160, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨15888, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 119076⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [7, 9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4], [7, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 11, 2, 2, 2, 2], [0, 0, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [12, 12, 12], [1, 1], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0648 w150MassD6Chunk0648_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0649 w150MassD6Chunk0649_checked ⟨12, by decide⟩],
    161390602950985728260060282036118072660614322885869800413741393703622639628822060645162828312869320007405920549773246464⟩

theorem w150D6Packet0364_misc : w150D6Packet0364Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0364_vertices01 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0364_vertices02 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0364_vertices03 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0364_vertices04 : sliceAll w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0364_vertices_all : sliceLedger w150D6Packet0364Packet.geometry.vertices (fastVertexTest w150D6Packet0364Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_vertices01, w150D6Packet0364_vertices02, w150D6Packet0364_vertices03, w150D6Packet0364_vertices04] <;> decide

theorem w150D6Packet0364_vertices_all_standard : sliceLedger w150D6Packet0364Packet.geometry.vertices (w150D6Packet0364Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0364_vertices_all

theorem w150D6Packet0364_planes01 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0364_planes02 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0364_planes03 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0364_planes04 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0364_planes05 : sliceAll w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0364_planes_all : sliceLedger w150D6Packet0364Packet.geometry.planes (fun G => G.check w150D6Packet0364Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_planes01, w150D6Packet0364_planes02, w150D6Packet0364_planes03, w150D6Packet0364_planes04, w150D6Packet0364_planes05] <;> decide

theorem w150D6Packet0364_pairs01 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0364_pairs02 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0364_pairs03 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0364_pairs04 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0364_pairs05 : sliceAll (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0364_pairs_all : sliceLedger (List.range w150D6Packet0364Packet.geometry.faces.length) w150D6Packet0364Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_pairs01, w150D6Packet0364_pairs02, w150D6Packet0364_pairs03, w150D6Packet0364_pairs04, w150D6Packet0364_pairs05] <;> decide

theorem w150D6Packet0364_volumes01 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes02 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes03 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes04 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes05 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes06 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes07 : sliceAll (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0364_volumes_all : sliceLedger (List.finRange w150D6Packet0364Packet.masses.length) (w150D6Packet0364Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0364_volumes01, w150D6Packet0364_volumes02, w150D6Packet0364_volumes03, w150D6Packet0364_volumes04, w150D6Packet0364_volumes05, w150D6Packet0364_volumes06, w150D6Packet0364_volumes07] <;> decide

def w150D6Packet0364 : List (ChamberPacket 5) := [w150D6Packet0364Packet]

theorem w150D6Packet0364_checked : w150D6Packet0364.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0364_misc w150D6Packet0364_vertices_all_standard w150D6Packet0364_planes_all w150D6Packet0364_pairs_all w150D6Packet0364_volumes_all, rfl⟩

theorem w150D6Packet0364_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0364) 32651735040000000000000 422668800 = true := by decide +kernel


end Goldbach.DS7.Finite
