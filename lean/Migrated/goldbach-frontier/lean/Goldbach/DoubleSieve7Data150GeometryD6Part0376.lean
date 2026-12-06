import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part111
import Goldbach.DoubleSieve7Data150MassD6Part112
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0376Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7724, 7764, 7804, 10172, 10784, 13352], 16⟩, [⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![464, 464, 464, 660, 676, 872], 1⟩, ⟨![507, 507, 507, 621, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 468, 468, 660, 672, 876], 1⟩, ⟨![456, 464, 464, 660, 676, 880], 1⟩, ⟨![468, 468, 468, 660, 672, 864], 1⟩, ⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 10, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 11, 10, 6], ![0, 1, 8, 11, 6, 5], ![0, 1, 12, 2, 3, 6], ![0, 1, 12, 9, 3, 6], ![0, 1, 12, 9, 10, 6], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 4, 5], ![0, 13, 14, 7, 4, 5], ![0, 15, 12, 2, 3, 6], ![0, 15, 12, 9, 3, 6], ![0, 15, 12, 9, 10, 6], ![0, 15, 13, 2, 3, 6]], [
      ⟨⟨![⟨0, 47⟩, ⟨39, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 78⟩], ⟨0, 47448⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 8⟩, ⟨78, 0⟩], ⟨47448, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 39⟩], ⟨0, 23724⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 87744⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [3, 10, 17], [4, 11, 18]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩], ⟨31836, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 102⟩], ⟨0, 63672⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨51, 0⟩], ⟨39756, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨45, 0⟩], ⟨27780, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [9, 16], [10, 11, 17, 18]⟩,
      ⟨⟨![⟨0, 59⟩, ⟨51, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 114⟩], ⟨0, 85176⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩, ⟨114, 0⟩], ⟨85176, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨114, 0⟩], ⟨23796, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 57⟩], ⟨0, 42588⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 17148⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [12, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [13, 13, 4, 4, 4, 4, 5, 5, 5, 5], [6, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [14, 15, 16, 17, 17, 17, 17], [15, 16, 17, 17, 17, 17], [16, 17, 17, 17, 17], [17, 17, 17, 17], [13, 13, 18], [6, 18], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0665 w150MassD6Chunk0665_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0666 w150MassD6Chunk0666_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0667 w150MassD6Chunk0667_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660614322885869807097780905542361582862307054417691794036128382605352764225089437696⟩

theorem w150D6Packet0376_misc : w150D6Packet0376Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0376_vertices01 : sliceAll w150D6Packet0376Packet.geometry.vertices (fastVertexTest w150D6Packet0376Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0376_vertices02 : sliceAll w150D6Packet0376Packet.geometry.vertices (fastVertexTest w150D6Packet0376Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0376_vertices03 : sliceAll w150D6Packet0376Packet.geometry.vertices (fastVertexTest w150D6Packet0376Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0376_vertices04 : sliceAll w150D6Packet0376Packet.geometry.vertices (fastVertexTest w150D6Packet0376Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0376_vertices_all : sliceLedger w150D6Packet0376Packet.geometry.vertices (fastVertexTest w150D6Packet0376Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0376_vertices01, w150D6Packet0376_vertices02, w150D6Packet0376_vertices03, w150D6Packet0376_vertices04] <;> decide

theorem w150D6Packet0376_vertices_all_standard : sliceLedger w150D6Packet0376Packet.geometry.vertices (w150D6Packet0376Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0376_vertices_all

theorem w150D6Packet0376_planes01 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes02 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes03 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes04 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes05 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes06 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0376_planes07 : sliceAll w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0376_planes_all : sliceLedger w150D6Packet0376Packet.geometry.planes (fun G => G.check w150D6Packet0376Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0376_planes01, w150D6Packet0376_planes02, w150D6Packet0376_planes03, w150D6Packet0376_planes04, w150D6Packet0376_planes05, w150D6Packet0376_planes06, w150D6Packet0376_planes07] <;> decide

theorem w150D6Packet0376_pairs01 : sliceAll (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0376_pairs02 : sliceAll (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0376_pairs03 : sliceAll (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0376_pairs04 : sliceAll (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0376_pairs05 : sliceAll (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0376_pairs_all : sliceLedger (List.range w150D6Packet0376Packet.geometry.faces.length) w150D6Packet0376Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0376_pairs01, w150D6Packet0376_pairs02, w150D6Packet0376_pairs03, w150D6Packet0376_pairs04, w150D6Packet0376_pairs05] <;> decide

theorem w150D6Packet0376_volumes01 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes02 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes03 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes04 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes05 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes06 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes07 : sliceAll (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0376_volumes_all : sliceLedger (List.finRange w150D6Packet0376Packet.masses.length) (w150D6Packet0376Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0376_volumes01, w150D6Packet0376_volumes02, w150D6Packet0376_volumes03, w150D6Packet0376_volumes04, w150D6Packet0376_volumes05, w150D6Packet0376_volumes06, w150D6Packet0376_volumes07] <;> decide

def w150D6Packet0376 : List (ChamberPacket 5) := [w150D6Packet0376Packet]

theorem w150D6Packet0376_checked : w150D6Packet0376.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0376_misc w150D6Packet0376_vertices_all_standard w150D6Packet0376_planes_all w150D6Packet0376_pairs_all w150D6Packet0376_volumes_all, rfl⟩

theorem w150D6Packet0376_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0376) 32651735040000000000000 1812211200 = true := by decide +kernel


end Goldbach.DS7.Finite
