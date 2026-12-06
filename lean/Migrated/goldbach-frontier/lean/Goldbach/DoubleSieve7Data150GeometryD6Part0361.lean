import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part107
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0361Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7495, 7893, 8570, 9366, 10784, 13492], 16⟩, [⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 456, 564, 564, 672, 888], 1⟩, ⟨![456, 456, 562, 562, 676, 888], 1⟩, ⟨![456, 456, 464, 660, 676, 888], 1⟩, ⟨![456, 554, 562, 562, 676, 790], 1⟩, ⟨![505, 505, 562, 562, 676, 790], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![456, 456, 468, 660, 672, 888], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 672, 798], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 10, 3, 6, 4, 5], ![0, 10, 3, 6, 7, 5], ![0, 10, 3, 8, 6, 7], ![0, 10, 13, 8, 6, 7], ![0, 10, 13, 14, 6, 7], ![0, 10, 13, 14, 15, 7], ![0, 10, 14, 6, 4, 5], ![0, 10, 14, 6, 7, 5], ![0, 10, 14, 11, 4, 5], ![0, 10, 14, 11, 12, 5], ![0, 10, 14, 15, 7, 5], ![0, 10, 14, 15, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 31104⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32928⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 31332⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 51036⟩⟩, [6, 16], [7, 17]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 408⟩], ⟨0, 250656⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨0, 408⟩], ⟨0, 266160⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 51⟩], ⟨0, 50304⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 82368⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 8016⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨34272, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4008⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 2499⟩], ⟨0, 1586304⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨102, 0⟩], ⟨11628, 0⟩⟩, [14, 15, 18], [16, 17, 19]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 82368⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 51⟩], ⟨0, 31332⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 13, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 18, 18], [17, 17, 18, 18], [8, 19, 19], [19, 19], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0637 w150MassD6Chunk0637_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0638 w150MassD6Chunk0638_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0639 w150MassD6Chunk0639_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0640 w150MassD6Chunk0640_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0641 w150MassD6Chunk0641_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660614322885869807153830904526115163673210692198551545612102823028496577220889804800⟩

theorem w150D6Packet0361_misc : w150D6Packet0361Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0361_vertices01 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0361_vertices02 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0361_vertices03 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0361_vertices04 : sliceAll w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0361_vertices_all : sliceLedger w150D6Packet0361Packet.geometry.vertices (fastVertexTest w150D6Packet0361Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_vertices01, w150D6Packet0361_vertices02, w150D6Packet0361_vertices03, w150D6Packet0361_vertices04] <;> decide

theorem w150D6Packet0361_vertices_all_standard : sliceLedger w150D6Packet0361Packet.geometry.vertices (w150D6Packet0361Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0361_vertices_all

theorem w150D6Packet0361_planes01 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes02 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes03 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes04 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes05 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes06 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0361_planes07 : sliceAll w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0361_planes_all : sliceLedger w150D6Packet0361Packet.geometry.planes (fun G => G.check w150D6Packet0361Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_planes01, w150D6Packet0361_planes02, w150D6Packet0361_planes03, w150D6Packet0361_planes04, w150D6Packet0361_planes05, w150D6Packet0361_planes06, w150D6Packet0361_planes07] <;> decide

theorem w150D6Packet0361_pairs01 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0361_pairs02 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0361_pairs03 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0361_pairs04 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0361_pairs05 : sliceAll (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0361_pairs_all : sliceLedger (List.range w150D6Packet0361Packet.geometry.faces.length) w150D6Packet0361Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_pairs01, w150D6Packet0361_pairs02, w150D6Packet0361_pairs03, w150D6Packet0361_pairs04, w150D6Packet0361_pairs05] <;> decide

theorem w150D6Packet0361_volumes01 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes02 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes03 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes04 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes05 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes06 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes07 : sliceAll (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0361_volumes_all : sliceLedger (List.finRange w150D6Packet0361Packet.masses.length) (w150D6Packet0361Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0361_volumes01, w150D6Packet0361_volumes02, w150D6Packet0361_volumes03, w150D6Packet0361_volumes04, w150D6Packet0361_volumes05, w150D6Packet0361_volumes06, w150D6Packet0361_volumes07] <;> decide

def w150D6Packet0361 : List (ChamberPacket 5) := [w150D6Packet0361Packet]

theorem w150D6Packet0361_checked : w150D6Packet0361.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0361_misc w150D6Packet0361_vertices_all_standard w150D6Packet0361_planes_all w150D6Packet0361_pairs_all w150D6Packet0361_volumes_all, rfl⟩

theorem w150D6Packet0361_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0361) 32651735040000000000000 177256051200 = true := by decide +kernel


end Goldbach.DS7.Finite
