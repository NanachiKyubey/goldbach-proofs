import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part087
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0319Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8784, 9132, 10114, 10782, 12136, 13852], 18⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 558, 566, 676, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 550, 566, 566, 676, 786], 1⟩, ⟨![503, 503, 566, 566, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 3, 6, 4, 5], ![0, 13, 3, 6, 7, 5], ![0, 13, 3, 8, 6, 7], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨38076, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨53724, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩, ⟨0, 37⟩], ⟨0, 16476⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩, ⟨47, 0⟩, ⟨98, 0⟩], ⟨199248, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 76524⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 76524⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 637⟩], ⟨0, 424788⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 637⟩], ⟨0, 353364⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36324⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨32676, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 43⟩], ⟨0, 33360⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 228⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36324⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [13, 14], [15, 16]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [14, 16, 16, 16], [16, 16, 16], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0517 w150MassD6Chunk0517_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0518 w150MassD6Chunk0518_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0519 w150MassD6Chunk0519_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627830721955533868580381130859329328665728597308234774597246915161620480⟩

theorem w150D6Packet0319_misc : w150D6Packet0319Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0319_vertices01 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0319_vertices02 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0319_vertices03 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0319_vertices04 : sliceAll w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0319_vertices_all : sliceLedger w150D6Packet0319Packet.geometry.vertices (fastVertexTest w150D6Packet0319Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_vertices01, w150D6Packet0319_vertices02, w150D6Packet0319_vertices03, w150D6Packet0319_vertices04] <;> decide

theorem w150D6Packet0319_vertices_all_standard : sliceLedger w150D6Packet0319Packet.geometry.vertices (w150D6Packet0319Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0319_vertices_all

theorem w150D6Packet0319_planes01 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes02 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes03 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes04 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes05 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes06 : sliceAll w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0319_planes_all : sliceLedger w150D6Packet0319Packet.geometry.planes (fun G => G.check w150D6Packet0319Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_planes01, w150D6Packet0319_planes02, w150D6Packet0319_planes03, w150D6Packet0319_planes04, w150D6Packet0319_planes05, w150D6Packet0319_planes06] <;> decide

theorem w150D6Packet0319_pairs01 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0319_pairs02 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0319_pairs03 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0319_pairs04 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0319_pairs05 : sliceAll (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0319_pairs_all : sliceLedger (List.range w150D6Packet0319Packet.geometry.faces.length) w150D6Packet0319Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_pairs01, w150D6Packet0319_pairs02, w150D6Packet0319_pairs03, w150D6Packet0319_pairs04, w150D6Packet0319_pairs05] <;> decide

theorem w150D6Packet0319_volumes01 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes02 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes03 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes04 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes05 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes06 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes07 : sliceAll (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0319_volumes_all : sliceLedger (List.finRange w150D6Packet0319Packet.masses.length) (w150D6Packet0319Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0319_volumes01, w150D6Packet0319_volumes02, w150D6Packet0319_volumes03, w150D6Packet0319_volumes04, w150D6Packet0319_volumes05, w150D6Packet0319_volumes06, w150D6Packet0319_volumes07] <;> decide

def w150D6Packet0319 : List (ChamberPacket 5) := [w150D6Packet0319Packet]

theorem w150D6Packet0319_checked : w150D6Packet0319.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0319_misc w150D6Packet0319_vertices_all_standard w150D6Packet0319_planes_all w150D6Packet0319_pairs_all w150D6Packet0319_volumes_all, rfl⟩

theorem w150D6Packet0319_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0319) 32651735040000000000000 288611004000 = true := by decide +kernel


end Goldbach.DS7.Finite
