import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part100
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0340Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10686, 10742, 10798, 11674, 13488, 14612], 20⟩, [⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 9, 4], ![0, 1, 11, 12, 7, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 4], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 10, 5], ![0, 15, 8, 9, 4, 5]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨3348, 0⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [0, 1, 2, 12, 13, 14, 15], [3, 4, 5, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [1, 6, 14], [2, 7, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨62256, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨41172, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 62256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨29100, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨53, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨41172, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨9024, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨22320, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 1, 1, 1, 1], [0, 0, 1, 1, 1, 1], [5, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0599 w150MassD6Chunk0599_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030836779591379357501995086102257850038706241536⟩

theorem w150D6Packet0340_misc : w150D6Packet0340Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0340_vertices01 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0340_vertices02 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0340_vertices03 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0340_vertices04 : sliceAll w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0340_vertices_all : sliceLedger w150D6Packet0340Packet.geometry.vertices (fastVertexTest w150D6Packet0340Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_vertices01, w150D6Packet0340_vertices02, w150D6Packet0340_vertices03, w150D6Packet0340_vertices04] <;> decide

theorem w150D6Packet0340_vertices_all_standard : sliceLedger w150D6Packet0340Packet.geometry.vertices (w150D6Packet0340Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0340_vertices_all

theorem w150D6Packet0340_planes01 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0340_planes02 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0340_planes03 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0340_planes04 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0340_planes05 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0340_planes06 : sliceAll w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0340_planes_all : sliceLedger w150D6Packet0340Packet.geometry.planes (fun G => G.check w150D6Packet0340Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_planes01, w150D6Packet0340_planes02, w150D6Packet0340_planes03, w150D6Packet0340_planes04, w150D6Packet0340_planes05, w150D6Packet0340_planes06] <;> decide

theorem w150D6Packet0340_pairs01 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0340_pairs02 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0340_pairs03 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0340_pairs04 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0340_pairs05 : sliceAll (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0340_pairs_all : sliceLedger (List.range w150D6Packet0340Packet.geometry.faces.length) w150D6Packet0340Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_pairs01, w150D6Packet0340_pairs02, w150D6Packet0340_pairs03, w150D6Packet0340_pairs04, w150D6Packet0340_pairs05] <;> decide

theorem w150D6Packet0340_volumes01 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes02 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes03 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes04 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes05 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes06 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes07 : sliceAll (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0340_volumes_all : sliceLedger (List.finRange w150D6Packet0340Packet.masses.length) (w150D6Packet0340Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0340_volumes01, w150D6Packet0340_volumes02, w150D6Packet0340_volumes03, w150D6Packet0340_volumes04, w150D6Packet0340_volumes05, w150D6Packet0340_volumes06, w150D6Packet0340_volumes07] <;> decide

def w150D6Packet0340 : List (ChamberPacket 5) := [w150D6Packet0340Packet]

theorem w150D6Packet0340_checked : w150D6Packet0340.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0340_misc w150D6Packet0340_vertices_all_standard w150D6Packet0340_planes_all w150D6Packet0340_pairs_all w150D6Packet0340_volumes_all, rfl⟩

theorem w150D6Packet0340_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0340) 32651735040000000000000 1224345600 = true := by decide +kernel


end Goldbach.DS7.Finite
