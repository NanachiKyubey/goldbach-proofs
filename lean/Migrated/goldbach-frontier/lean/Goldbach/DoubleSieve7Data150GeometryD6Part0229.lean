import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0229Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 8968, 9008, 9256, 10656, 10784], 16⟩, [⟨![558, 558, 558, 582, 672, 672], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 6, 5, 8], ![0, 1, 2, 6, 9, 8], ![0, 1, 6, 10, 5, 8], ![0, 1, 6, 10, 11, 8], ![0, 1, 6, 9, 11, 8], ![0, 1, 3, 12, 10, 5], ![0, 1, 3, 12, 4, 5], ![0, 1, 3, 6, 10, 5], ![0, 13, 14, 9, 11, 8], ![0, 13, 6, 10, 5, 8], ![0, 13, 6, 10, 11, 8], ![0, 13, 6, 9, 11, 8], ![0, 15, 13, 6, 10, 5], ![0, 15, 3, 12, 10, 5], ![0, 15, 3, 12, 4, 5], ![0, 15, 3, 6, 10, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2256⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8112⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3486⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [4, 6, 13], [5, 7, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4692, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7, 8, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [9, 17], [10, 18]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6996⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩], ⟨19572, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 4⟩], ⟨0, 16224⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [2, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 8, 9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [8, 9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [9, 9, 9, 5, 5, 5, 5, 6, 6, 6, 6], [10, 11, 5, 5, 5, 5, 6, 6, 6, 6], [11, 5, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 5, 6, 6, 6, 6], [12, 12, 12, 9, 9, 9, 9], [7, 13, 9, 9, 9, 9], [13, 9, 9, 9, 9], [9, 9, 9, 9], [14, 14, 14], [10, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0329 w150MassD6Chunk0329_checked ⟨68, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557718429873110213479401370301926246616826298113196032⟩

theorem w150D6Packet0229_misc : w150D6Packet0229Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0229_vertices01 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0229_vertices02 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0229_vertices03 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0229_vertices04 : sliceAll w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0229_vertices_all : sliceLedger w150D6Packet0229Packet.geometry.vertices (fastVertexTest w150D6Packet0229Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_vertices01, w150D6Packet0229_vertices02, w150D6Packet0229_vertices03, w150D6Packet0229_vertices04] <;> decide

theorem w150D6Packet0229_vertices_all_standard : sliceLedger w150D6Packet0229Packet.geometry.vertices (w150D6Packet0229Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0229_vertices_all

theorem w150D6Packet0229_planes01 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0229_planes02 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0229_planes03 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0229_planes04 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0229_planes05 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0229_planes06 : sliceAll w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0229_planes_all : sliceLedger w150D6Packet0229Packet.geometry.planes (fun G => G.check w150D6Packet0229Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_planes01, w150D6Packet0229_planes02, w150D6Packet0229_planes03, w150D6Packet0229_planes04, w150D6Packet0229_planes05, w150D6Packet0229_planes06] <;> decide

theorem w150D6Packet0229_pairs01 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0229_pairs02 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0229_pairs03 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0229_pairs04 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0229_pairs05 : sliceAll (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0229_pairs_all : sliceLedger (List.range w150D6Packet0229Packet.geometry.faces.length) w150D6Packet0229Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_pairs01, w150D6Packet0229_pairs02, w150D6Packet0229_pairs03, w150D6Packet0229_pairs04, w150D6Packet0229_pairs05] <;> decide

theorem w150D6Packet0229_volumes01 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes02 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes03 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes04 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes05 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes06 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes07 : sliceAll (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0229_volumes_all : sliceLedger (List.finRange w150D6Packet0229Packet.masses.length) (w150D6Packet0229Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0229_volumes01, w150D6Packet0229_volumes02, w150D6Packet0229_volumes03, w150D6Packet0229_volumes04, w150D6Packet0229_volumes05, w150D6Packet0229_volumes06, w150D6Packet0229_volumes07] <;> decide

def w150D6Packet0229 : List (ChamberPacket 5) := [w150D6Packet0229Packet]

theorem w150D6Packet0229_checked : w150D6Packet0229.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0229_misc w150D6Packet0229_vertices_all_standard w150D6Packet0229_planes_all w150D6Packet0229_pairs_all w150D6Packet0229_volumes_all, rfl⟩

theorem w150D6Packet0229_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0229) 32651735040000000000000 224640000 = true := by decide +kernel


end Goldbach.DS7.Finite
