import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0554Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8266, 8334, 11946, 11974, 12036, 12244], 18⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 670, 670, 672, 676], 1⟩, ⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![1368, 1368, 2012, 2012, 2012, 2028], 3⟩, ⟨![472, 472, 660, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 7, 9, 5], ![0, 1, 8, 7, 10, 9], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 11, 1, 3, 4, 5], ![0, 11, 1, 8, 9, 5], ![0, 11, 1, 8, 4, 5], ![0, 11, 12, 8, 9, 5], ![0, 11, 12, 8, 4, 5], ![0, 11, 12, 13, 9, 5], ![0, 14, 8, 7, 9, 5], ![0, 14, 8, 7, 10, 9], ![0, 14, 8, 6, 7, 5], ![0, 14, 8, 6, 4, 5], ![0, 14, 15, 7, 9, 5], ![0, 14, 15, 7, 10, 9], ![0, 14, 15, 13, 9, 5], ![0, 14, 12, 8, 9, 5], ![0, 14, 12, 8, 4, 5], ![0, 14, 12, 13, 9, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 6, 13, 14, 15, 16], [7, 8, 9, 10, 11, 12, 20, 21, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 1368⟩⟩, [1, 5, 15], [2, 6, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨912, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 912⟩⟩, [3, 4, 13, 14], [5, 6, 15, 16]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩], ⟨3396, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [8, 10, 20], [9, 11, 21]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [10, 11, 20, 21], [12, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨912, 0⟩⟩, [13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [17, 18], [19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨5, 0⟩], ⟨0, 2736⟩⟩, [17, 18, 19], [20, 21, 22]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 12, 12, 12, 2, 2, 2], [6, 6, 12, 12, 12, 2, 2, 2], [4, 12, 12, 12, 2, 2, 2], [12, 12, 12, 2, 2, 2], [13, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨66, by decide⟩],
    161390602950985656588226396359379242599746318217799032392385861965446308058014623068005018076612773569233975676948709376⟩

theorem w150D6Packet0554_misc : w150D6Packet0554Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0554_vertices01 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0554_vertices02 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0554_vertices03 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0554_vertices04 : sliceAll w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0554_vertices_all : sliceLedger w150D6Packet0554Packet.geometry.vertices (fastVertexTest w150D6Packet0554Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_vertices01, w150D6Packet0554_vertices02, w150D6Packet0554_vertices03, w150D6Packet0554_vertices04] <;> decide

theorem w150D6Packet0554_vertices_all_standard : sliceLedger w150D6Packet0554Packet.geometry.vertices (w150D6Packet0554Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0554_vertices_all

theorem w150D6Packet0554_planes01 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0554_planes02 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0554_planes03 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0554_planes04 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0554_planes05 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0554_planes06 : sliceAll w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0554_planes_all : sliceLedger w150D6Packet0554Packet.geometry.planes (fun G => G.check w150D6Packet0554Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_planes01, w150D6Packet0554_planes02, w150D6Packet0554_planes03, w150D6Packet0554_planes04, w150D6Packet0554_planes05, w150D6Packet0554_planes06] <;> decide

theorem w150D6Packet0554_pairs01 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs02 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs03 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs04 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs05 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs06 : sliceAll (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 20 3 = true := by
  decide +kernel

theorem w150D6Packet0554_pairs_all : sliceLedger (List.range w150D6Packet0554Packet.geometry.faces.length) w150D6Packet0554Packet.pairTests 0 [4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_pairs01, w150D6Packet0554_pairs02, w150D6Packet0554_pairs03, w150D6Packet0554_pairs04, w150D6Packet0554_pairs05, w150D6Packet0554_pairs06] <;> decide

theorem w150D6Packet0554_volumes01 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes02 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes03 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes04 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes05 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes06 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes07 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes08 : sliceAll (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 2 = true := by
  decide +kernel

theorem w150D6Packet0554_volumes_all : sliceLedger (List.finRange w150D6Packet0554Packet.masses.length) (w150D6Packet0554Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0554_volumes01, w150D6Packet0554_volumes02, w150D6Packet0554_volumes03, w150D6Packet0554_volumes04, w150D6Packet0554_volumes05, w150D6Packet0554_volumes06, w150D6Packet0554_volumes07, w150D6Packet0554_volumes08] <;> decide

def w150D6Packet0554 : List (ChamberPacket 5) := [w150D6Packet0554Packet]

theorem w150D6Packet0554_checked : w150D6Packet0554.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0554_misc w150D6Packet0554_vertices_all_standard w150D6Packet0554_planes_all w150D6Packet0554_pairs_all w150D6Packet0554_volumes_all, rfl⟩

theorem w150D6Packet0554_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0554) 32651735040000000000000 669734400 = true := by decide +kernel


end Goldbach.DS7.Finite
