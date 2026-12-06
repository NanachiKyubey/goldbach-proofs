import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part146
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0510Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7328, 8272, 9776, 10592, 10784, 10848], 16⟩, [⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 668, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 6, 7], ![0, 1, 3, 8, 9, 10], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 6, 8, 10], ![0, 1, 3, 9, 11, 12], ![0, 1, 3, 9, 12, 10], ![0, 1, 3, 5, 6, 10], ![0, 1, 3, 5, 12, 10], ![0, 1, 3, 4, 11, 12], ![0, 1, 3, 4, 5, 12], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 9, 11, 12], ![0, 13, 1, 9, 12, 10], ![0, 13, 14, 1, 11, 12], ![0, 15, 1, 2, 4, 5], ![0, 15, 1, 4, 11, 12], ![0, 15, 1, 4, 5, 12], ![0, 15, 14, 1, 11, 12]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 47⟩], ⟨0, 121404⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 47⟩], ⟨0, 141924⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2, 4, 16], [5, 6, 7, 8, 9, 10, 11, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 17, 18], [12, 13, 14, 15, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨89064, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [3, 6, 7, 10, 17], [4, 5, 8, 9, 11, 18]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨70176, 0⟩⟩, [3, 4, 5, 12], [6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 60144⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨33360, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨91, 0⟩, ⟨95, 0⟩, ⟨93, 0⟩, ⟨3, 0⟩], ⟨190572, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨121404, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨44304, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨33816, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [3, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 5, 5, 5, 5], [8, 6, 6, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [6, 6, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 11, 11, 4, 4, 4, 4, 5, 5, 5, 5], [11, 11, 4, 4, 4, 4, 5, 5, 5, 5], [6, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 12, 13, 13, 13, 13], [8, 12, 13, 13, 13, 13], [12, 13, 13, 13, 13], [13, 13, 13, 13], [3, 3, 4], [6, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0874 w150MassD6Chunk0874_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0875 w150MassD6Chunk0875_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0876 w150MassD6Chunk0876_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0876 w150MassD6Chunk0876_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0876 w150MassD6Chunk0876_checked ⟨2, by decide⟩],
    161390602950985728260058146049082151750769070062921438694333772222358710118898086015952036583415097956357674586574159872⟩

theorem w150D6Packet0510_misc : w150D6Packet0510Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0510_vertices01 : sliceAll w150D6Packet0510Packet.geometry.vertices (fastVertexTest w150D6Packet0510Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0510_vertices02 : sliceAll w150D6Packet0510Packet.geometry.vertices (fastVertexTest w150D6Packet0510Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0510_vertices03 : sliceAll w150D6Packet0510Packet.geometry.vertices (fastVertexTest w150D6Packet0510Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0510_vertices04 : sliceAll w150D6Packet0510Packet.geometry.vertices (fastVertexTest w150D6Packet0510Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0510_vertices_all : sliceLedger w150D6Packet0510Packet.geometry.vertices (fastVertexTest w150D6Packet0510Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0510_vertices01, w150D6Packet0510_vertices02, w150D6Packet0510_vertices03, w150D6Packet0510_vertices04] <;> decide

theorem w150D6Packet0510_vertices_all_standard : sliceLedger w150D6Packet0510Packet.geometry.vertices (w150D6Packet0510Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0510_vertices_all

theorem w150D6Packet0510_planes01 : sliceAll w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0510_planes02 : sliceAll w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0510_planes03 : sliceAll w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0510_planes04 : sliceAll w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0510_planes05 : sliceAll w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 12 2 = true := by
  decide +kernel

theorem w150D6Packet0510_planes_all : sliceLedger w150D6Packet0510Packet.geometry.planes (fun G => G.check w150D6Packet0510Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0510_planes01, w150D6Packet0510_planes02, w150D6Packet0510_planes03, w150D6Packet0510_planes04, w150D6Packet0510_planes05] <;> decide

theorem w150D6Packet0510_pairs01 : sliceAll (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0510_pairs02 : sliceAll (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0510_pairs03 : sliceAll (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0510_pairs04 : sliceAll (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0510_pairs05 : sliceAll (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0510_pairs_all : sliceLedger (List.range w150D6Packet0510Packet.geometry.faces.length) w150D6Packet0510Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0510_pairs01, w150D6Packet0510_pairs02, w150D6Packet0510_pairs03, w150D6Packet0510_pairs04, w150D6Packet0510_pairs05] <;> decide

theorem w150D6Packet0510_volumes01 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes02 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes03 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes04 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes05 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes06 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes07 : sliceAll (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0510_volumes_all : sliceLedger (List.finRange w150D6Packet0510Packet.masses.length) (w150D6Packet0510Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0510_volumes01, w150D6Packet0510_volumes02, w150D6Packet0510_volumes03, w150D6Packet0510_volumes04, w150D6Packet0510_volumes05, w150D6Packet0510_volumes06, w150D6Packet0510_volumes07] <;> decide

def w150D6Packet0510 : List (ChamberPacket 5) := [w150D6Packet0510Packet]

theorem w150D6Packet0510_checked : w150D6Packet0510.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0510_misc w150D6Packet0510_vertices_all_standard w150D6Packet0510_planes_all w150D6Packet0510_pairs_all w150D6Packet0510_volumes_all, rfl⟩

theorem w150D6Packet0510_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0510) 32651735040000000000000 1732608000 = true := by decide +kernel


end Goldbach.DS7.Finite
