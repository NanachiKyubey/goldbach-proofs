import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0549Packet : ChamberPacket 5 :=
  ⟨⟨⟨![6908, 7000, 9936, 9998, 10038, 10120], 15⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 464, 668, 668, 668, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![468, 468, 660, 666, 666, 672], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 3, 4, 5, 8], ![0, 1, 3, 9, 4, 8], ![0, 1, 3, 9, 4, 6], ![0, 1, 2, 3, 9, 6], ![0, 1, 2, 10, 7, 6], ![0, 1, 2, 10, 9, 6], ![0, 11, 1, 4, 5, 8], ![0, 12, 1, 2, 3, 5], ![0, 12, 1, 3, 5, 8], ![0, 12, 1, 3, 9, 8], ![0, 12, 1, 2, 3, 9], ![0, 12, 1, 2, 10, 9], ![0, 12, 11, 1, 9, 8], ![0, 12, 11, 1, 10, 9], ![0, 12, 11, 13, 9, 8], ![0, 12, 11, 14, 10, 9], ![0, 12, 11, 14, 13, 9], ![0, 12, 11, 1, 5, 8]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2916⟩⟩, [0, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8316⟩⟩, [0, 1, 2, 10, 11], [6, 7, 8, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14], [9, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 9444⟩⟩, [3, 4, 5, 11, 12], [6, 7, 8, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4044⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 8⟩], ⟨0, 19548⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 11⟩], ⟨0, 24948⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 4⟩, ⟨0, 6⟩], ⟨0, 14832⟩⟩, [15, 16], [18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8316, 0⟩⟩, [15, 16, 17, 18, 19], [20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10116⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 6, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], [2, 2, 3, 3, 11, 11, 11, 11, 11, 4], [3, 6, 6, 11, 11, 11, 11, 11, 4], [6, 6, 11, 11, 11, 11, 11, 4], [12, 11, 11, 11, 11, 11, 4], [11, 11, 11, 11, 11, 4], [12, 13, 14, 14, 15], [13, 14, 14, 15], [16, 16, 15], [17, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨47, by decide⟩],
    161390602950985656588226396359379242600220602615315079528840808720041893728537015434798423115936520853243894126348337152⟩

theorem w150D6Packet0549_misc : w150D6Packet0549Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0549_vertices01 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0549_vertices02 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0549_vertices03 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0549_vertices04 : sliceAll w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0549_vertices_all : sliceLedger w150D6Packet0549Packet.geometry.vertices (fastVertexTest w150D6Packet0549Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_vertices01, w150D6Packet0549_vertices02, w150D6Packet0549_vertices03, w150D6Packet0549_vertices04] <;> decide

theorem w150D6Packet0549_vertices_all_standard : sliceLedger w150D6Packet0549Packet.geometry.vertices (w150D6Packet0549Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0549_vertices_all

theorem w150D6Packet0549_planes01 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes02 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes03 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes04 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes05 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes06 : sliceAll w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0549_planes_all : sliceLedger w150D6Packet0549Packet.geometry.planes (fun G => G.check w150D6Packet0549Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_planes01, w150D6Packet0549_planes02, w150D6Packet0549_planes03, w150D6Packet0549_planes04, w150D6Packet0549_planes05, w150D6Packet0549_planes06] <;> decide

theorem w150D6Packet0549_pairs01 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs02 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs03 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs04 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs05 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs06 : sliceAll (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0549_pairs_all : sliceLedger (List.range w150D6Packet0549Packet.geometry.faces.length) w150D6Packet0549Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_pairs01, w150D6Packet0549_pairs02, w150D6Packet0549_pairs03, w150D6Packet0549_pairs04, w150D6Packet0549_pairs05, w150D6Packet0549_pairs06] <;> decide

theorem w150D6Packet0549_volumes01 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes02 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes03 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes04 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes05 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes06 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes07 : sliceAll (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0549_volumes_all : sliceLedger (List.finRange w150D6Packet0549Packet.masses.length) (w150D6Packet0549Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0549_volumes01, w150D6Packet0549_volumes02, w150D6Packet0549_volumes03, w150D6Packet0549_volumes04, w150D6Packet0549_volumes05, w150D6Packet0549_volumes06, w150D6Packet0549_volumes07] <;> decide

def w150D6Packet0549 : List (ChamberPacket 5) := [w150D6Packet0549Packet]

theorem w150D6Packet0549_checked : w150D6Packet0549.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0549_misc w150D6Packet0549_vertices_all_standard w150D6Packet0549_planes_all w150D6Packet0549_pairs_all w150D6Packet0549_volumes_all, rfl⟩

theorem w150D6Packet0549_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0549) 32651735040000000000000 132480000 = true := by decide +kernel


end Goldbach.DS7.Finite
