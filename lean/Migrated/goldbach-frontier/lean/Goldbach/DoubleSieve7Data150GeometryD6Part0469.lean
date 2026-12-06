import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part133
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0469Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7336, 8420, 9820, 10600, 10640, 10784], 16⟩, [⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 9, 10, 3, 4, 5], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 6, 4, 7], ![0, 13, 14, 12, 4, 7], ![0, 13, 14, 12, 15, 7], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 4, 7, 8], ![0, 13, 6, 4, 8, 5], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4], ![0, 13, 10, 3, 4, 5]], [
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨45, 0⟩], ⟨49716, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨21, 0⟩, ⟨22, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨62520, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨45, 0⟩], ⟨18696, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 18696⟩⟩, [2, 15], [3, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 13716⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [5, 8, 9, 12, 17], [6, 10, 11, 13, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [5, 6, 8, 9, 10, 11, 12, 13, 17, 18], [7, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18696, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨46, 0⟩, ⟨48, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨138984, 0⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨27432, 0⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨27, 0⟩, ⟨25, 0⟩, ⟨26, 0⟩, ⟨26, 0⟩], ⟨82056, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨37992, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 88⟩, ⟨0, 92⟩, ⟨0, 135⟩, ⟨0, 90⟩], ⟨0, 295044⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨44, 0⟩, ⟨45, 0⟩], ⟨132012, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 6, 6, 9, 9, 7, 7, 7, 10, 10, 10], [6, 6, 9, 9, 7, 7, 7, 10, 10, 10], [11, 12, 12, 7, 7, 7, 10, 10, 10], [12, 12, 7, 7, 7, 10, 10, 10], [6, 7, 7, 7, 10, 10, 10], [7, 7, 7, 10, 10, 10], [13, 13, 14, 14, 14], [4, 14, 14, 14], [14, 14, 14], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0793 w150MassD6Chunk0793_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0794 w150MassD6Chunk0794_checked ⟨13, by decide⟩],
    161390602950985728260058146049113980438373580805535430294670102956517254209754582455479843612909046223561007172799168512⟩

theorem w150D6Packet0469_misc : w150D6Packet0469Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0469_vertices01 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0469_vertices02 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0469_vertices03 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0469_vertices04 : sliceAll w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0469_vertices_all : sliceLedger w150D6Packet0469Packet.geometry.vertices (fastVertexTest w150D6Packet0469Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_vertices01, w150D6Packet0469_vertices02, w150D6Packet0469_vertices03, w150D6Packet0469_vertices04] <;> decide

theorem w150D6Packet0469_vertices_all_standard : sliceLedger w150D6Packet0469Packet.geometry.vertices (w150D6Packet0469Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0469_vertices_all

theorem w150D6Packet0469_planes01 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0469_planes02 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0469_planes03 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0469_planes04 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0469_planes05 : sliceAll w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0469_planes_all : sliceLedger w150D6Packet0469Packet.geometry.planes (fun G => G.check w150D6Packet0469Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_planes01, w150D6Packet0469_planes02, w150D6Packet0469_planes03, w150D6Packet0469_planes04, w150D6Packet0469_planes05] <;> decide

theorem w150D6Packet0469_pairs01 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0469_pairs02 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0469_pairs03 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0469_pairs04 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0469_pairs05 : sliceAll (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0469_pairs_all : sliceLedger (List.range w150D6Packet0469Packet.geometry.faces.length) w150D6Packet0469Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_pairs01, w150D6Packet0469_pairs02, w150D6Packet0469_pairs03, w150D6Packet0469_pairs04, w150D6Packet0469_pairs05] <;> decide

theorem w150D6Packet0469_volumes01 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes02 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes03 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes04 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes05 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes06 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes07 : sliceAll (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0469_volumes_all : sliceLedger (List.finRange w150D6Packet0469Packet.masses.length) (w150D6Packet0469Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0469_volumes01, w150D6Packet0469_volumes02, w150D6Packet0469_volumes03, w150D6Packet0469_volumes04, w150D6Packet0469_volumes05, w150D6Packet0469_volumes06, w150D6Packet0469_volumes07] <;> decide

def w150D6Packet0469 : List (ChamberPacket 5) := [w150D6Packet0469Packet]

theorem w150D6Packet0469_checked : w150D6Packet0469.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0469_misc w150D6Packet0469_vertices_all_standard w150D6Packet0469_planes_all w150D6Packet0469_pairs_all w150D6Packet0469_volumes_all, rfl⟩

theorem w150D6Packet0469_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0469) 32651735040000000000000 3272371200 = true := by decide +kernel


end Goldbach.DS7.Finite
