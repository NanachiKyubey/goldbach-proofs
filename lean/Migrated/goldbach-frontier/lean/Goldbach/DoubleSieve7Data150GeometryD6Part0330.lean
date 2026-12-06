import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part093
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0330Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7674, 8590, 9346, 9804, 10784, 11402], 16⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 2, 4, 5], ![0, 9, 1, 7, 3, 6], ![0, 9, 10, 1, 7, 3], ![0, 9, 10, 11, 7, 3], ![0, 9, 10, 11, 12, 3], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 7, 3], ![0, 10, 1, 8, 2, 4], ![0, 10, 13, 2, 3, 4], ![0, 10, 13, 2, 7, 3], ![0, 10, 13, 11, 7, 3], ![0, 10, 13, 11, 12, 3], ![0, 10, 13, 12, 3, 4], ![0, 10, 13, 12, 14, 4], ![0, 10, 15, 8, 2, 4], ![0, 10, 15, 13, 2, 4], ![0, 10, 15, 13, 14, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 48⟩], ⟨0, 30216⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 147⟩], ⟨0, 152232⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨15108, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27984, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [6, 13], [7, 14]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩, ⟨98, 0⟩, ⟨0, 2205⟩], ⟨0, 1328352⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 98⟩, ⟨2205, 0⟩], ⟨1328352, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨0, 765⟩, ⟨0, 705⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 1272096⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨3516, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨32, 0⟩, ⟨0, 720⟩], ⟨0, 451008⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 44928⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 765⟩, ⟨0, 705⟩, ⟨34, 0⟩, ⟨0, 765⟩], ⟨0, 1299456⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨28188, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27072, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨90, 0⟩], ⟨1692, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52860⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [10, 11, 11, 11, 11, 11, 11, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16], [14, 14, 15, 15, 16, 16, 16], [8, 17, 17, 16, 16, 16], [17, 17, 16, 16, 16], [18, 16, 16, 16], [16, 16, 16], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0554 w150MassD6Chunk0554_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0555 w150MassD6Chunk0555_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0556 w150MassD6Chunk0556_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0557 w150MassD6Chunk0557_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159663043630321561200911369919406103520624354091073536⟩

theorem w150D6Packet0330_misc : w150D6Packet0330Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0330_vertices01 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0330_vertices02 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0330_vertices03 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0330_vertices04 : sliceAll w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0330_vertices_all : sliceLedger w150D6Packet0330Packet.geometry.vertices (fastVertexTest w150D6Packet0330Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_vertices01, w150D6Packet0330_vertices02, w150D6Packet0330_vertices03, w150D6Packet0330_vertices04] <;> decide

theorem w150D6Packet0330_vertices_all_standard : sliceLedger w150D6Packet0330Packet.geometry.vertices (w150D6Packet0330Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0330_vertices_all

theorem w150D6Packet0330_planes01 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes02 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes03 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes04 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes05 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes06 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes07 : sliceAll w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0330_planes_all : sliceLedger w150D6Packet0330Packet.geometry.planes (fun G => G.check w150D6Packet0330Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_planes01, w150D6Packet0330_planes02, w150D6Packet0330_planes03, w150D6Packet0330_planes04, w150D6Packet0330_planes05, w150D6Packet0330_planes06, w150D6Packet0330_planes07] <;> decide

theorem w150D6Packet0330_pairs01 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0330_pairs02 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0330_pairs03 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0330_pairs04 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0330_pairs05 : sliceAll (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0330_pairs_all : sliceLedger (List.range w150D6Packet0330Packet.geometry.faces.length) w150D6Packet0330Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_pairs01, w150D6Packet0330_pairs02, w150D6Packet0330_pairs03, w150D6Packet0330_pairs04, w150D6Packet0330_pairs05] <;> decide

theorem w150D6Packet0330_volumes01 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes02 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes03 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes04 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes05 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes06 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes07 : sliceAll (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0330_volumes_all : sliceLedger (List.finRange w150D6Packet0330Packet.masses.length) (w150D6Packet0330Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0330_volumes01, w150D6Packet0330_volumes02, w150D6Packet0330_volumes03, w150D6Packet0330_volumes04, w150D6Packet0330_volumes05, w150D6Packet0330_volumes06, w150D6Packet0330_volumes07] <;> decide

def w150D6Packet0330 : List (ChamberPacket 5) := [w150D6Packet0330Packet]

theorem w150D6Packet0330_checked : w150D6Packet0330.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0330_misc w150D6Packet0330_vertices_all_standard w150D6Packet0330_planes_all w150D6Packet0330_pairs_all w150D6Packet0330_volumes_all, rfl⟩

theorem w150D6Packet0330_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0330) 32651735040000000000000 303139584000 = true := by decide +kernel


end Goldbach.DS7.Finite
