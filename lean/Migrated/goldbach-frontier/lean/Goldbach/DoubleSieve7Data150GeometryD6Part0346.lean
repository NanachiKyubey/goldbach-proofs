import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part103
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0346Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8104, 8264, 9784, 9816, 10784, 10848], 16⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 3, 10, 11, 12], ![0, 9, 3, 4, 12, 5], ![0, 9, 3, 4, 10, 12], ![0, 9, 3, 11, 13, 14], ![0, 9, 3, 11, 14, 12], ![0, 9, 3, 14, 12, 5], ![0, 9, 3, 14, 7, 5], ![0, 9, 3, 6, 13, 14], ![0, 9, 3, 6, 14, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 7], ![0, 9, 2, 3, 7, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 6, 13, 14], ![0, 15, 9, 6, 14, 7]], [
      ⟨⟨![⟨12, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩], ⟨34428, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩], ⟨43188, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨32700, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 34428⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [4, 7, 8, 11, 18], [5, 6, 9, 10, 12, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩], ⟨140636, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 4⟩, ⟨0, 49⟩], ⟨19704, 0⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨86832, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨49, 0⟩], ⟨0, 19704⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 94⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 140636⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨24640, 0⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2468⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩], ⟨29576, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨93, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩], ⟨138168, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 49⟩, ⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 138168⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [10, 5, 5, 11, 11, 12, 12, 12, 8, 8, 8, 8], [5, 5, 11, 11, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 12, 12, 12, 8, 8, 8, 8], [14, 14, 12, 12, 12, 8, 8, 8, 8], [5, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [16, 8, 8, 8, 8], [8, 8, 8, 8], [2, 2, 2], [17, 17], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0614 w150MassD6Chunk0614_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0615 w150MassD6Chunk0615_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987349393736894544833633248654793403630116286549196800⟩

theorem w150D6Packet0346_misc : w150D6Packet0346Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0346_vertices01 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0346_vertices02 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0346_vertices03 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0346_vertices04 : sliceAll w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0346_vertices_all : sliceLedger w150D6Packet0346Packet.geometry.vertices (fastVertexTest w150D6Packet0346Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_vertices01, w150D6Packet0346_vertices02, w150D6Packet0346_vertices03, w150D6Packet0346_vertices04] <;> decide

theorem w150D6Packet0346_vertices_all_standard : sliceLedger w150D6Packet0346Packet.geometry.vertices (w150D6Packet0346Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0346_vertices_all

theorem w150D6Packet0346_planes01 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes02 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes03 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes04 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes05 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes06 : sliceAll w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0346_planes_all : sliceLedger w150D6Packet0346Packet.geometry.planes (fun G => G.check w150D6Packet0346Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_planes01, w150D6Packet0346_planes02, w150D6Packet0346_planes03, w150D6Packet0346_planes04, w150D6Packet0346_planes05, w150D6Packet0346_planes06] <;> decide

theorem w150D6Packet0346_pairs01 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0346_pairs02 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0346_pairs03 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0346_pairs04 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0346_pairs05 : sliceAll (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0346_pairs_all : sliceLedger (List.range w150D6Packet0346Packet.geometry.faces.length) w150D6Packet0346Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_pairs01, w150D6Packet0346_pairs02, w150D6Packet0346_pairs03, w150D6Packet0346_pairs04, w150D6Packet0346_pairs05] <;> decide

theorem w150D6Packet0346_volumes01 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes02 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes03 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes04 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes05 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes06 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes07 : sliceAll (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0346_volumes_all : sliceLedger (List.finRange w150D6Packet0346Packet.masses.length) (w150D6Packet0346Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0346_volumes01, w150D6Packet0346_volumes02, w150D6Packet0346_volumes03, w150D6Packet0346_volumes04, w150D6Packet0346_volumes05, w150D6Packet0346_volumes06, w150D6Packet0346_volumes07] <;> decide

def w150D6Packet0346 : List (ChamberPacket 5) := [w150D6Packet0346Packet]

theorem w150D6Packet0346_checked : w150D6Packet0346.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0346_misc w150D6Packet0346_vertices_all_standard w150D6Packet0346_planes_all w150D6Packet0346_pairs_all w150D6Packet0346_volumes_all, rfl⟩

theorem w150D6Packet0346_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0346) 32651735040000000000000 1714176000 = true := by decide +kernel


end Goldbach.DS7.Finite
