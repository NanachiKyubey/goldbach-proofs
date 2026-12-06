import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0269Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8880, 9008, 9040, 9168, 10656, 10848], 16⟩, [⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4692⟩⟩, [0, 4, 5, 6, 7], [1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 2712⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 4032⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [2, 9, 11, 13, 14], [3, 10, 12, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [5, 17], [6, 7, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [6, 13, 18], [7, 14, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨6060, 0⟩⟩, [11, 12, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4740, 0⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [3, 3, 8, 8, 8, 8, 8, 8, 9, 9, 9], [4, 8, 8, 8, 8, 8, 8, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9], [4, 10, 10, 11, 11, 12, 12, 12], [10, 10, 11, 11, 12, 12, 12], [7, 4, 4, 12, 12, 12], [4, 4, 12, 12, 12], [10, 12, 12, 12], [12, 12, 12], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0440 w150MassD6Chunk0440_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760019740202641917402069125938716486500211490816⟩

theorem w150D6Packet0269_misc : w150D6Packet0269Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0269_vertices01 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0269_vertices02 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0269_vertices03 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0269_vertices04 : sliceAll w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0269_vertices_all : sliceLedger w150D6Packet0269Packet.geometry.vertices (fastVertexTest w150D6Packet0269Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_vertices01, w150D6Packet0269_vertices02, w150D6Packet0269_vertices03, w150D6Packet0269_vertices04] <;> decide

theorem w150D6Packet0269_vertices_all_standard : sliceLedger w150D6Packet0269Packet.geometry.vertices (w150D6Packet0269Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0269_vertices_all

theorem w150D6Packet0269_planes01 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0269_planes02 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0269_planes03 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0269_planes04 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0269_planes05 : sliceAll w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0269_planes_all : sliceLedger w150D6Packet0269Packet.geometry.planes (fun G => G.check w150D6Packet0269Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_planes01, w150D6Packet0269_planes02, w150D6Packet0269_planes03, w150D6Packet0269_planes04, w150D6Packet0269_planes05] <;> decide

theorem w150D6Packet0269_pairs01 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0269_pairs02 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0269_pairs03 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0269_pairs04 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0269_pairs05 : sliceAll (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0269_pairs_all : sliceLedger (List.range w150D6Packet0269Packet.geometry.faces.length) w150D6Packet0269Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_pairs01, w150D6Packet0269_pairs02, w150D6Packet0269_pairs03, w150D6Packet0269_pairs04, w150D6Packet0269_pairs05] <;> decide

theorem w150D6Packet0269_volumes01 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes02 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes03 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes04 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes05 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes06 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes07 : sliceAll (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0269_volumes_all : sliceLedger (List.finRange w150D6Packet0269Packet.masses.length) (w150D6Packet0269Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0269_volumes01, w150D6Packet0269_volumes02, w150D6Packet0269_volumes03, w150D6Packet0269_volumes04, w150D6Packet0269_volumes05, w150D6Packet0269_volumes06, w150D6Packet0269_volumes07] <;> decide

def w150D6Packet0269 : List (ChamberPacket 5) := [w150D6Packet0269Packet]

theorem w150D6Packet0269_checked : w150D6Packet0269.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0269_misc w150D6Packet0269_vertices_all_standard w150D6Packet0269_planes_all w150D6Packet0269_pairs_all w150D6Packet0269_volumes_all, rfl⟩

theorem w150D6Packet0269_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0269) 32651735040000000000000 331776000 = true := by decide +kernel


end Goldbach.DS7.Finite
