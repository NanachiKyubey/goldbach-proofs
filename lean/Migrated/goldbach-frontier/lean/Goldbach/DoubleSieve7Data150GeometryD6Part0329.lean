import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part092
import Goldbach.DoubleSieve7Data150MassD6Part093
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0329Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9500, 11114, 11874, 12254, 13480, 13778], 20⟩, [⟨![1368, 1792, 1792, 1792, 2028, 2028], 3⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 562, 676, 782], 1⟩, ⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![456, 566, 566, 660, 676, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![550, 566, 566, 566, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 3], ![0, 9, 10, 11, 3, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 4, 6, 5], ![0, 13, 2, 4, 7, 6], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 12, 3], ![0, 13, 10, 11, 3, 4], ![0, 13, 14, 15, 2, 3], ![0, 13, 14, 15, 12, 3], ![0, 13, 14, 2, 3, 4], ![0, 13, 14, 2, 4, 7], ![0, 13, 14, 11, 12, 3], ![0, 13, 14, 11, 3, 4]], [
      ⟨⟨![⟨0, 106⟩, ⟨0, 147⟩, ⟨0, 147⟩, ⟨0, 0⟩, ⟨2450, 0⟩], ⟨1432248, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 53⟩, ⟨1225, 0⟩], ⟨716124, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 50⟩], ⟨0, 30216⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 147⟩, ⟨0, 41⟩, ⟨0, 106⟩, ⟨2450, 0⟩], ⟨1432248, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨26, 0⟩, ⟨24, 0⟩], ⟨71088, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨47, 0⟩], ⟨34932, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩], ⟨71088, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 35544⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 78852⟩⟩, [8, 16], [9, 10, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [8, 9, 10, 14, 16, 17], [11, 12, 13, 15, 18, 19]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨143748, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨48, 0⟩], ⟨32448, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨47, 0⟩], ⟨34932, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 47⟩], ⟨0, 143748⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 47⟩], ⟨0, 34932⟩⟩, [14, 15], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11], [7, 7, 13, 13, 13, 13, 13, 13], [8, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13], [10, 14, 14, 15, 15], [14, 14, 15, 15], [9, 10, 10], [10, 10], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0550 w150MassD6Chunk0550_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0551 w150MassD6Chunk0551_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0552 w150MassD6Chunk0552_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0553 w150MassD6Chunk0553_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660851465084627608299104520761159660120627046899395074962588426297182253175816585216⟩

theorem w150D6Packet0329_misc : w150D6Packet0329Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0329_vertices01 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0329_vertices02 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0329_vertices03 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0329_vertices04 : sliceAll w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0329_vertices_all : sliceLedger w150D6Packet0329Packet.geometry.vertices (fastVertexTest w150D6Packet0329Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_vertices01, w150D6Packet0329_vertices02, w150D6Packet0329_vertices03, w150D6Packet0329_vertices04] <;> decide

theorem w150D6Packet0329_vertices_all_standard : sliceLedger w150D6Packet0329Packet.geometry.vertices (w150D6Packet0329Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0329_vertices_all

theorem w150D6Packet0329_planes01 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0329_planes02 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0329_planes03 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0329_planes04 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0329_planes05 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0329_planes06 : sliceAll w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0329_planes_all : sliceLedger w150D6Packet0329Packet.geometry.planes (fun G => G.check w150D6Packet0329Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_planes01, w150D6Packet0329_planes02, w150D6Packet0329_planes03, w150D6Packet0329_planes04, w150D6Packet0329_planes05, w150D6Packet0329_planes06] <;> decide

theorem w150D6Packet0329_pairs01 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0329_pairs02 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0329_pairs03 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0329_pairs04 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0329_pairs05 : sliceAll (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0329_pairs_all : sliceLedger (List.range w150D6Packet0329Packet.geometry.faces.length) w150D6Packet0329Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_pairs01, w150D6Packet0329_pairs02, w150D6Packet0329_pairs03, w150D6Packet0329_pairs04, w150D6Packet0329_pairs05] <;> decide

theorem w150D6Packet0329_volumes01 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes02 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes03 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes04 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes05 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes06 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes07 : sliceAll (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0329_volumes_all : sliceLedger (List.finRange w150D6Packet0329Packet.masses.length) (w150D6Packet0329Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0329_volumes01, w150D6Packet0329_volumes02, w150D6Packet0329_volumes03, w150D6Packet0329_volumes04, w150D6Packet0329_volumes05, w150D6Packet0329_volumes06, w150D6Packet0329_volumes07] <;> decide

def w150D6Packet0329 : List (ChamberPacket 5) := [w150D6Packet0329Packet]

theorem w150D6Packet0329_checked : w150D6Packet0329.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0329_misc w150D6Packet0329_vertices_all_standard w150D6Packet0329_planes_all w150D6Packet0329_pairs_all w150D6Packet0329_volumes_all, rfl⟩

theorem w150D6Packet0329_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0329) 32651735040000000000000 695995795200 = true := by decide +kernel


end Goldbach.DS7.Finite
