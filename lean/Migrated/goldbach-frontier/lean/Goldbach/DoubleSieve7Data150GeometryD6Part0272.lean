import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part074
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0272Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8937, 8993, 9021, 9077, 10656, 10916], 16⟩, [⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 564, 564, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![562, 562, 564, 564, 672, 676], 1⟩, ⟨![562, 562, 562, 566, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![563, 563, 563, 563, 672, 676], 1⟩, ⟨![558, 558, 558, 558, 672, 696], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 8, 9, 10, 3], ![0, 1, 11, 2, 3, 5], ![0, 1, 11, 2, 7, 5], ![0, 1, 11, 9, 3, 5], ![0, 1, 11, 9, 10, 3], ![0, 1, 11, 12, 2, 3], ![0, 1, 11, 12, 10, 3], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 3, 5], ![0, 15, 8, 9, 10, 3]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1, 14], [2, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 17], [4, 5, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [4, 8, 18], [5, 9, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩], ⟨9432, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 6036⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [0, 1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [8, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [1, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 11, 12, 12, 12, 12], [13, 13, 12, 12, 12, 12], [5, 12, 12, 12, 12], [12, 12, 12, 12], [14, 14, 14], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0441 w150MassD6Chunk0441_checked ⟨60, by decide⟩],
    161390602950985728260060282036149901347981691428838678304767184013962132760064515917610190596436973313148418983100153856⟩

theorem w150D6Packet0272_misc : w150D6Packet0272Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0272_vertices01 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0272_vertices02 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0272_vertices03 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0272_vertices04 : sliceAll w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0272_vertices_all : sliceLedger w150D6Packet0272Packet.geometry.vertices (fastVertexTest w150D6Packet0272Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_vertices01, w150D6Packet0272_vertices02, w150D6Packet0272_vertices03, w150D6Packet0272_vertices04] <;> decide

theorem w150D6Packet0272_vertices_all_standard : sliceLedger w150D6Packet0272Packet.geometry.vertices (w150D6Packet0272Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0272_vertices_all

theorem w150D6Packet0272_planes01 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0272_planes02 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0272_planes03 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0272_planes04 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0272_planes05 : sliceAll w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0272_planes_all : sliceLedger w150D6Packet0272Packet.geometry.planes (fun G => G.check w150D6Packet0272Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_planes01, w150D6Packet0272_planes02, w150D6Packet0272_planes03, w150D6Packet0272_planes04, w150D6Packet0272_planes05] <;> decide

theorem w150D6Packet0272_pairs01 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0272_pairs02 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0272_pairs03 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0272_pairs04 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0272_pairs05 : sliceAll (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0272_pairs_all : sliceLedger (List.range w150D6Packet0272Packet.geometry.faces.length) w150D6Packet0272Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_pairs01, w150D6Packet0272_pairs02, w150D6Packet0272_pairs03, w150D6Packet0272_pairs04, w150D6Packet0272_pairs05] <;> decide

theorem w150D6Packet0272_volumes01 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes02 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes03 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes04 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes05 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes06 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes07 : sliceAll (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0272_volumes_all : sliceLedger (List.finRange w150D6Packet0272Packet.masses.length) (w150D6Packet0272Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0272_volumes01, w150D6Packet0272_volumes02, w150D6Packet0272_volumes03, w150D6Packet0272_volumes04, w150D6Packet0272_volumes05, w150D6Packet0272_volumes06, w150D6Packet0272_volumes07] <;> decide

def w150D6Packet0272 : List (ChamberPacket 5) := [w150D6Packet0272Packet]

theorem w150D6Packet0272_checked : w150D6Packet0272.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0272_misc w150D6Packet0272_vertices_all_standard w150D6Packet0272_planes_all w150D6Packet0272_pairs_all w150D6Packet0272_volumes_all, rfl⟩

theorem w150D6Packet0272_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0272) 32651735040000000000000 808876800 = true := by decide +kernel


end Goldbach.DS7.Finite
