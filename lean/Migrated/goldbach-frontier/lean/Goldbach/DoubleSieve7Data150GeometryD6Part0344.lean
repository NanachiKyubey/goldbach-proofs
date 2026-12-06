import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part102
import Goldbach.DoubleSieve7Data150MassD6Part103
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0344Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8092, 8172, 9724, 9804, 10784, 11024], 16⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 4, 5], ![0, 1, 8, 11, 10, 4], ![0, 1, 12, 2, 3, 4], ![0, 1, 12, 9, 3, 4], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 12, 9, 10], ![0, 13, 1, 12, 9, 10], ![0, 13, 1, 8, 9, 10], ![0, 13, 1, 8, 11, 10], ![0, 15, 1, 7, 6, 5], ![0, 15, 1, 8, 6, 5], ![0, 15, 1, 8, 11, 5], ![0, 15, 13, 1, 8, 11]], [
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨98, 0⟩], ⟨123180, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨98, 0⟩], ⟨68496, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1, 2, 16], [3, 4, 5, 6, 7, 8, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩], ⟨120492, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 109776⟩⟩, [3, 4, 17], [7, 8, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47340⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 888⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨52104, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨16392, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [16, 17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [7, 9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 5, 5, 5, 5], [12, 12, 4, 4, 4, 4, 5, 5, 5, 5], [10, 4, 4, 4, 4, 5, 5, 5, 5], [4, 4, 4, 4, 5, 5, 5, 5], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [2, 2, 17], [8, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0612 w150MassD6Chunk0612_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0613 w150MassD6Chunk0613_checked ⟨7, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069694715909209762753921453729383332562456541134848⟩

theorem w150D6Packet0344_misc : w150D6Packet0344Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0344_vertices01 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0344_vertices02 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0344_vertices03 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0344_vertices04 : sliceAll w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0344_vertices_all : sliceLedger w150D6Packet0344Packet.geometry.vertices (fastVertexTest w150D6Packet0344Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_vertices01, w150D6Packet0344_vertices02, w150D6Packet0344_vertices03, w150D6Packet0344_vertices04] <;> decide

theorem w150D6Packet0344_vertices_all_standard : sliceLedger w150D6Packet0344Packet.geometry.vertices (w150D6Packet0344Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0344_vertices_all

theorem w150D6Packet0344_planes01 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes02 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes03 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes04 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes05 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes06 : sliceAll w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0344_planes_all : sliceLedger w150D6Packet0344Packet.geometry.planes (fun G => G.check w150D6Packet0344Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_planes01, w150D6Packet0344_planes02, w150D6Packet0344_planes03, w150D6Packet0344_planes04, w150D6Packet0344_planes05, w150D6Packet0344_planes06] <;> decide

theorem w150D6Packet0344_pairs01 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0344_pairs02 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0344_pairs03 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0344_pairs04 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0344_pairs05 : sliceAll (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0344_pairs_all : sliceLedger (List.range w150D6Packet0344Packet.geometry.faces.length) w150D6Packet0344Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_pairs01, w150D6Packet0344_pairs02, w150D6Packet0344_pairs03, w150D6Packet0344_pairs04, w150D6Packet0344_pairs05] <;> decide

theorem w150D6Packet0344_volumes01 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes02 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes03 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes04 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes05 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes06 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes07 : sliceAll (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0344_volumes_all : sliceLedger (List.finRange w150D6Packet0344Packet.masses.length) (w150D6Packet0344Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0344_volumes01, w150D6Packet0344_volumes02, w150D6Packet0344_volumes03, w150D6Packet0344_volumes04, w150D6Packet0344_volumes05, w150D6Packet0344_volumes06, w150D6Packet0344_volumes07] <;> decide

def w150D6Packet0344 : List (ChamberPacket 5) := [w150D6Packet0344Packet]

theorem w150D6Packet0344_checked : w150D6Packet0344.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0344_misc w150D6Packet0344_vertices_all_standard w150D6Packet0344_planes_all w150D6Packet0344_pairs_all w150D6Packet0344_volumes_all, rfl⟩

theorem w150D6Packet0344_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0344) 32651735040000000000000 3527193600 = true := by decide +kernel


end Goldbach.DS7.Finite
