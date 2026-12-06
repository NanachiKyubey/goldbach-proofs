import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part123
import Goldbach.DoubleSieve7Data150MassD6Part124
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0420Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7366, 7916, 8872, 9422, 10164, 10260], 15⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![554, 562, 562, 562, 676, 684], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 562, 562, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 8, 3, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 8, 3, 6], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 5, 6], ![0, 10, 2, 5, 6, 7], ![0, 10, 11, 2, 3, 6], ![0, 10, 11, 2, 6, 7], ![0, 10, 11, 12, 2, 7], ![0, 13, 14, 11, 8, 3], ![0, 13, 10, 1, 8, 3], ![0, 13, 10, 1, 3, 4], ![0, 13, 10, 11, 8, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 87336⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨2397, 0⟩, ⟨2209, 0⟩, ⟨0, 204⟩, ⟨2397, 0⟩], ⟨3970152, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨87336, 0⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 144252⟩⟩, [6, 7, 8, 9], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 671⟩, ⟨0, 765⟩, ⟨0, 1632⟩], ⟨0, 2749872⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨52860, 0⟩⟩, [10, 11, 13], [12, 14]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 45⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩], ⟨141612, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [1, 6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [12, 13, 14, 14, 14, 15, 15, 15, 15], [13, 14, 14, 14, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15], [13, 16, 15, 15, 15, 15], [16, 15, 15, 15, 15], [15, 15, 15, 15], [17, 17, 17], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0738 w150MassD6Chunk0738_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0739 w150MassD6Chunk0739_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0740 w150MassD6Chunk0740_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078636014507676659997855097845792592407600363211277299341667658918526976⟩

theorem w150D6Packet0420_misc : w150D6Packet0420Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0420_vertices01 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0420_vertices02 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0420_vertices03 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0420_vertices04 : sliceAll w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0420_vertices_all : sliceLedger w150D6Packet0420Packet.geometry.vertices (fastVertexTest w150D6Packet0420Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_vertices01, w150D6Packet0420_vertices02, w150D6Packet0420_vertices03, w150D6Packet0420_vertices04] <;> decide

theorem w150D6Packet0420_vertices_all_standard : sliceLedger w150D6Packet0420Packet.geometry.vertices (w150D6Packet0420Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0420_vertices_all

theorem w150D6Packet0420_planes01 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes02 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes03 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes04 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes05 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes06 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0420_planes07 : sliceAll w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0420_planes_all : sliceLedger w150D6Packet0420Packet.geometry.planes (fun G => G.check w150D6Packet0420Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_planes01, w150D6Packet0420_planes02, w150D6Packet0420_planes03, w150D6Packet0420_planes04, w150D6Packet0420_planes05, w150D6Packet0420_planes06, w150D6Packet0420_planes07] <;> decide

theorem w150D6Packet0420_pairs01 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0420_pairs02 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0420_pairs03 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0420_pairs04 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0420_pairs05 : sliceAll (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0420_pairs_all : sliceLedger (List.range w150D6Packet0420Packet.geometry.faces.length) w150D6Packet0420Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_pairs01, w150D6Packet0420_pairs02, w150D6Packet0420_pairs03, w150D6Packet0420_pairs04, w150D6Packet0420_pairs05] <;> decide

theorem w150D6Packet0420_volumes01 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes02 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes03 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes04 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes05 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes06 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes07 : sliceAll (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0420_volumes_all : sliceLedger (List.finRange w150D6Packet0420Packet.masses.length) (w150D6Packet0420Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0420_volumes01, w150D6Packet0420_volumes02, w150D6Packet0420_volumes03, w150D6Packet0420_volumes04, w150D6Packet0420_volumes05, w150D6Packet0420_volumes06, w150D6Packet0420_volumes07] <;> decide

def w150D6Packet0420 : List (ChamberPacket 5) := [w150D6Packet0420Packet]

theorem w150D6Packet0420_checked : w150D6Packet0420.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0420_misc w150D6Packet0420_vertices_all_standard w150D6Packet0420_planes_all w150D6Packet0420_pairs_all w150D6Packet0420_volumes_all, rfl⟩

theorem w150D6Packet0420_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0420) 32651735040000000000000 42926284800 = true := by decide +kernel


end Goldbach.DS7.Finite
