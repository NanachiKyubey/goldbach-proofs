import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0514Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7380, 7460, 10508, 10612, 10776, 10864], 16⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 5], ![0, 7, 2, 3, 4, 5], ![0, 7, 8, 2, 4, 5], ![0, 7, 8, 4, 5, 9], ![0, 7, 8, 4, 10, 9], ![0, 11, 1, 6, 2, 3], ![0, 11, 12, 6, 2, 3], ![0, 11, 12, 7, 2, 3], ![0, 11, 12, 7, 8, 2], ![0, 11, 12, 13, 6, 2], ![0, 11, 12, 13, 8, 2], ![0, 11, 14, 12, 7, 3], ![0, 12, 6, 2, 3, 5], ![0, 12, 13, 6, 2, 5], ![0, 12, 13, 8, 2, 5], ![0, 12, 13, 8, 5, 9], ![0, 12, 13, 15, 5, 9], ![0, 12, 7, 2, 3, 5], ![0, 12, 7, 8, 2, 5], ![0, 12, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3812⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1124, 0⟩⟩, [0, 1, 13], [2, 3, 4, 5, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3152⟩⟩, [0, 1], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 6], [7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1132, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [2, 3, 4, 5], [13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [6], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4080, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18, 19, 20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 8724⟩⟩, [7, 8, 13, 18], [9, 10, 11, 14, 15, 16, 17, 19, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4692, 0⟩⟩, [7, 8, 9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2436⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 6⟩], ⟨0, 5352⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨48, 0⟩⟩, [14, 15, 19], [16, 17, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩], ⟨15468, 0⟩⟩, [14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨3, 0⟩], ⟨10848, 0⟩⟩, [15, 16], [17]⟩]⟩,
    [[0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [8, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 3, 3, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 12, 12, 13, 10, 10, 10, 10, 10, 10, 10, 10], [12, 14, 14, 13, 10, 10, 10, 10, 10, 10, 10, 10], [14, 14, 13, 10, 10, 10, 10, 10, 10, 10, 10], [15, 13, 10, 10, 10, 10, 10, 10, 10, 10], [13, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [12, 12, 12, 12, 1, 1, 1], [16, 16, 17, 18, 18, 18], [17, 19, 18, 18, 18], [19, 18, 18, 18], [18, 18, 18], [12, 12], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0891 w150MassD6Chunk0891_checked ⟨16, by decide⟩],
    161390602950985728260058146049082151750769070062917987821160376940464995663970222165031647436259992569418464502736748544⟩

theorem w150D6Packet0514_misc : w150D6Packet0514Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0514_vertices01 : sliceAll w150D6Packet0514Packet.geometry.vertices (fastVertexTest w150D6Packet0514Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0514_vertices02 : sliceAll w150D6Packet0514Packet.geometry.vertices (fastVertexTest w150D6Packet0514Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0514_vertices03 : sliceAll w150D6Packet0514Packet.geometry.vertices (fastVertexTest w150D6Packet0514Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0514_vertices04 : sliceAll w150D6Packet0514Packet.geometry.vertices (fastVertexTest w150D6Packet0514Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0514_vertices_all : sliceLedger w150D6Packet0514Packet.geometry.vertices (fastVertexTest w150D6Packet0514Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0514_vertices01, w150D6Packet0514_vertices02, w150D6Packet0514_vertices03, w150D6Packet0514_vertices04] <;> decide

theorem w150D6Packet0514_vertices_all_standard : sliceLedger w150D6Packet0514Packet.geometry.vertices (w150D6Packet0514Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0514_vertices_all

theorem w150D6Packet0514_planes01 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes02 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes03 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes04 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes05 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes06 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0514_planes07 : sliceAll w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0514_planes_all : sliceLedger w150D6Packet0514Packet.geometry.planes (fun G => G.check w150D6Packet0514Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0514_planes01, w150D6Packet0514_planes02, w150D6Packet0514_planes03, w150D6Packet0514_planes04, w150D6Packet0514_planes05, w150D6Packet0514_planes06, w150D6Packet0514_planes07] <;> decide

theorem w150D6Packet0514_pairs01 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs02 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs03 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs04 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs05 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs06 : sliceAll (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 20 1 = true := by
  decide +kernel

theorem w150D6Packet0514_pairs_all : sliceLedger (List.range w150D6Packet0514Packet.geometry.faces.length) w150D6Packet0514Packet.pairTests 0 [4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0514_pairs01, w150D6Packet0514_pairs02, w150D6Packet0514_pairs03, w150D6Packet0514_pairs04, w150D6Packet0514_pairs05, w150D6Packet0514_pairs06] <;> decide

theorem w150D6Packet0514_volumes01 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes02 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes03 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes04 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes05 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes06 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes07 : sliceAll (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0514_volumes_all : sliceLedger (List.finRange w150D6Packet0514Packet.masses.length) (w150D6Packet0514Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0514_volumes01, w150D6Packet0514_volumes02, w150D6Packet0514_volumes03, w150D6Packet0514_volumes04, w150D6Packet0514_volumes05, w150D6Packet0514_volumes06, w150D6Packet0514_volumes07] <;> decide

def w150D6Packet0514 : List (ChamberPacket 5) := [w150D6Packet0514Packet]

theorem w150D6Packet0514_checked : w150D6Packet0514.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0514_misc w150D6Packet0514_vertices_all_standard w150D6Packet0514_planes_all w150D6Packet0514_pairs_all w150D6Packet0514_volumes_all, rfl⟩

theorem w150D6Packet0514_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0514) 32651735040000000000000 165888000 = true := by decide +kernel


end Goldbach.DS7.Finite
