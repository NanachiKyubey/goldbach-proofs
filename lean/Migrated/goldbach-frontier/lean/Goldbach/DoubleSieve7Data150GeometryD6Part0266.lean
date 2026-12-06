import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part072
import Goldbach.DoubleSieve7Data150MassD6Part073
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0266Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8264, 8296, 9624, 9912, 10656, 10848], 16⟩, [⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 3, 7, 8], ![0, 9, 6, 3, 8, 5], ![0, 9, 10, 3, 7, 8], ![0, 9, 10, 3, 8, 5], ![0, 9, 10, 11, 7, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 12, 8, 5], ![0, 9, 10, 12, 13, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 14, 4, 5], ![0, 9, 10, 14, 13, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 14, 4, 5], ![0, 15, 10, 14, 13, 5]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 79128⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 6744⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 19560⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [2, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨2028, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨65640, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 48396⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩, ⟨0, 26⟩], ⟨28596, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1320⟩⟩, [7, 8, 9, 14, 18], [10, 11, 12, 15, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 48396⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 45756⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 6⟩, ⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 86⟩], ⟨0, 194028⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 65556⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 10092⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7], [9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7], [10, 12, 12, 11, 11, 11, 7, 7, 7, 7], [12, 12, 11, 11, 11, 7, 7, 7, 7], [13, 11, 11, 11, 7, 7, 7, 7], [11, 11, 11, 7, 7, 7, 7], [14, 14, 7, 7, 7, 7], [10, 7, 7, 7, 7], [7, 7, 7, 7], [1, 1, 1], [15, 15], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0431 w150MassD6Chunk0431_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0432 w150MassD6Chunk0432_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0433 w150MassD6Chunk0433_checked ⟨5, by decide⟩],
    161390602950985728260060282036149901347981691429722101837156376178753781509677575614202679568434117461581217219754328064⟩

theorem w150D6Packet0266_misc : w150D6Packet0266Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0266_vertices01 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0266_vertices02 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0266_vertices03 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0266_vertices04 : sliceAll w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0266_vertices_all : sliceLedger w150D6Packet0266Packet.geometry.vertices (fastVertexTest w150D6Packet0266Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_vertices01, w150D6Packet0266_vertices02, w150D6Packet0266_vertices03, w150D6Packet0266_vertices04] <;> decide

theorem w150D6Packet0266_vertices_all_standard : sliceLedger w150D6Packet0266Packet.geometry.vertices (w150D6Packet0266Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0266_vertices_all

theorem w150D6Packet0266_planes01 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0266_planes02 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0266_planes03 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0266_planes04 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0266_planes05 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0266_planes06 : sliceAll w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0266_planes_all : sliceLedger w150D6Packet0266Packet.geometry.planes (fun G => G.check w150D6Packet0266Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_planes01, w150D6Packet0266_planes02, w150D6Packet0266_planes03, w150D6Packet0266_planes04, w150D6Packet0266_planes05, w150D6Packet0266_planes06] <;> decide

theorem w150D6Packet0266_pairs01 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0266_pairs02 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0266_pairs03 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0266_pairs04 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0266_pairs05 : sliceAll (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0266_pairs_all : sliceLedger (List.range w150D6Packet0266Packet.geometry.faces.length) w150D6Packet0266Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_pairs01, w150D6Packet0266_pairs02, w150D6Packet0266_pairs03, w150D6Packet0266_pairs04, w150D6Packet0266_pairs05] <;> decide

theorem w150D6Packet0266_volumes01 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes02 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes03 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes04 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes05 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes06 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes07 : sliceAll (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0266_volumes_all : sliceLedger (List.finRange w150D6Packet0266Packet.masses.length) (w150D6Packet0266Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0266_volumes01, w150D6Packet0266_volumes02, w150D6Packet0266_volumes03, w150D6Packet0266_volumes04, w150D6Packet0266_volumes05, w150D6Packet0266_volumes06, w150D6Packet0266_volumes07] <;> decide

def w150D6Packet0266 : List (ChamberPacket 5) := [w150D6Packet0266Packet]

theorem w150D6Packet0266_checked : w150D6Packet0266.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0266_misc w150D6Packet0266_vertices_all_standard w150D6Packet0266_planes_all w150D6Packet0266_pairs_all w150D6Packet0266_volumes_all, rfl⟩

theorem w150D6Packet0266_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0266) 32651735040000000000000 4478976000 = true := by decide +kernel


end Goldbach.DS7.Finite
