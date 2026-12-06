import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0099Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10820, 11532, 11580, 11928, 12588, 13552], 20⟩, [⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 566, 621, 621, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩, ⟨![558, 558, 566, 582, 660, 676], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 9, 3, 6, 4, 5], ![0, 9, 3, 6, 7, 5], ![0, 9, 3, 8, 6, 7], ![0, 9, 10, 8, 6, 7], ![0, 9, 10, 11, 6, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 7, 5], ![0, 9, 11, 13, 4, 5], ![0, 9, 11, 13, 14, 5], ![0, 9, 11, 12, 7, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 13, 4, 5], ![0, 15, 9, 13, 14, 5]], [
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57780⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 65⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 78012⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨0, 36180⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 57780⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 41⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨49, 0⟩, ⟨0, 172⟩, ⟨0, 0⟩, ⟨0, 24⟩], ⟨0, 153108⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 123⟩, ⟨0, 115⟩, ⟨0, 172⟩, ⟨0, 164⟩, ⟨0, 188⟩], ⟨0, 448308⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 741⟩, ⟨0, 845⟩, ⟨0, 104⟩, ⟨32, 0⟩, ⟨0, 136⟩], ⟨0, 1014156⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 41⟩, ⟨16, 0⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨51036, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 2⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩, ⟨43, 0⟩], ⟨114036, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨106200, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨2, 0⟩, ⟨0, 39⟩, ⟨6, 0⟩, ⟨0, 2⟩], ⟨0, 40236⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨121, 0⟩, ⟨82, 0⟩, ⟨78, 0⟩, ⟨117, 0⟩, ⟨133, 0⟩], ⟨312672, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨14, 0⟩, ⟨0, 39⟩, ⟨24, 0⟩, ⟨16, 0⟩], ⟨0, 7836⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [12, 18], [13, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 51036⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨119, 0⟩, ⟨78, 0⟩, ⟨78, 0⟩, ⟨111, 0⟩, ⟨127, 0⟩], ⟨301872, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 9, 9, 9, 9], [13, 14, 14, 15, 15, 9, 9, 9, 9], [14, 14, 15, 15, 9, 9, 9, 9], [16, 17, 17, 9, 9, 9, 9], [17, 17, 9, 9, 9, 9], [18, 9, 9, 9, 9], [9, 9, 9, 9], [19, 19, 19], [20, 20], [16], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0142 w150MassD6Chunk0142_checked ⟨20, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147321800710474296791111450354334090772279721984⟩

theorem w150D6Packet0099_misc : w150D6Packet0099Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0099_vertices01 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0099_vertices02 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0099_vertices03 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0099_vertices04 : sliceAll w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0099_vertices_all : sliceLedger w150D6Packet0099Packet.geometry.vertices (fastVertexTest w150D6Packet0099Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_vertices01, w150D6Packet0099_vertices02, w150D6Packet0099_vertices03, w150D6Packet0099_vertices04] <;> decide

theorem w150D6Packet0099_vertices_all_standard : sliceLedger w150D6Packet0099Packet.geometry.vertices (w150D6Packet0099Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0099_vertices_all

theorem w150D6Packet0099_planes01 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes02 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes03 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes04 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes05 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes06 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes07 : sliceAll w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0099_planes_all : sliceLedger w150D6Packet0099Packet.geometry.planes (fun G => G.check w150D6Packet0099Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_planes01, w150D6Packet0099_planes02, w150D6Packet0099_planes03, w150D6Packet0099_planes04, w150D6Packet0099_planes05, w150D6Packet0099_planes06, w150D6Packet0099_planes07] <;> decide

theorem w150D6Packet0099_pairs01 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0099_pairs02 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0099_pairs03 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0099_pairs04 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0099_pairs05 : sliceAll (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0099_pairs_all : sliceLedger (List.range w150D6Packet0099Packet.geometry.faces.length) w150D6Packet0099Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_pairs01, w150D6Packet0099_pairs02, w150D6Packet0099_pairs03, w150D6Packet0099_pairs04, w150D6Packet0099_pairs05] <;> decide

theorem w150D6Packet0099_volumes01 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes02 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes03 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes04 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes05 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes06 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes07 : sliceAll (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0099_volumes_all : sliceLedger (List.finRange w150D6Packet0099Packet.masses.length) (w150D6Packet0099Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0099_volumes01, w150D6Packet0099_volumes02, w150D6Packet0099_volumes03, w150D6Packet0099_volumes04, w150D6Packet0099_volumes05, w150D6Packet0099_volumes06, w150D6Packet0099_volumes07] <;> decide

def w150D6Packet0099 : List (ChamberPacket 5) := [w150D6Packet0099Packet]

theorem w150D6Packet0099_checked : w150D6Packet0099.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0099_misc w150D6Packet0099_vertices_all_standard w150D6Packet0099_planes_all w150D6Packet0099_pairs_all w150D6Packet0099_volumes_all, rfl⟩

theorem w150D6Packet0099_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0099) 32651735040000000000000 4618752000 = true := by decide +kernel


end Goldbach.DS7.Finite
