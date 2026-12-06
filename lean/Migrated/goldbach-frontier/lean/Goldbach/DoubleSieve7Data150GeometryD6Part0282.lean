import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part078
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0282Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7731, 8385, 9072, 9144, 10656, 12612], 16⟩, [⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![468, 546, 570, 570, 660, 786], 1⟩, ⟨![462, 552, 564, 564, 672, 786], 1⟩, ⟨![507, 507, 564, 564, 672, 786], 1⟩, ⟨![504, 504, 564, 564, 672, 792], 1⟩, ⟨![507, 507, 558, 570, 672, 786], 1⟩, ⟨![456, 552, 564, 564, 672, 792], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![501, 501, 570, 570, 660, 798], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 570, 570, 660, 786], 1⟩, ⟨![456, 546, 570, 570, 672, 786], 1⟩, ⟨![501, 501, 570, 570, 672, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 4], ![0, 1, 8, 11, 7, 5], ![0, 1, 8, 11, 9, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 4, 5], ![0, 1, 12, 9, 10, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 12, 3, 4, 5], ![0, 15, 12, 9, 4, 5], ![0, 15, 12, 9, 10, 4]], [
      ⟨⟨![⟨0, 32⟩, ⟨0, 28⟩, ⟨0, 45⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 85584⟩⟩, [0, 13], [1, 2, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0, 1, 2, 9, 17], [3, 4, 5, 6, 7, 8, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [0, 1, 2, 12, 13, 14, 15], [9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4464, 0⟩⟩, [1, 3, 14], [2, 4, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15024⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨22, 0⟩, ⟨39, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64272, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 32⟩], ⟨0, 30048⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨20148, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 13044⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [10, 18], [11, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 38424⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [11, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 3, 3, 3, 3, 4, 4, 4, 4], [12, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 2, 2, 2, 2], [0, 0, 2, 2, 2, 2], [5, 2, 2, 2, 2], [2, 2, 2, 2], [14, 14, 14], [1, 1], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0465 w150MassD6Chunk0465_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0466 w150MassD6Chunk0466_checked ⟨12, by decide⟩],
    161390602950985728260060282036149901347744549230967744877622790237389068822473090899079018007390482215214722685807362048⟩

theorem w150D6Packet0282_misc : w150D6Packet0282Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0282_vertices01 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0282_vertices02 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0282_vertices03 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0282_vertices04 : sliceAll w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0282_vertices_all : sliceLedger w150D6Packet0282Packet.geometry.vertices (fastVertexTest w150D6Packet0282Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_vertices01, w150D6Packet0282_vertices02, w150D6Packet0282_vertices03, w150D6Packet0282_vertices04] <;> decide

theorem w150D6Packet0282_vertices_all_standard : sliceLedger w150D6Packet0282Packet.geometry.vertices (w150D6Packet0282Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0282_vertices_all

theorem w150D6Packet0282_planes01 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0282_planes02 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0282_planes03 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0282_planes04 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0282_planes05 : sliceAll w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0282_planes_all : sliceLedger w150D6Packet0282Packet.geometry.planes (fun G => G.check w150D6Packet0282Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_planes01, w150D6Packet0282_planes02, w150D6Packet0282_planes03, w150D6Packet0282_planes04, w150D6Packet0282_planes05] <;> decide

theorem w150D6Packet0282_pairs01 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0282_pairs02 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0282_pairs03 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0282_pairs04 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0282_pairs05 : sliceAll (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0282_pairs_all : sliceLedger (List.range w150D6Packet0282Packet.geometry.faces.length) w150D6Packet0282Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_pairs01, w150D6Packet0282_pairs02, w150D6Packet0282_pairs03, w150D6Packet0282_pairs04, w150D6Packet0282_pairs05] <;> decide

theorem w150D6Packet0282_volumes01 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes02 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes03 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes04 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes05 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes06 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes07 : sliceAll (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0282_volumes_all : sliceLedger (List.finRange w150D6Packet0282Packet.masses.length) (w150D6Packet0282Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0282_volumes01, w150D6Packet0282_volumes02, w150D6Packet0282_volumes03, w150D6Packet0282_volumes04, w150D6Packet0282_volumes05, w150D6Packet0282_volumes06, w150D6Packet0282_volumes07] <;> decide

def w150D6Packet0282 : List (ChamberPacket 5) := [w150D6Packet0282Packet]

theorem w150D6Packet0282_checked : w150D6Packet0282.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0282_misc w150D6Packet0282_vertices_all_standard w150D6Packet0282_planes_all w150D6Packet0282_pairs_all w150D6Packet0282_volumes_all, rfl⟩

theorem w150D6Packet0282_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0282) 32651735040000000000000 6970406400 = true := by decide +kernel


end Goldbach.DS7.Finite
