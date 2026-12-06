import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part085
import Goldbach.DoubleSieve7Data150MassD6Part086
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0309Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8170, 8258, 9758, 9846, 10768, 10800], 16⟩, [⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 5, 7], ![0, 8, 6, 9, 10, 11], ![0, 8, 6, 5, 7, 11], ![0, 8, 6, 5, 10, 11], ![0, 8, 12, 9, 10, 11], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 10], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 6, 5, 10], ![0, 13, 14, 6, 9, 10], ![0, 13, 6, 9, 10, 11], ![0, 13, 6, 5, 7, 11], ![0, 13, 6, 5, 10, 11], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 8, 9, 10, 17], [1, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [0, 1, 8, 9, 10, 11, 12, 13, 17, 18], [2, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨44, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨79884, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 88⟩, ⟨2, 0⟩], ⟨0, 45468⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 86⟩, ⟨0, 129⟩, ⟨4, 0⟩, ⟨0, 86⟩], ⟨0, 200148⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨88, 0⟩, ⟨88, 0⟩], ⟨105948, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨83640, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31104⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 91⟩], ⟨0, 162684⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨16, 0⟩, ⟨31, 0⟩], ⟨37944, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨0, 7⟩], ⟨3852, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 21⟩], ⟨0, 62064⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨2, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨28584, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨87, 0⟩], ⟨154368, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [0, 12, 12, 1, 1, 1, 11, 11, 11], [12, 12, 1, 1, 1, 11, 11, 11], [13, 1, 1, 1, 11, 11, 11], [1, 1, 1, 11, 11, 11], [14, 14, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0509 w150MassD6Chunk0509_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0510 w150MassD6Chunk0510_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0511 w150MassD6Chunk0511_checked ⟨3, by decide⟩],
    161390602950985728260060282036118072661325749482140204509729926399582937987307163063829933406291391474064899643828862976⟩

theorem w150D6Packet0309_misc : w150D6Packet0309Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0309_vertices01 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0309_vertices02 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0309_vertices03 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0309_vertices04 : sliceAll w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0309_vertices_all : sliceLedger w150D6Packet0309Packet.geometry.vertices (fastVertexTest w150D6Packet0309Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_vertices01, w150D6Packet0309_vertices02, w150D6Packet0309_vertices03, w150D6Packet0309_vertices04] <;> decide

theorem w150D6Packet0309_vertices_all_standard : sliceLedger w150D6Packet0309Packet.geometry.vertices (w150D6Packet0309Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0309_vertices_all

theorem w150D6Packet0309_planes01 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0309_planes02 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0309_planes03 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0309_planes04 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0309_planes05 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0309_planes06 : sliceAll w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0309_planes_all : sliceLedger w150D6Packet0309Packet.geometry.planes (fun G => G.check w150D6Packet0309Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_planes01, w150D6Packet0309_planes02, w150D6Packet0309_planes03, w150D6Packet0309_planes04, w150D6Packet0309_planes05, w150D6Packet0309_planes06] <;> decide

theorem w150D6Packet0309_pairs01 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0309_pairs02 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0309_pairs03 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0309_pairs04 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0309_pairs05 : sliceAll (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0309_pairs_all : sliceLedger (List.range w150D6Packet0309Packet.geometry.faces.length) w150D6Packet0309Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_pairs01, w150D6Packet0309_pairs02, w150D6Packet0309_pairs03, w150D6Packet0309_pairs04, w150D6Packet0309_pairs05] <;> decide

theorem w150D6Packet0309_volumes01 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes02 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes03 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes04 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes05 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes06 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes07 : sliceAll (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0309_volumes_all : sliceLedger (List.finRange w150D6Packet0309Packet.masses.length) (w150D6Packet0309Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0309_volumes01, w150D6Packet0309_volumes02, w150D6Packet0309_volumes03, w150D6Packet0309_volumes04, w150D6Packet0309_volumes05, w150D6Packet0309_volumes06, w150D6Packet0309_volumes07] <;> decide

def w150D6Packet0309 : List (ChamberPacket 5) := [w150D6Packet0309Packet]

theorem w150D6Packet0309_checked : w150D6Packet0309.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0309_misc w150D6Packet0309_vertices_all_standard w150D6Packet0309_planes_all w150D6Packet0309_pairs_all w150D6Packet0309_volumes_all, rfl⟩

theorem w150D6Packet0309_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0309) 32651735040000000000000 462412800 = true := by decide +kernel


end Goldbach.DS7.Finite
