import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part061
import Goldbach.DoubleSieve7Data150MassD6Part062
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0247Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7650, 8646, 9354, 9852, 10656, 11442], 16⟩, [⟨![456, 558, 558, 660, 660, 708], 1⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 13, 1, 6, 7, 4], ![0, 13, 1, 6, 3, 4], ![0, 13, 1, 2, 3, 4], ![0, 13, 10, 2, 3, 4], ![0, 13, 10, 11, 3, 4], ![0, 13, 10, 11, 12, 4], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 6, 3, 4], ![0, 13, 14, 11, 3, 4], ![0, 13, 14, 11, 12, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 15, 12, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨11304, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 18], [4, 5, 6, 7, 11, 12, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨9480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16944⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [6, 12, 16], [7, 13, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨10560, 0⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨9648, 0⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 26136⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10104⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 1, 1, 1, 11, 11, 11, 11, 11, 11], [10, 1, 1, 1, 11, 11, 11, 11, 11, 11], [1, 1, 1, 11, 11, 11, 11, 11, 11], [7, 7, 12, 12, 12, 12, 12, 12], [8, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12], [9, 1, 1, 13, 13], [1, 1, 13, 13], [8, 14, 14], [14, 14], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0365 w150MassD6Chunk0365_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0366 w150MassD6Chunk0366_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0367 w150MassD6Chunk0367_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0368 w150MassD6Chunk0368_checked ⟨3, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926092237281351815117101064440568311329426490125189120⟩

theorem w150D6Packet0247_misc : w150D6Packet0247Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0247_vertices01 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0247_vertices02 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0247_vertices03 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0247_vertices04 : sliceAll w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0247_vertices_all : sliceLedger w150D6Packet0247Packet.geometry.vertices (fastVertexTest w150D6Packet0247Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_vertices01, w150D6Packet0247_vertices02, w150D6Packet0247_vertices03, w150D6Packet0247_vertices04] <;> decide

theorem w150D6Packet0247_vertices_all_standard : sliceLedger w150D6Packet0247Packet.geometry.vertices (w150D6Packet0247Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0247_vertices_all

theorem w150D6Packet0247_planes01 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0247_planes02 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0247_planes03 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0247_planes04 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0247_planes05 : sliceAll w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0247_planes_all : sliceLedger w150D6Packet0247Packet.geometry.planes (fun G => G.check w150D6Packet0247Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_planes01, w150D6Packet0247_planes02, w150D6Packet0247_planes03, w150D6Packet0247_planes04, w150D6Packet0247_planes05] <;> decide

theorem w150D6Packet0247_pairs01 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0247_pairs02 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0247_pairs03 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0247_pairs04 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0247_pairs05 : sliceAll (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0247_pairs_all : sliceLedger (List.range w150D6Packet0247Packet.geometry.faces.length) w150D6Packet0247Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_pairs01, w150D6Packet0247_pairs02, w150D6Packet0247_pairs03, w150D6Packet0247_pairs04, w150D6Packet0247_pairs05] <;> decide

theorem w150D6Packet0247_volumes01 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes02 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes03 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes04 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes05 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes06 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes07 : sliceAll (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0247_volumes_all : sliceLedger (List.finRange w150D6Packet0247Packet.masses.length) (w150D6Packet0247Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0247_volumes01, w150D6Packet0247_volumes02, w150D6Packet0247_volumes03, w150D6Packet0247_volumes04, w150D6Packet0247_volumes05, w150D6Packet0247_volumes06, w150D6Packet0247_volumes07] <;> decide

def w150D6Packet0247 : List (ChamberPacket 5) := [w150D6Packet0247Packet]

theorem w150D6Packet0247_checked : w150D6Packet0247.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0247_misc w150D6Packet0247_vertices_all_standard w150D6Packet0247_planes_all w150D6Packet0247_pairs_all w150D6Packet0247_volumes_all, rfl⟩

theorem w150D6Packet0247_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0247) 32651735040000000000000 1331935488000 = true := by decide +kernel


end Goldbach.DS7.Finite
