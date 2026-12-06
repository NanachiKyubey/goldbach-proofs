import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part003
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0021Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8340, 8742, 9258, 10173, 10431, 10656], 16⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 6, 2, 4, 5], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 7, 8, 5], ![0, 13, 9, 2, 4, 5], ![0, 13, 9, 11, 4, 5], ![0, 13, 9, 11, 12, 5], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 7, 8, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5], ![0, 13, 14, 15, 8, 5], ![0, 13, 14, 15, 12, 5]], [
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨8, 0⟩], ⟨30408, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 18], [4, 5, 6, 7, 11, 12, 13, 16, 17, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33048, 0⟩⟩, [1, 8], [2, 3, 9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨16524, 0⟩⟩, [2, 9, 14], [3, 10, 15]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 41976⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 6⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7812⟩⟩, [6, 12, 16], [7, 13, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21480, 0⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨28992, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 1, 1, 1, 9, 9, 9, 9, 9, 9], [4, 1, 1, 1, 9, 9, 9, 9, 9, 9], [1, 1, 1, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 1, 1, 11, 11], [1, 1, 11, 11], [8, 12, 12], [12, 12], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0017 w150MassD6Chunk0017_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0018 w150MassD6Chunk0018_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967114286611756206332675762879381862765639290949992448⟩

theorem w150D6Packet0021_misc : w150D6Packet0021Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0021_vertices01 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0021_vertices02 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0021_vertices03 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0021_vertices04 : sliceAll w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0021_vertices_all : sliceLedger w150D6Packet0021Packet.geometry.vertices (fastVertexTest w150D6Packet0021Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_vertices01, w150D6Packet0021_vertices02, w150D6Packet0021_vertices03, w150D6Packet0021_vertices04] <;> decide

theorem w150D6Packet0021_vertices_all_standard : sliceLedger w150D6Packet0021Packet.geometry.vertices (w150D6Packet0021Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0021_vertices_all

theorem w150D6Packet0021_planes01 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0021_planes02 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0021_planes03 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0021_planes04 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0021_planes05 : sliceAll w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0021_planes_all : sliceLedger w150D6Packet0021Packet.geometry.planes (fun G => G.check w150D6Packet0021Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_planes01, w150D6Packet0021_planes02, w150D6Packet0021_planes03, w150D6Packet0021_planes04, w150D6Packet0021_planes05] <;> decide

theorem w150D6Packet0021_pairs01 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0021_pairs02 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0021_pairs03 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0021_pairs04 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0021_pairs05 : sliceAll (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0021_pairs_all : sliceLedger (List.range w150D6Packet0021Packet.geometry.faces.length) w150D6Packet0021Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_pairs01, w150D6Packet0021_pairs02, w150D6Packet0021_pairs03, w150D6Packet0021_pairs04, w150D6Packet0021_pairs05] <;> decide

theorem w150D6Packet0021_volumes01 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes02 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes03 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes04 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes05 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes06 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes07 : sliceAll (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0021_volumes_all : sliceLedger (List.finRange w150D6Packet0021Packet.masses.length) (w150D6Packet0021Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0021_volumes01, w150D6Packet0021_volumes02, w150D6Packet0021_volumes03, w150D6Packet0021_volumes04, w150D6Packet0021_volumes05, w150D6Packet0021_volumes06, w150D6Packet0021_volumes07] <;> decide

def w150D6Packet0021 : List (ChamberPacket 5) := [w150D6Packet0021Packet]

theorem w150D6Packet0021_checked : w150D6Packet0021.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0021_misc w150D6Packet0021_vertices_all_standard w150D6Packet0021_planes_all w150D6Packet0021_pairs_all w150D6Packet0021_volumes_all, rfl⟩

theorem w150D6Packet0021_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0021) 32651735040000000000000 257401152000 = true := by decide +kernel


end Goldbach.DS7.Finite
