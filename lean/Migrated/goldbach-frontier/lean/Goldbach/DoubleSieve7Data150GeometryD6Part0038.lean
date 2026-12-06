import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part008
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0038Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9164, 10006, 10618, 11285, 11591, 12136], 18⟩, [⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩, ⟨![480, 562, 562, 660, 660, 676], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![554, 562, 562, 586, 660, 676], 1⟩, ⟨![554, 562, 562, 623, 623, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 8, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 3, 4, 5], ![0, 9, 14, 11, 4, 5], ![0, 9, 14, 11, 12, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 14, 11, 4, 5], ![0, 15, 14, 11, 12, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨43, 0⟩], ⟨117816, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 2760⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩], ⟨0, 36888⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨40, 0⟩, ⟨40, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨117816, 0⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 5520⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9912⟩⟩, [4, 5, 6, 7, 8, 11], [9, 10, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 10⟩], ⟨0, 26976⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 11040⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 53952⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨64872, 0⟩⟩, [9, 14, 18], [10, 15, 19]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩], ⟨107904, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨64872, 0⟩⟩, [13, 17], [14, 15, 18, 19]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨33, 0⟩, ⟨49, 0⟩], ⟨64872, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7], [4, 6, 6, 8, 8, 9, 9, 9, 7, 7, 7, 7], [6, 6, 8, 8, 9, 9, 9, 7, 7, 7, 7], [10, 11, 11, 9, 9, 9, 7, 7, 7, 7], [11, 11, 9, 9, 9, 7, 7, 7, 7], [6, 9, 9, 9, 7, 7, 7, 7], [9, 9, 9, 7, 7, 7, 7], [12, 12, 7, 7, 7, 7], [10, 7, 7, 7, 7], [7, 7, 7, 7], [13, 13, 13], [12, 12], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0043 w150MassD6Chunk0043_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0044 w150MassD6Chunk0044_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722716428517437488774547511282775942946191392338304728044340963290768887314043109376⟩

theorem w150D6Packet0038_misc : w150D6Packet0038Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0038_vertices01 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0038_vertices02 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0038_vertices03 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0038_vertices04 : sliceAll w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0038_vertices_all : sliceLedger w150D6Packet0038Packet.geometry.vertices (fastVertexTest w150D6Packet0038Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_vertices01, w150D6Packet0038_vertices02, w150D6Packet0038_vertices03, w150D6Packet0038_vertices04] <;> decide

theorem w150D6Packet0038_vertices_all_standard : sliceLedger w150D6Packet0038Packet.geometry.vertices (w150D6Packet0038Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0038_vertices_all

theorem w150D6Packet0038_planes01 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0038_planes02 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0038_planes03 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0038_planes04 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0038_planes05 : sliceAll w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 12 2 = true := by
  decide +kernel

theorem w150D6Packet0038_planes_all : sliceLedger w150D6Packet0038Packet.geometry.planes (fun G => G.check w150D6Packet0038Packet.geometry) 0 [3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_planes01, w150D6Packet0038_planes02, w150D6Packet0038_planes03, w150D6Packet0038_planes04, w150D6Packet0038_planes05] <;> decide

theorem w150D6Packet0038_pairs01 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0038_pairs02 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0038_pairs03 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0038_pairs04 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0038_pairs05 : sliceAll (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0038_pairs_all : sliceLedger (List.range w150D6Packet0038Packet.geometry.faces.length) w150D6Packet0038Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_pairs01, w150D6Packet0038_pairs02, w150D6Packet0038_pairs03, w150D6Packet0038_pairs04, w150D6Packet0038_pairs05] <;> decide

theorem w150D6Packet0038_volumes01 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes02 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes03 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes04 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes05 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes06 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes07 : sliceAll (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0038_volumes_all : sliceLedger (List.finRange w150D6Packet0038Packet.masses.length) (w150D6Packet0038Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0038_volumes01, w150D6Packet0038_volumes02, w150D6Packet0038_volumes03, w150D6Packet0038_volumes04, w150D6Packet0038_volumes05, w150D6Packet0038_volumes06, w150D6Packet0038_volumes07] <;> decide

def w150D6Packet0038 : List (ChamberPacket 5) := [w150D6Packet0038Packet]

theorem w150D6Packet0038_checked : w150D6Packet0038.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0038_misc w150D6Packet0038_vertices_all_standard w150D6Packet0038_planes_all w150D6Packet0038_pairs_all w150D6Packet0038_volumes_all, rfl⟩

theorem w150D6Packet0038_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0038) 32651735040000000000000 236454345600 = true := by decide +kernel


end Goldbach.DS7.Finite
