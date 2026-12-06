import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part144
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0506Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7336, 7376, 9684, 10600, 10784, 11820], 16⟩, [⟨![456, 456, 570, 660, 672, 786], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![456, 464, 558, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 668, 676, 786], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 468, 546, 660, 672, 786], 1⟩, ⟨![456, 468, 558, 660, 672, 786], 1⟩, ⟨![456, 456, 566, 660, 676, 786], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 2, 4, 5], ![0, 1, 11, 2, 6, 4], ![0, 1, 11, 9, 4, 5], ![0, 1, 11, 9, 10, 5], ![0, 1, 11, 12, 6, 4], ![0, 1, 11, 12, 9, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 3, 4], ![0, 13, 2, 6, 7, 3], ![0, 15, 14, 3, 4, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 8, 9, 4, 5], ![0, 15, 8, 9, 10, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨98, 0⟩], ⟨34032, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 27732⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [0, 1, 2, 3, 17], [4, 5, 6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 23856⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨98, 0⟩], ⟨34032, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨12636, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [4, 18], [5, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 11256⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩], ⟨0, 25956⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨5796, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨43836, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 27276⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨22404, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨47, 0⟩, ⟨0, 4⟩], ⟨22404, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [2, 2, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 4, 4, 4, 4], [7, 6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 6, 6, 6, 6, 3, 3, 3, 3, 4, 4, 4, 4], [8, 9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [11, 12, 12, 3, 3, 3, 3, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 4, 4, 4, 4], [9, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [13, 13, 13, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14], [16, 14, 14, 14, 14], [14, 14, 14, 14], [17, 17, 17], [2, 2], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0864 w150MassD6Chunk0864_checked ⟨21, by decide⟩],
    161390602950985728260058146049082151750769070062921661113893776215137019044820430080107989208169434702505508599221977088⟩

theorem w150D6Packet0506_misc : w150D6Packet0506Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0506_vertices01 : sliceAll w150D6Packet0506Packet.geometry.vertices (fastVertexTest w150D6Packet0506Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0506_vertices02 : sliceAll w150D6Packet0506Packet.geometry.vertices (fastVertexTest w150D6Packet0506Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0506_vertices03 : sliceAll w150D6Packet0506Packet.geometry.vertices (fastVertexTest w150D6Packet0506Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0506_vertices04 : sliceAll w150D6Packet0506Packet.geometry.vertices (fastVertexTest w150D6Packet0506Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0506_vertices_all : sliceLedger w150D6Packet0506Packet.geometry.vertices (fastVertexTest w150D6Packet0506Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0506_vertices01, w150D6Packet0506_vertices02, w150D6Packet0506_vertices03, w150D6Packet0506_vertices04] <;> decide

theorem w150D6Packet0506_vertices_all_standard : sliceLedger w150D6Packet0506Packet.geometry.vertices (w150D6Packet0506Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0506_vertices_all

theorem w150D6Packet0506_planes01 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes02 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes03 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes04 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes05 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes06 : sliceAll w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0506_planes_all : sliceLedger w150D6Packet0506Packet.geometry.planes (fun G => G.check w150D6Packet0506Packet.geometry) 0 [3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0506_planes01, w150D6Packet0506_planes02, w150D6Packet0506_planes03, w150D6Packet0506_planes04, w150D6Packet0506_planes05, w150D6Packet0506_planes06] <;> decide

theorem w150D6Packet0506_pairs01 : sliceAll (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0506_pairs02 : sliceAll (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0506_pairs03 : sliceAll (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0506_pairs04 : sliceAll (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0506_pairs05 : sliceAll (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0506_pairs_all : sliceLedger (List.range w150D6Packet0506Packet.geometry.faces.length) w150D6Packet0506Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0506_pairs01, w150D6Packet0506_pairs02, w150D6Packet0506_pairs03, w150D6Packet0506_pairs04, w150D6Packet0506_pairs05] <;> decide

theorem w150D6Packet0506_volumes01 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes02 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes03 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes04 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes05 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes06 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes07 : sliceAll (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0506_volumes_all : sliceLedger (List.finRange w150D6Packet0506Packet.masses.length) (w150D6Packet0506Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0506_volumes01, w150D6Packet0506_volumes02, w150D6Packet0506_volumes03, w150D6Packet0506_volumes04, w150D6Packet0506_volumes05, w150D6Packet0506_volumes06, w150D6Packet0506_volumes07] <;> decide

def w150D6Packet0506 : List (ChamberPacket 5) := [w150D6Packet0506Packet]

theorem w150D6Packet0506_checked : w150D6Packet0506.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0506_misc w150D6Packet0506_vertices_all_standard w150D6Packet0506_planes_all w150D6Packet0506_pairs_all w150D6Packet0506_volumes_all, rfl⟩

theorem w150D6Packet0506_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0506) 32651735040000000000000 3527193600 = true := by decide +kernel


end Goldbach.DS7.Finite
