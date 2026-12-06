import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part112
import Goldbach.DoubleSieve7Data150MassD6Part113
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0378Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10215, 10583, 10861, 11417, 14836, 21288], 22⟩, [⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![456, 456, 456, 546, 672, 1014], 1⟩, ⟨![456, 456, 501, 501, 672, 1014], 1⟩, ⟨![456, 456, 499, 499, 676, 1014], 1⟩, ⟨![955, 955, 955, 955, 1352, 2028], 2⟩, ⟨![1368, 1454, 1454, 1454, 2028, 3042], 3⟩, ⟨![957, 957, 957, 957, 1344, 2028], 2⟩, ⟨![456, 486, 486, 486, 672, 1014], 1⟩, ⟨![456, 456, 456, 542, 676, 1014], 1⟩, ⟨![456, 456, 456, 644, 676, 912], 1⟩, ⟨![456, 456, 550, 550, 676, 912], 1⟩, ⟨![503, 503, 503, 503, 676, 912], 1⟩, ⟨![1368, 1556, 1556, 1556, 2028, 2736], 3⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 25248⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨25248, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39648, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨32, 0⟩, ⟨49, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨82752, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 28896⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨145, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨208608, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨196, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨208608, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨196, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨115584, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨66, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨82752, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨66, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩], ⟨51744, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨48, 0⟩], ⟨34272, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 11, 11, 2, 2], [11, 11, 2, 2], [2, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0671 w150MassD6Chunk0671_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0671 w150MassD6Chunk0671_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0671 w150MassD6Chunk0671_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0671 w150MassD6Chunk0671_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0672 w150MassD6Chunk0672_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0672 w150MassD6Chunk0672_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0672 w150MassD6Chunk0672_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0672 w150MassD6Chunk0672_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0672 w150MassD6Chunk0672_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0673 w150MassD6Chunk0673_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0673 w150MassD6Chunk0673_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0673 w150MassD6Chunk0673_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0673 w150MassD6Chunk0673_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0673 w150MassD6Chunk0673_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0674 w150MassD6Chunk0674_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0674 w150MassD6Chunk0674_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0674 w150MassD6Chunk0674_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0674 w150MassD6Chunk0674_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0674 w150MassD6Chunk0674_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0675 w150MassD6Chunk0675_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660436466236801289477673582232732755724911893772261468078353839769685108379038515200⟩

theorem w150D6Packet0378_misc : w150D6Packet0378Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0378_vertices01 : sliceAll w150D6Packet0378Packet.geometry.vertices (fastVertexTest w150D6Packet0378Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0378_vertices02 : sliceAll w150D6Packet0378Packet.geometry.vertices (fastVertexTest w150D6Packet0378Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0378_vertices03 : sliceAll w150D6Packet0378Packet.geometry.vertices (fastVertexTest w150D6Packet0378Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0378_vertices04 : sliceAll w150D6Packet0378Packet.geometry.vertices (fastVertexTest w150D6Packet0378Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0378_vertices_all : sliceLedger w150D6Packet0378Packet.geometry.vertices (fastVertexTest w150D6Packet0378Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0378_vertices01, w150D6Packet0378_vertices02, w150D6Packet0378_vertices03, w150D6Packet0378_vertices04] <;> decide

theorem w150D6Packet0378_vertices_all_standard : sliceLedger w150D6Packet0378Packet.geometry.vertices (w150D6Packet0378Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0378_vertices_all

theorem w150D6Packet0378_planes01 : sliceAll w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0378_planes02 : sliceAll w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0378_planes03 : sliceAll w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0378_planes04 : sliceAll w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0378_planes05 : sliceAll w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0378_planes_all : sliceLedger w150D6Packet0378Packet.geometry.planes (fun G => G.check w150D6Packet0378Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0378_planes01, w150D6Packet0378_planes02, w150D6Packet0378_planes03, w150D6Packet0378_planes04, w150D6Packet0378_planes05] <;> decide

theorem w150D6Packet0378_pairs01 : sliceAll (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0378_pairs02 : sliceAll (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0378_pairs03 : sliceAll (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0378_pairs04 : sliceAll (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0378_pairs05 : sliceAll (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0378_pairs_all : sliceLedger (List.range w150D6Packet0378Packet.geometry.faces.length) w150D6Packet0378Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0378_pairs01, w150D6Packet0378_pairs02, w150D6Packet0378_pairs03, w150D6Packet0378_pairs04, w150D6Packet0378_pairs05] <;> decide

theorem w150D6Packet0378_volumes01 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes02 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes03 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes04 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes05 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes06 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes07 : sliceAll (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0378_volumes_all : sliceLedger (List.finRange w150D6Packet0378Packet.masses.length) (w150D6Packet0378Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0378_volumes01, w150D6Packet0378_volumes02, w150D6Packet0378_volumes03, w150D6Packet0378_volumes04, w150D6Packet0378_volumes05, w150D6Packet0378_volumes06, w150D6Packet0378_volumes07] <;> decide

def w150D6Packet0378 : List (ChamberPacket 5) := [w150D6Packet0378Packet]

theorem w150D6Packet0378_checked : w150D6Packet0378.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0378_misc w150D6Packet0378_vertices_all_standard w150D6Packet0378_planes_all w150D6Packet0378_pairs_all w150D6Packet0378_volumes_all, rfl⟩

theorem w150D6Packet0378_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0378) 32651735040000000000000 466300242000 = true := by decide +kernel


end Goldbach.DS7.Finite
