import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part122
import Goldbach.DoubleSieve7Data150MassD6Part123
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0416Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9594, 9966, 10710, 12062, 12926, 13142], 19⟩, [⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 3, 4, 6, 5], ![0, 2, 3, 4, 7, 6], ![0, 2, 3, 7, 6, 8], ![0, 2, 3, 7, 9, 8], ![0, 2, 7, 6, 8, 10], ![0, 2, 7, 9, 8, 10], ![0, 2, 7, 9, 11, 10], ![0, 12, 2, 3, 4, 7], ![0, 12, 2, 3, 7, 9], ![0, 12, 2, 7, 9, 11], ![0, 12, 13, 2, 3, 9], ![0, 12, 13, 2, 9, 11], ![0, 12, 13, 14, 2, 11], ![0, 15, 1, 2, 3, 5], ![0, 15, 2, 3, 6, 5], ![0, 15, 2, 3, 6, 8], ![0, 15, 2, 6, 8, 10], ![0, 15, 16, 1, 2, 3]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 55⟩], ⟨0, 44316⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨109368, 0⟩⟩, [0], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨0, 73068⟩⟩, [0], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨0, 16⟩, ⟨0, 849⟩], ⟨0, 489204⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [1, 2, 8, 15], [3, 4, 9, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [1, 2, 3, 4, 8, 9, 11, 15, 16], [5, 6, 7, 10, 12, 17]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 49⟩, ⟨0, 49⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨0, 55428⟩⟩, [1, 2, 3, 4, 5, 6, 7], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [3, 5], [4, 6, 7]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2401, 0⟩, ⟨2205, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 80988⟩⟩, [8, 9, 10, 11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 6⟩, ⟨0, 51⟩], ⟨0, 38436⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨63, 0⟩, ⟨102, 0⟩], ⟨110532, 0⟩⟩, [14], [18]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨102, 0⟩], ⟨106572, 0⟩⟩, [15, 16, 17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2], [3, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [8, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [8, 8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7], [4, 5, 10, 10, 10, 11, 11, 11, 11, 11], [5, 10, 10, 10, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11], [5, 12, 11, 11, 11, 11, 11], [12, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11], [13, 13, 13, 14], [4, 5, 15], [5, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0731 w150MassD6Chunk0731_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0732 w150MassD6Chunk0732_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0733 w150MassD6Chunk0733_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0734 w150MassD6Chunk0734_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851694081013865116212433252864903100009678293839667725444106697048064⟩

theorem w150D6Packet0416_misc : w150D6Packet0416Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0416_vertices01 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0416_vertices02 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0416_vertices03 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0416_vertices04 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0416_vertices05 : sliceAll w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 16 1 = true := by
  decide +kernel

theorem w150D6Packet0416_vertices_all : sliceLedger w150D6Packet0416Packet.geometry.vertices (fastVertexTest w150D6Packet0416Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_vertices01, w150D6Packet0416_vertices02, w150D6Packet0416_vertices03, w150D6Packet0416_vertices04, w150D6Packet0416_vertices05] <;> decide

theorem w150D6Packet0416_vertices_all_standard : sliceLedger w150D6Packet0416Packet.geometry.vertices (w150D6Packet0416Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0416_vertices_all

theorem w150D6Packet0416_planes01 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0416_planes02 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0416_planes03 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0416_planes04 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0416_planes05 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0416_planes06 : sliceAll w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0416_planes_all : sliceLedger w150D6Packet0416Packet.geometry.planes (fun G => G.check w150D6Packet0416Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_planes01, w150D6Packet0416_planes02, w150D6Packet0416_planes03, w150D6Packet0416_planes04, w150D6Packet0416_planes05, w150D6Packet0416_planes06] <;> decide

theorem w150D6Packet0416_pairs01 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0416_pairs02 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0416_pairs03 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0416_pairs04 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0416_pairs05 : sliceAll (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 16 3 = true := by
  decide +kernel

theorem w150D6Packet0416_pairs_all : sliceLedger (List.range w150D6Packet0416Packet.geometry.faces.length) w150D6Packet0416Packet.pairTests 0 [4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_pairs01, w150D6Packet0416_pairs02, w150D6Packet0416_pairs03, w150D6Packet0416_pairs04, w150D6Packet0416_pairs05] <;> decide

theorem w150D6Packet0416_volumes01 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes02 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes03 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes04 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes05 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes06 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes07 : sliceAll (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0416_volumes_all : sliceLedger (List.finRange w150D6Packet0416Packet.masses.length) (w150D6Packet0416Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0416_volumes01, w150D6Packet0416_volumes02, w150D6Packet0416_volumes03, w150D6Packet0416_volumes04, w150D6Packet0416_volumes05, w150D6Packet0416_volumes06, w150D6Packet0416_volumes07] <;> decide

def w150D6Packet0416 : List (ChamberPacket 5) := [w150D6Packet0416Packet]

theorem w150D6Packet0416_checked : w150D6Packet0416.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0416_misc w150D6Packet0416_vertices_all_standard w150D6Packet0416_planes_all w150D6Packet0416_pairs_all w150D6Packet0416_volumes_all, rfl⟩

theorem w150D6Packet0416_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0416) 32651735040000000000000 1747588742400 = true := by decide +kernel


end Goldbach.DS7.Finite
