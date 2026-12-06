import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part121
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0412Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9248, 9534, 10106, 12250, 13052, 14210], 19⟩, [⟨![1478, 1478, 1478, 1980, 2028, 2358], 3⟩, ⟨![456, 558, 558, 660, 684, 684], 1⟩, ⟨![507, 507, 507, 617, 676, 786], 1⟩, ⟨![464, 464, 550, 660, 676, 786], 1⟩, ⟨![456, 456, 558, 660, 684, 786], 1⟩, ⟨![456, 507, 507, 660, 684, 786], 1⟩, ⟨![464, 507, 507, 660, 676, 786], 1⟩, ⟨![507, 507, 507, 609, 684, 786], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 456, 660, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 456, 456, 660, 786, 786], 1⟩, ⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![524, 524, 524, 660, 684, 684], 1⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 3, 8, 9], ![0, 1, 2, 3, 6, 9], ![0, 1, 2, 10, 8, 9], ![0, 1, 11, 2, 3, 4], ![0, 1, 11, 2, 7, 4], ![0, 1, 11, 2, 7, 12], ![0, 1, 11, 2, 10, 12], ![0, 1, 11, 2, 3, 8], ![0, 1, 11, 2, 10, 8], ![0, 13, 1, 7, 4, 5], ![0, 13, 1, 11, 7, 4], ![0, 13, 1, 11, 7, 12], ![0, 13, 14, 1, 11, 12], ![0, 13, 15, 14, 1, 11], ![0, 16, 1, 10, 8, 9], ![0, 16, 1, 11, 10, 8], ![0, 16, 1, 11, 10, 12], ![0, 16, 15, 14, 1, 11], ![0, 16, 14, 1, 11, 12]], [
      ⟨⟨![⟨0, 12⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 45732⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩], ⟨45732, 0⟩⟩, [0, 1, 6], [2, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2814, 0⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨55, 0⟩], ⟨51012, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨208, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨208, 0⟩, ⟨251, 0⟩], ⟨451800, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨141, 0⟩, ⟨141, 0⟩], ⟨321396, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 184⟩, ⟨4, 0⟩, ⟨0, 90⟩, ⟨0, 90⟩, ⟨0, 141⟩], ⟨0, 287736⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨184, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨90, 0⟩, ⟨141, 0⟩], ⟨287736, 0⟩⟩, [3, 4, 10], [5, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [3, 4, 5, 17], [6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [6, 7, 13], [8, 9, 14]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨0, 39⟩], ⟨0, 708⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨6948, 0⟩⟩, [12, 13, 14, 15], [16]⟩,
      ⟨⟨![⟨196, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨141, 0⟩, ⟨0, 0⟩], ⟨243816, 0⟩⟩, [12, 13, 14, 15], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 82740⟩⟩, [16], [17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨57, 0⟩, ⟨102, 0⟩], ⟨106572, 0⟩⟩, [17, 18, 19], [20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨51, 0⟩], ⟨38436, 0⟩⟩, [17, 18, 19], [21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 110532⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [7, 8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [9, 9, 9, 9, 9, 9, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [1, 10, 10, 2, 2, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [10, 10, 2, 2, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [11, 12, 12, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [12, 12, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [8, 4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [4, 4, 4, 4, 5, 6, 6, 6, 6, 6], [3, 3, 13, 14, 15, 15, 15, 15, 15], [10, 13, 14, 15, 15, 15, 15, 15], [13, 14, 15, 15, 15, 15, 15], [14, 15, 15, 15, 15, 15], [16, 16, 16, 16, 16], [9, 9, 17, 18], [19, 17, 18], [17, 18], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0722 w150MassD6Chunk0722_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0723 w150MassD6Chunk0723_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0724 w150MassD6Chunk0724_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0725 w150MassD6Chunk0725_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0726 w150MassD6Chunk0726_checked ⟨1, by decide⟩],
    161390602950985728260060282036102158317286351912078858434067680652776161100006636658007678087579945302868564382582833152⟩

theorem w150D6Packet0412_misc : w150D6Packet0412Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0412_vertices01 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0412_vertices02 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0412_vertices03 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0412_vertices04 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0412_vertices05 : sliceAll w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 16 1 = true := by
  decide +kernel

theorem w150D6Packet0412_vertices_all : sliceLedger w150D6Packet0412Packet.geometry.vertices (fastVertexTest w150D6Packet0412Packet witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_vertices01, w150D6Packet0412_vertices02, w150D6Packet0412_vertices03, w150D6Packet0412_vertices04, w150D6Packet0412_vertices05] <;> decide

theorem w150D6Packet0412_vertices_all_standard : sliceLedger w150D6Packet0412Packet.geometry.vertices (w150D6Packet0412Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 1] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0412_vertices_all

theorem w150D6Packet0412_planes01 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes02 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes03 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes04 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes05 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes06 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes07 : sliceAll w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0412_planes_all : sliceLedger w150D6Packet0412Packet.geometry.planes (fun G => G.check w150D6Packet0412Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_planes01, w150D6Packet0412_planes02, w150D6Packet0412_planes03, w150D6Packet0412_planes04, w150D6Packet0412_planes05, w150D6Packet0412_planes06, w150D6Packet0412_planes07] <;> decide

theorem w150D6Packet0412_pairs01 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs02 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs03 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs04 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs05 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs06 : sliceAll (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 20 2 = true := by
  decide +kernel

theorem w150D6Packet0412_pairs_all : sliceLedger (List.range w150D6Packet0412Packet.geometry.faces.length) w150D6Packet0412Packet.pairTests 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_pairs01, w150D6Packet0412_pairs02, w150D6Packet0412_pairs03, w150D6Packet0412_pairs04, w150D6Packet0412_pairs05, w150D6Packet0412_pairs06] <;> decide

theorem w150D6Packet0412_volumes01 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes02 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes03 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes04 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes05 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes06 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes07 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes08 : sliceAll (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 1 = true := by
  decide +kernel

theorem w150D6Packet0412_volumes_all : sliceLedger (List.finRange w150D6Packet0412Packet.masses.length) (w150D6Packet0412Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0412_volumes01, w150D6Packet0412_volumes02, w150D6Packet0412_volumes03, w150D6Packet0412_volumes04, w150D6Packet0412_volumes05, w150D6Packet0412_volumes06, w150D6Packet0412_volumes07, w150D6Packet0412_volumes08] <;> decide

def w150D6Packet0412 : List (ChamberPacket 5) := [w150D6Packet0412Packet]

theorem w150D6Packet0412_checked : w150D6Packet0412.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0412_misc w150D6Packet0412_vertices_all_standard w150D6Packet0412_planes_all w150D6Packet0412_pairs_all w150D6Packet0412_volumes_all, rfl⟩

theorem w150D6Packet0412_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0412) 32651735040000000000000 6725166039600 = true := by decide +kernel


end Goldbach.DS7.Finite
