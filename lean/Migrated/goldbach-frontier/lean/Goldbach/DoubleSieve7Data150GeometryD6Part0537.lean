import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part156
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0537Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9312, 9810, 10806, 12780, 12812, 12880], 19⟩, [⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 672, 684], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![1580, 1580, 1580, 2016, 2016, 2028], 3⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 6], ![0, 1, 3, 6, 7, 8], ![0, 1, 3, 6, 9, 8], ![0, 1, 3, 4, 6, 9], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 3, 7], ![0, 10, 1, 3, 7, 8], ![0, 10, 11, 2, 3, 5], ![0, 10, 11, 2, 3, 7], ![0, 10, 11, 12, 2, 7], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 7], ![0, 13, 2, 3, 4, 6], ![0, 13, 14, 2, 6, 7], ![0, 13, 14, 12, 2, 7], ![0, 13, 11, 2, 3, 5], ![0, 13, 11, 2, 3, 7], ![0, 13, 11, 12, 2, 7]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15], [6, 7, 8, 9, 10, 11, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [1, 3, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨0, 80172⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 149124⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 149124⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨3348, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34272⟩⟩, [9, 12, 17], [10, 13, 14, 18]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨55, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩], ⟨80580, 0⟩⟩, [9, 10, 17, 18], [11, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [12, 13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨0, 45900⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 3348⟩⟩, [15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [7, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 9, 9, 9, 9, 9, 9, 9, 9], [11, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 12, 12, 2, 2, 2], [13, 12, 12, 2, 2, 2], [12, 12, 2, 2, 2], [2, 14, 14, 14], [14, 14, 14], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0931 w150MassD6Chunk0931_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0932 w150MassD6Chunk0932_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨2, by decide⟩],
    161390602950985728260057078055564191295727872552068569597849808075215892050923459467646371195965749810804810731583700992⟩

theorem w150D6Packet0537_misc : w150D6Packet0537Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0537_vertices01 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0537_vertices02 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0537_vertices03 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0537_vertices04 : sliceAll w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0537_vertices_all : sliceLedger w150D6Packet0537Packet.geometry.vertices (fastVertexTest w150D6Packet0537Packet witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_vertices01, w150D6Packet0537_vertices02, w150D6Packet0537_vertices03, w150D6Packet0537_vertices04] <;> decide

theorem w150D6Packet0537_vertices_all_standard : sliceLedger w150D6Packet0537Packet.geometry.vertices (w150D6Packet0537Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 3] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0537_vertices_all

theorem w150D6Packet0537_planes01 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0537_planes02 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0537_planes03 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0537_planes04 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0537_planes05 : sliceAll w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0537_planes_all : sliceLedger w150D6Packet0537Packet.geometry.planes (fun G => G.check w150D6Packet0537Packet.geometry) 0 [3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_planes01, w150D6Packet0537_planes02, w150D6Packet0537_planes03, w150D6Packet0537_planes04, w150D6Packet0537_planes05] <;> decide

theorem w150D6Packet0537_pairs01 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0537_pairs02 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0537_pairs03 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0537_pairs04 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0537_pairs05 : sliceAll (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0537_pairs_all : sliceLedger (List.range w150D6Packet0537Packet.geometry.faces.length) w150D6Packet0537Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_pairs01, w150D6Packet0537_pairs02, w150D6Packet0537_pairs03, w150D6Packet0537_pairs04, w150D6Packet0537_pairs05] <;> decide

theorem w150D6Packet0537_volumes01 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes02 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes03 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes04 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes05 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes06 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes07 : sliceAll (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0537_volumes_all : sliceLedger (List.finRange w150D6Packet0537Packet.masses.length) (w150D6Packet0537Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0537_volumes01, w150D6Packet0537_volumes02, w150D6Packet0537_volumes03, w150D6Packet0537_volumes04, w150D6Packet0537_volumes05, w150D6Packet0537_volumes06, w150D6Packet0537_volumes07] <;> decide

def w150D6Packet0537 : List (ChamberPacket 5) := [w150D6Packet0537Packet]

theorem w150D6Packet0537_checked : w150D6Packet0537.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0537_misc w150D6Packet0537_vertices_all_standard w150D6Packet0537_planes_all w150D6Packet0537_pairs_all w150D6Packet0537_volumes_all, rfl⟩

theorem w150D6Packet0537_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0537) 32651735040000000000000 5723136000 = true := by decide +kernel


end Goldbach.DS7.Finite
