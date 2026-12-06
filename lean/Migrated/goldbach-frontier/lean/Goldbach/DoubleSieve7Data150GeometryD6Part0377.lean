import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part112
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0377Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9316, 9836, 10228, 11012, 13488, 18120], 20⟩, [⟨![456, 456, 456, 660, 672, 900], 1⟩, ⟨![456, 456, 456, 648, 672, 912], 1⟩, ⟨![456, 456, 552, 552, 672, 912], 1⟩, ⟨![456, 456, 550, 550, 676, 912], 1⟩, ⟨![503, 503, 503, 503, 676, 912], 1⟩, ⟨![1368, 1556, 1556, 1556, 2028, 2736], 3⟩, ⟨![504, 504, 504, 504, 672, 912], 1⟩, ⟨![456, 520, 520, 520, 672, 912], 1⟩, ⟨![456, 456, 456, 644, 676, 912], 1⟩, ⟨![456, 456, 456, 656, 676, 900], 1⟩, ⟨![456, 456, 556, 556, 676, 900], 1⟩, ⟨![506, 506, 506, 506, 676, 900], 1⟩, ⟨![1368, 1568, 1568, 1568, 2028, 2700], 3⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 4, 5], ![0, 13, 2, 6, 7, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 6, 7, 5], ![0, 13, 14, 15, 7, 5], ![0, 13, 14, 15, 12, 5], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 29760⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨29760, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2, 3, 8, 9, 10, 14, 15, 16], [4, 5, 6, 7, 11, 12, 13, 17, 18, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨45696, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31584⟩⟩, [1, 9, 14], [2, 10, 15]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨50, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨132372, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨56, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨132372, 0⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨56, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨126900, 0⟩⟩, [6, 12, 18], [7, 13, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨45696, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨19, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩], ⟨43872, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨51, 0⟩], ⟨36300, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [7, 7, 10, 10, 10, 10, 10, 10], [8, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [4, 11, 11, 2, 2], [11, 11, 2, 2], [2, 12, 12], [12, 12], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0667 w150MassD6Chunk0667_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0667 w150MassD6Chunk0667_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0667 w150MassD6Chunk0667_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0667 w150MassD6Chunk0667_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0668 w150MassD6Chunk0668_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0668 w150MassD6Chunk0668_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0668 w150MassD6Chunk0668_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0668 w150MassD6Chunk0668_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0668 w150MassD6Chunk0668_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0669 w150MassD6Chunk0669_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0669 w150MassD6Chunk0669_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0669 w150MassD6Chunk0669_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0669 w150MassD6Chunk0669_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0669 w150MassD6Chunk0669_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0670 w150MassD6Chunk0670_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0670 w150MassD6Chunk0670_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0670 w150MassD6Chunk0670_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0670 w150MassD6Chunk0670_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0670 w150MassD6Chunk0670_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0671 w150MassD6Chunk0671_checked ⟨0, by decide⟩],
    161390602950985728260060282036118072660495751786490795369730450577057203933732768004410276047142042052697159901414162432⟩

theorem w150D6Packet0377_misc : w150D6Packet0377Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0377_vertices01 : sliceAll w150D6Packet0377Packet.geometry.vertices (fastVertexTest w150D6Packet0377Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0377_vertices02 : sliceAll w150D6Packet0377Packet.geometry.vertices (fastVertexTest w150D6Packet0377Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0377_vertices03 : sliceAll w150D6Packet0377Packet.geometry.vertices (fastVertexTest w150D6Packet0377Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0377_vertices04 : sliceAll w150D6Packet0377Packet.geometry.vertices (fastVertexTest w150D6Packet0377Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0377_vertices_all : sliceLedger w150D6Packet0377Packet.geometry.vertices (fastVertexTest w150D6Packet0377Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0377_vertices01, w150D6Packet0377_vertices02, w150D6Packet0377_vertices03, w150D6Packet0377_vertices04] <;> decide

theorem w150D6Packet0377_vertices_all_standard : sliceLedger w150D6Packet0377Packet.geometry.vertices (w150D6Packet0377Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0377_vertices_all

theorem w150D6Packet0377_planes01 : sliceAll w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0377_planes02 : sliceAll w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0377_planes03 : sliceAll w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0377_planes04 : sliceAll w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0377_planes05 : sliceAll w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 12 1 = true := by
  decide +kernel

theorem w150D6Packet0377_planes_all : sliceLedger w150D6Packet0377Packet.geometry.planes (fun G => G.check w150D6Packet0377Packet.geometry) 0 [3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0377_planes01, w150D6Packet0377_planes02, w150D6Packet0377_planes03, w150D6Packet0377_planes04, w150D6Packet0377_planes05] <;> decide

theorem w150D6Packet0377_pairs01 : sliceAll (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0377_pairs02 : sliceAll (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0377_pairs03 : sliceAll (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0377_pairs04 : sliceAll (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0377_pairs05 : sliceAll (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0377_pairs_all : sliceLedger (List.range w150D6Packet0377Packet.geometry.faces.length) w150D6Packet0377Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0377_pairs01, w150D6Packet0377_pairs02, w150D6Packet0377_pairs03, w150D6Packet0377_pairs04, w150D6Packet0377_pairs05] <;> decide

theorem w150D6Packet0377_volumes01 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes02 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes03 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes04 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes05 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes06 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes07 : sliceAll (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0377_volumes_all : sliceLedger (List.finRange w150D6Packet0377Packet.masses.length) (w150D6Packet0377Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0377_volumes01, w150D6Packet0377_volumes02, w150D6Packet0377_volumes03, w150D6Packet0377_volumes04, w150D6Packet0377_volumes05, w150D6Packet0377_volumes06, w150D6Packet0377_volumes07] <;> decide

def w150D6Packet0377 : List (ChamberPacket 5) := [w150D6Packet0377Packet]

theorem w150D6Packet0377_checked : w150D6Packet0377.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0377_misc w150D6Packet0377_vertices_all_standard w150D6Packet0377_planes_all w150D6Packet0377_pairs_all w150D6Packet0377_volumes_all, rfl⟩

theorem w150D6Packet0377_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0377) 32651735040000000000000 135672768000 = true := by decide +kernel


end Goldbach.DS7.Finite
