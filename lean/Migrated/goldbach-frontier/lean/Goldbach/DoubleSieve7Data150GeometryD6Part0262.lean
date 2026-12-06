import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part070
import Goldbach.DoubleSieve7Data150MassD6Part071
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0262Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8076, 8220, 9708, 9852, 10656, 11088], 16⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 6, 4, 5], ![0, 9, 13, 6, 7, 5], ![0, 9, 13, 14, 12, 5], ![0, 9, 13, 14, 7, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 13, 6, 7], ![0, 15, 9, 13, 14, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 9588⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 11880⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 35916⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [4, 17], [5, 6, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 19380⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨15, 0⟩], ⟨0, 9480⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1776, 0⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨13, 0⟩], ⟨0, 10800⟩⟩, [7, 8, 11], [9, 10, 12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 33888⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 64080⟩⟩, [9, 14], [10, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1776⟩⟩, [9, 10, 18], [11, 12, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨13, 0⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8], [9, 10, 10, 11, 11, 12, 12, 12, 8, 8, 8, 8], [10, 10, 11, 11, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 12, 12, 12, 8, 8, 8, 8], [14, 14, 12, 12, 12, 8, 8, 8, 8], [10, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8], [13, 8, 8, 8, 8], [8, 8, 8, 8], [2, 2, 2], [5, 5], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0420 w150MassD6Chunk0420_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0421 w150MassD6Chunk0421_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0422 w150MassD6Chunk0422_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0423 w150MassD6Chunk0423_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0424 w150MassD6Chunk0424_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901347981691429725552710329771460647498888366939463678943615974891591141364592575250432⟩

theorem w150D6Packet0262_misc : w150D6Packet0262Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0262_vertices01 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0262_vertices02 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0262_vertices03 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0262_vertices04 : sliceAll w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0262_vertices_all : sliceLedger w150D6Packet0262Packet.geometry.vertices (fastVertexTest w150D6Packet0262Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_vertices01, w150D6Packet0262_vertices02, w150D6Packet0262_vertices03, w150D6Packet0262_vertices04] <;> decide

theorem w150D6Packet0262_vertices_all_standard : sliceLedger w150D6Packet0262Packet.geometry.vertices (w150D6Packet0262Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0262_vertices_all

theorem w150D6Packet0262_planes01 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0262_planes02 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0262_planes03 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0262_planes04 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0262_planes05 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0262_planes06 : sliceAll w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0262_planes_all : sliceLedger w150D6Packet0262Packet.geometry.planes (fun G => G.check w150D6Packet0262Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_planes01, w150D6Packet0262_planes02, w150D6Packet0262_planes03, w150D6Packet0262_planes04, w150D6Packet0262_planes05, w150D6Packet0262_planes06] <;> decide

theorem w150D6Packet0262_pairs01 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0262_pairs02 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0262_pairs03 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0262_pairs04 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0262_pairs05 : sliceAll (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0262_pairs_all : sliceLedger (List.range w150D6Packet0262Packet.geometry.faces.length) w150D6Packet0262Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_pairs01, w150D6Packet0262_pairs02, w150D6Packet0262_pairs03, w150D6Packet0262_pairs04, w150D6Packet0262_pairs05] <;> decide

theorem w150D6Packet0262_volumes01 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes02 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes03 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes04 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes05 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes06 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes07 : sliceAll (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0262_volumes_all : sliceLedger (List.finRange w150D6Packet0262Packet.masses.length) (w150D6Packet0262Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0262_volumes01, w150D6Packet0262_volumes02, w150D6Packet0262_volumes03, w150D6Packet0262_volumes04, w150D6Packet0262_volumes05, w150D6Packet0262_volumes06, w150D6Packet0262_volumes07] <;> decide

def w150D6Packet0262 : List (ChamberPacket 5) := [w150D6Packet0262Packet]

theorem w150D6Packet0262_checked : w150D6Packet0262.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0262_misc w150D6Packet0262_vertices_all_standard w150D6Packet0262_planes_all w150D6Packet0262_pairs_all w150D6Packet0262_volumes_all, rfl⟩

theorem w150D6Packet0262_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0262) 32651735040000000000000 60970060800 = true := by decide +kernel


end Goldbach.DS7.Finite
