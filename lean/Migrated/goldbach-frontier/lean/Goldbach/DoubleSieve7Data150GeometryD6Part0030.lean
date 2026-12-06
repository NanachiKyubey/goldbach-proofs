import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0030Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8928, 9000, 9072, 9678, 10266, 10656], 16⟩, [⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 6, 5, 8], ![0, 1, 2, 6, 9, 8], ![0, 1, 6, 10, 5, 8], ![0, 1, 6, 10, 11, 8], ![0, 1, 6, 9, 11, 8], ![0, 1, 3, 12, 10, 5], ![0, 1, 3, 12, 4, 5], ![0, 1, 3, 6, 10, 5], ![0, 13, 14, 9, 11, 8], ![0, 13, 6, 10, 5, 8], ![0, 13, 6, 10, 11, 8], ![0, 13, 6, 9, 11, 8], ![0, 15, 13, 6, 10, 5], ![0, 15, 3, 12, 10, 5], ![0, 15, 3, 12, 4, 5], ![0, 15, 3, 6, 10, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 5⟩], ⟨0, 32940⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 19260⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨5, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 8160⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 5⟩], ⟨0, 19260⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 25⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 34464⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨9132, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨9, 0⟩], ⟨34464, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2940, 0⟩⟩, [9, 17], [10, 18]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 18⟩], ⟨0, 54420⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨41976, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨26352, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 21⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 8⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 7⟩], ⟨0, 26352⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [7, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6], [9, 10, 11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 6, 6, 6, 6], [12, 13, 5, 5, 5, 5, 6, 6, 6, 6], [13, 5, 5, 5, 5, 6, 6, 6, 6], [5, 5, 5, 5, 6, 6, 6, 6], [14, 14, 14, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15], [17, 15, 15, 15, 15], [15, 15, 15, 15], [18, 18, 18], [12, 19], [19], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0033 w150MassD6Chunk0033_checked ⟨28, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748158309158435692708259955487190427254928191782912⟩

theorem w150D6Packet0030_misc : w150D6Packet0030Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0030_vertices01 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0030_vertices02 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0030_vertices03 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0030_vertices04 : sliceAll w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0030_vertices_all : sliceLedger w150D6Packet0030Packet.geometry.vertices (fastVertexTest w150D6Packet0030Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_vertices01, w150D6Packet0030_vertices02, w150D6Packet0030_vertices03, w150D6Packet0030_vertices04] <;> decide

theorem w150D6Packet0030_vertices_all_standard : sliceLedger w150D6Packet0030Packet.geometry.vertices (w150D6Packet0030Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0030_vertices_all

theorem w150D6Packet0030_planes01 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes02 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes03 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes04 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes05 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes06 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0030_planes07 : sliceAll w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0030_planes_all : sliceLedger w150D6Packet0030Packet.geometry.planes (fun G => G.check w150D6Packet0030Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_planes01, w150D6Packet0030_planes02, w150D6Packet0030_planes03, w150D6Packet0030_planes04, w150D6Packet0030_planes05, w150D6Packet0030_planes06, w150D6Packet0030_planes07] <;> decide

theorem w150D6Packet0030_pairs01 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0030_pairs02 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0030_pairs03 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0030_pairs04 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0030_pairs05 : sliceAll (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0030_pairs_all : sliceLedger (List.range w150D6Packet0030Packet.geometry.faces.length) w150D6Packet0030Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_pairs01, w150D6Packet0030_pairs02, w150D6Packet0030_pairs03, w150D6Packet0030_pairs04, w150D6Packet0030_pairs05] <;> decide

theorem w150D6Packet0030_volumes01 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes02 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes03 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes04 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes05 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes06 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes07 : sliceAll (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0030_volumes_all : sliceLedger (List.finRange w150D6Packet0030Packet.masses.length) (w150D6Packet0030Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0030_volumes01, w150D6Packet0030_volumes02, w150D6Packet0030_volumes03, w150D6Packet0030_volumes04, w150D6Packet0030_volumes05, w150D6Packet0030_volumes06, w150D6Packet0030_volumes07] <;> decide

def w150D6Packet0030 : List (ChamberPacket 5) := [w150D6Packet0030Packet]

theorem w150D6Packet0030_checked : w150D6Packet0030.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0030_misc w150D6Packet0030_vertices_all_standard w150D6Packet0030_planes_all w150D6Packet0030_pairs_all w150D6Packet0030_volumes_all, rfl⟩

theorem w150D6Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0030) 32651735040000000000000 12779078400 = true := by decide +kernel


end Goldbach.DS7.Finite
