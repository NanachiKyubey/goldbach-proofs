import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0028Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8604, 9324, 9396, 9468, 10152, 10656], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 6, 7, 4], ![0, 9, 1, 6, 3, 4], ![0, 9, 10, 1, 6, 7], ![0, 9, 10, 11, 1, 7], ![0, 9, 10, 11, 12, 7], ![0, 9, 13, 6, 7, 4], ![0, 9, 13, 6, 3, 4], ![0, 9, 13, 10, 6, 7], ![0, 9, 13, 10, 12, 7], ![0, 9, 13, 12, 7, 4], ![0, 9, 13, 12, 14, 4], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 2, 3, 4], ![0, 15, 9, 13, 3, 4], ![0, 15, 9, 13, 14, 4]], [
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨49860, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨22, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨49860, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 22⟩, ⟨0, 18⟩], ⟨0, 49860⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨56, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 43⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 17⟩, ⟨13, 0⟩, ⟨0, 56⟩, ⟨0, 21⟩], ⟨0, 64800⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨4, 0⟩, ⟨26, 0⟩, ⟨21, 0⟩], ⟨64800, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨6, 0⟩], ⟨3960, 0⟩⟩, [8, 12], [9, 13]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 52⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 50748⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8], [13, 14, 14, 15, 15, 8, 8, 8, 8], [14, 14, 15, 15, 8, 8, 8, 8], [12, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [18, 18, 18], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨26, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281745236019507620239851634697325340284956131020767232⟩

theorem w150D6Packet0028_misc : w150D6Packet0028Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0028_vertices01 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0028_vertices02 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0028_vertices03 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0028_vertices04 : sliceAll w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0028_vertices_all : sliceLedger w150D6Packet0028Packet.geometry.vertices (fastVertexTest w150D6Packet0028Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_vertices01, w150D6Packet0028_vertices02, w150D6Packet0028_vertices03, w150D6Packet0028_vertices04] <;> decide

theorem w150D6Packet0028_vertices_all_standard : sliceLedger w150D6Packet0028Packet.geometry.vertices (w150D6Packet0028Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0028_vertices_all

theorem w150D6Packet0028_planes01 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes02 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes03 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes04 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes05 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes06 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes07 : sliceAll w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0028_planes_all : sliceLedger w150D6Packet0028Packet.geometry.planes (fun G => G.check w150D6Packet0028Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_planes01, w150D6Packet0028_planes02, w150D6Packet0028_planes03, w150D6Packet0028_planes04, w150D6Packet0028_planes05, w150D6Packet0028_planes06, w150D6Packet0028_planes07] <;> decide

theorem w150D6Packet0028_pairs01 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0028_pairs02 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0028_pairs03 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0028_pairs04 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0028_pairs05 : sliceAll (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0028_pairs_all : sliceLedger (List.range w150D6Packet0028Packet.geometry.faces.length) w150D6Packet0028Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_pairs01, w150D6Packet0028_pairs02, w150D6Packet0028_pairs03, w150D6Packet0028_pairs04, w150D6Packet0028_pairs05] <;> decide

theorem w150D6Packet0028_volumes01 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes02 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes03 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes04 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes05 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes06 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes07 : sliceAll (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0028_volumes_all : sliceLedger (List.finRange w150D6Packet0028Packet.masses.length) (w150D6Packet0028Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0028_volumes01, w150D6Packet0028_volumes02, w150D6Packet0028_volumes03, w150D6Packet0028_volumes04, w150D6Packet0028_volumes05, w150D6Packet0028_volumes06, w150D6Packet0028_volumes07] <;> decide

def w150D6Packet0028 : List (ChamberPacket 5) := [w150D6Packet0028Packet]

theorem w150D6Packet0028_checked : w150D6Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0028_misc w150D6Packet0028_vertices_all_standard w150D6Packet0028_planes_all w150D6Packet0028_pairs_all w150D6Packet0028_volumes_all, rfl⟩

theorem w150D6Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0028) 32651735040000000000000 17523993600 = true := by decide +kernel


end Goldbach.DS7.Finite
