import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part046
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0208Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8214, 8382, 9762, 9930, 10608, 10704], 16⟩, [⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 5, 7], ![0, 8, 9, 10, 11, 12], ![0, 8, 6, 10, 11, 12], ![0, 8, 6, 5, 11, 12], ![0, 8, 6, 5, 7, 12], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 11], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 6, 5, 11], ![0, 13, 14, 6, 10, 11], ![0, 13, 6, 10, 11, 12], ![0, 13, 6, 5, 11, 12], ![0, 13, 6, 5, 7, 12], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 6, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 8, 9, 10, 17], [1, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 8, 9, 10, 11, 12, 13, 17, 18], [2, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨22284, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨16836, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2916, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨1, 0⟩], ⟨1464, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 7776⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨7, 0⟩], ⟨13260, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩], ⟨0, 9420⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 27⟩], ⟨0, 47484⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨33660, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨15180, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 11⟩], ⟨0, 33528⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨18540, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 25⟩], ⟨0, 42768⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [10, 10, 0, 0, 1, 1, 1, 11, 11, 11], [0, 12, 12, 1, 1, 1, 11, 11, 11], [12, 12, 1, 1, 1, 11, 11, 11], [13, 1, 1, 1, 11, 11, 11], [1, 1, 1, 11, 11, 11], [14, 14, 15, 15, 15], [16, 15, 15, 15], [15, 15, 15], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0276 w150MassD6Chunk0276_checked ⟨9, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540538522092181032127050601423790210066526137873334272⟩

theorem w150D6Packet0208_misc : w150D6Packet0208Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0208_vertices01 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0208_vertices02 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0208_vertices03 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0208_vertices04 : sliceAll w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0208_vertices_all : sliceLedger w150D6Packet0208Packet.geometry.vertices (fastVertexTest w150D6Packet0208Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_vertices01, w150D6Packet0208_vertices02, w150D6Packet0208_vertices03, w150D6Packet0208_vertices04] <;> decide

theorem w150D6Packet0208_vertices_all_standard : sliceLedger w150D6Packet0208Packet.geometry.vertices (w150D6Packet0208Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0208_vertices_all

theorem w150D6Packet0208_planes01 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0208_planes02 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0208_planes03 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0208_planes04 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0208_planes05 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0208_planes06 : sliceAll w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0208_planes_all : sliceLedger w150D6Packet0208Packet.geometry.planes (fun G => G.check w150D6Packet0208Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_planes01, w150D6Packet0208_planes02, w150D6Packet0208_planes03, w150D6Packet0208_planes04, w150D6Packet0208_planes05, w150D6Packet0208_planes06] <;> decide

theorem w150D6Packet0208_pairs01 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0208_pairs02 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0208_pairs03 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0208_pairs04 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0208_pairs05 : sliceAll (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0208_pairs_all : sliceLedger (List.range w150D6Packet0208Packet.geometry.faces.length) w150D6Packet0208Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_pairs01, w150D6Packet0208_pairs02, w150D6Packet0208_pairs03, w150D6Packet0208_pairs04, w150D6Packet0208_pairs05] <;> decide

theorem w150D6Packet0208_volumes01 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes02 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes03 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes04 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes05 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes06 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes07 : sliceAll (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0208_volumes_all : sliceLedger (List.finRange w150D6Packet0208Packet.masses.length) (w150D6Packet0208Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0208_volumes01, w150D6Packet0208_volumes02, w150D6Packet0208_volumes03, w150D6Packet0208_volumes04, w150D6Packet0208_volumes05, w150D6Packet0208_volumes06, w150D6Packet0208_volumes07] <;> decide

def w150D6Packet0208 : List (ChamberPacket 5) := [w150D6Packet0208Packet]

theorem w150D6Packet0208_checked : w150D6Packet0208.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0208_misc w150D6Packet0208_vertices_all_standard w150D6Packet0208_planes_all w150D6Packet0208_pairs_all w150D6Packet0208_volumes_all, rfl⟩

theorem w150D6Packet0208_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0208) 32651735040000000000000 18307814400 = true := by decide +kernel


end Goldbach.DS7.Finite
