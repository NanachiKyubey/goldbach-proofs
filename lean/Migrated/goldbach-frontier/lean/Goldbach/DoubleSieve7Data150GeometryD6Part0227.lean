import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part055
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0227Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8824, 9072, 9112, 9152, 10656, 10784], 16⟩, [⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![560, 564, 564, 564, 672, 676], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![564, 564, 564, 564, 672, 672], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![556, 560, 568, 568, 672, 676], 1⟩, ⟨![552, 564, 564, 572, 672, 676], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 6, 7], ![0, 1, 8, 9, 10, 7], ![0, 1, 11, 6, 3, 5], ![0, 1, 11, 6, 5, 7], ![0, 1, 11, 9, 6, 7], ![0, 1, 11, 9, 10, 7], ![0, 1, 11, 5, 10, 7], ![0, 1, 11, 5, 12, 10], ![0, 13, 14, 2, 6, 7], ![0, 13, 8, 2, 6, 7], ![0, 13, 8, 9, 6, 7], ![0, 13, 8, 9, 10, 7], ![0, 15, 13, 8, 9, 10], ![0, 15, 1, 8, 9, 10], ![0, 15, 1, 11, 9, 10], ![0, 15, 1, 11, 12, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7644⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2280, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [3, 4, 5, 17], [6, 7, 8, 9, 10, 11, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2280, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1788⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5856, 0⟩⟩, [8, 9, 18], [10, 11, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6996, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩], ⟨19572, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩], ⟨16224, 0⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩], ⟨16224, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 4, 4, 4, 4], [8, 10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [10, 10, 3, 3, 3, 3, 4, 4, 4, 4], [11, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [12, 12, 12, 13, 13, 13, 13], [14, 14, 13, 13, 13, 13], [15, 13, 13, 13, 13], [13, 13, 13, 13], [16, 16, 16], [7, 7], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0328 w150MassD6Chunk0328_checked ⟨28, by decide⟩],
    161390602950985728260060282036149901348455975826354725441222130768557715507583459398026544745043764396474527500942180352⟩

theorem w150D6Packet0227_misc : w150D6Packet0227Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0227_vertices01 : sliceAll w150D6Packet0227Packet.geometry.vertices (fastVertexTest w150D6Packet0227Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0227_vertices02 : sliceAll w150D6Packet0227Packet.geometry.vertices (fastVertexTest w150D6Packet0227Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0227_vertices03 : sliceAll w150D6Packet0227Packet.geometry.vertices (fastVertexTest w150D6Packet0227Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0227_vertices04 : sliceAll w150D6Packet0227Packet.geometry.vertices (fastVertexTest w150D6Packet0227Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0227_vertices_all : sliceLedger w150D6Packet0227Packet.geometry.vertices (fastVertexTest w150D6Packet0227Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0227_vertices01, w150D6Packet0227_vertices02, w150D6Packet0227_vertices03, w150D6Packet0227_vertices04] <;> decide

theorem w150D6Packet0227_vertices_all_standard : sliceLedger w150D6Packet0227Packet.geometry.vertices (w150D6Packet0227Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0227_vertices_all

theorem w150D6Packet0227_planes01 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0227_planes02 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0227_planes03 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0227_planes04 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0227_planes05 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0227_planes06 : sliceAll w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 15 2 = true := by
  decide +kernel

theorem w150D6Packet0227_planes_all : sliceLedger w150D6Packet0227Packet.geometry.planes (fun G => G.check w150D6Packet0227Packet.geometry) 0 [3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0227_planes01, w150D6Packet0227_planes02, w150D6Packet0227_planes03, w150D6Packet0227_planes04, w150D6Packet0227_planes05, w150D6Packet0227_planes06] <;> decide

theorem w150D6Packet0227_pairs01 : sliceAll (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0227_pairs02 : sliceAll (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0227_pairs03 : sliceAll (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0227_pairs04 : sliceAll (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0227_pairs05 : sliceAll (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0227_pairs_all : sliceLedger (List.range w150D6Packet0227Packet.geometry.faces.length) w150D6Packet0227Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0227_pairs01, w150D6Packet0227_pairs02, w150D6Packet0227_pairs03, w150D6Packet0227_pairs04, w150D6Packet0227_pairs05] <;> decide

theorem w150D6Packet0227_volumes01 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes02 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes03 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes04 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes05 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes06 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes07 : sliceAll (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0227_volumes_all : sliceLedger (List.finRange w150D6Packet0227Packet.masses.length) (w150D6Packet0227Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0227_volumes01, w150D6Packet0227_volumes02, w150D6Packet0227_volumes03, w150D6Packet0227_volumes04, w150D6Packet0227_volumes05, w150D6Packet0227_volumes06, w150D6Packet0227_volumes07] <;> decide

def w150D6Packet0227 : List (ChamberPacket 5) := [w150D6Packet0227Packet]

theorem w150D6Packet0227_checked : w150D6Packet0227.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0227_misc w150D6Packet0227_vertices_all_standard w150D6Packet0227_planes_all w150D6Packet0227_pairs_all w150D6Packet0227_volumes_all, rfl⟩

theorem w150D6Packet0227_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0227) 32651735040000000000000 224640000 = true := by decide +kernel


end Goldbach.DS7.Finite
