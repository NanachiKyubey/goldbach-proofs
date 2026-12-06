import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part137
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0484Packet : ChamberPacket 5 :=
  ⟨⟨⟨![7328, 8344, 9800, 10592, 10688, 10848], 16⟩, [⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 566, 566, 668, 668, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 564, 564, 668, 672, 676], 1⟩, ⟨![464, 564, 564, 660, 672, 676], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 2, 7, 6], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 1, 3, 4], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 11, 12, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 4, 7], ![0, 10, 1, 8, 2, 7], ![0, 10, 13, 2, 3, 4], ![0, 10, 13, 2, 4, 7], ![0, 10, 13, 11, 3, 4], ![0, 10, 13, 11, 12, 4], ![0, 10, 13, 12, 4, 7], ![0, 10, 13, 12, 14, 7], ![0, 10, 15, 8, 2, 7], ![0, 10, 15, 13, 2, 7], ![0, 10, 15, 13, 14, 7]], [
      ⟨⟨![⟨0, 4⟩, ⟨92, 0⟩, ⟨88, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨130116, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 131580⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 23⟩, ⟨0, 22⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 40284⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 112884⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 43632⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3372, 0⟩⟩, [5, 8, 9, 10, 17], [6, 7, 11, 12, 13, 14, 15, 16, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2712, 0⟩⟩, [6, 11, 12, 13, 18], [7, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 46⟩], ⟨0, 118284⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 47⟩, ⟨0, 46⟩], ⟨0, 136980⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 16⟩, ⟨0, 8⟩], ⟨0, 43200⟩⟩, [8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 46⟩, ⟨0, 50⟩, ⟨0, 48⟩, ⟨0, 48⟩], ⟨0, 121656⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨71, 0⟩], ⟨124560, 0⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 70176⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 23⟩], ⟨0, 59472⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 69⟩, ⟨0, 75⟩, ⟨0, 72⟩, ⟨0, 28⟩], ⟨0, 150864⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 6, 6, 6, 6, 6, 6, 10, 10, 10], [9, 6, 6, 6, 6, 6, 6, 10, 10, 10], [6, 6, 6, 6, 6, 6, 10, 10, 10], [11, 12, 12, 7, 7, 13, 13, 13], [12, 12, 7, 7, 13, 13, 13], [7, 14, 14, 13, 13, 13], [14, 14, 13, 13, 13], [15, 13, 13, 13], [13, 13, 13], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0818 w150MassD6Chunk0818_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0819 w150MassD6Chunk0819_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0820 w150MassD6Chunk0820_checked ⟨4, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215168756125139312549116269868226277936260164166476722608275456⟩

theorem w150D6Packet0484_misc : w150D6Packet0484Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0484_vertices01 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0484_vertices02 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0484_vertices03 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0484_vertices04 : sliceAll w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0484_vertices_all : sliceLedger w150D6Packet0484Packet.geometry.vertices (fastVertexTest w150D6Packet0484Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_vertices01, w150D6Packet0484_vertices02, w150D6Packet0484_vertices03, w150D6Packet0484_vertices04] <;> decide

theorem w150D6Packet0484_vertices_all_standard : sliceLedger w150D6Packet0484Packet.geometry.vertices (w150D6Packet0484Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0484_vertices_all

theorem w150D6Packet0484_planes01 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0484_planes02 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0484_planes03 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0484_planes04 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0484_planes05 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0484_planes06 : sliceAll w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0484_planes_all : sliceLedger w150D6Packet0484Packet.geometry.planes (fun G => G.check w150D6Packet0484Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_planes01, w150D6Packet0484_planes02, w150D6Packet0484_planes03, w150D6Packet0484_planes04, w150D6Packet0484_planes05, w150D6Packet0484_planes06] <;> decide

theorem w150D6Packet0484_pairs01 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0484_pairs02 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0484_pairs03 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0484_pairs04 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0484_pairs05 : sliceAll (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0484_pairs_all : sliceLedger (List.range w150D6Packet0484Packet.geometry.faces.length) w150D6Packet0484Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_pairs01, w150D6Packet0484_pairs02, w150D6Packet0484_pairs03, w150D6Packet0484_pairs04, w150D6Packet0484_pairs05] <;> decide

theorem w150D6Packet0484_volumes01 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes02 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes03 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes04 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes05 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes06 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes07 : sliceAll (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0484_volumes_all : sliceLedger (List.finRange w150D6Packet0484Packet.masses.length) (w150D6Packet0484Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0484_volumes01, w150D6Packet0484_volumes02, w150D6Packet0484_volumes03, w150D6Packet0484_volumes04, w150D6Packet0484_volumes05, w150D6Packet0484_volumes06, w150D6Packet0484_volumes07] <;> decide

def w150D6Packet0484 : List (ChamberPacket 5) := [w150D6Packet0484Packet]

theorem w150D6Packet0484_checked : w150D6Packet0484.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0484_misc w150D6Packet0484_vertices_all_standard w150D6Packet0484_planes_all w150D6Packet0484_pairs_all w150D6Packet0484_volumes_all, rfl⟩

theorem w150D6Packet0484_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0484) 32651735040000000000000 3347251200 = true := by decide +kernel


end Goldbach.DS7.Finite
