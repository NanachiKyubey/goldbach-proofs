import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part104
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0348Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8200, 8232, 9688, 9848, 10784, 10848], 16⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![558, 558, 566, 570, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![558, 558, 566, 566, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 3, 7, 8], ![0, 1, 6, 3, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 3, 7, 8], ![0, 9, 6, 3, 8, 5], ![0, 9, 10, 11, 6, 8], ![0, 9, 10, 11, 12, 8], ![0, 9, 10, 6, 7, 8], ![0, 9, 11, 6, 4, 5], ![0, 9, 11, 6, 8, 5], ![0, 9, 11, 4, 13, 14], ![0, 9, 11, 4, 14, 5], ![0, 9, 11, 12, 8, 5], ![0, 9, 11, 12, 14, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 9, 3, 4, 5], ![0, 15, 9, 4, 13, 14], ![0, 15, 9, 4, 14, 5]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩, ⟨0, 45⟩], ⟨0, 79128⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 16], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 52452⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨51540, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 19200⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [4, 5, 6, 17], [10, 11, 12, 13, 14, 15, 18, 19]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 51540⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1352, 0⟩⟩, [7, 10, 11], [8, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 54684⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨45, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 6156⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨57388, 0⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨86, 0⟩], ⟨3452, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8], [10, 11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [11, 12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [12, 12, 12, 12, 12, 12, 8, 8, 8, 8], [13, 14, 14, 10, 10, 8, 8, 8, 8], [14, 14, 10, 10, 8, 8, 8, 8], [15, 16, 16, 8, 8, 8, 8], [16, 16, 8, 8, 8, 8], [17, 8, 8, 8, 8], [8, 8, 8, 8], [1, 1, 1], [7, 7], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0619 w150MassD6Chunk0619_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0620 w150MassD6Chunk0620_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0621 w150MassD6Chunk0621_checked ⟨6, by decide⟩],
    161390602950985728260060282036118072660851465084624157373274979644987352316026545360286489873912955253772415083720212480⟩

theorem w150D6Packet0348_misc : w150D6Packet0348Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0348_vertices01 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0348_vertices02 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0348_vertices03 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0348_vertices04 : sliceAll w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0348_vertices_all : sliceLedger w150D6Packet0348Packet.geometry.vertices (fastVertexTest w150D6Packet0348Packet witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_vertices01, w150D6Packet0348_vertices02, w150D6Packet0348_vertices03, w150D6Packet0348_vertices04] <;> decide

theorem w150D6Packet0348_vertices_all_standard : sliceLedger w150D6Packet0348Packet.geometry.vertices (w150D6Packet0348Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0348_vertices_all

theorem w150D6Packet0348_planes01 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes02 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes03 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes04 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes05 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes06 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0348_planes07 : sliceAll w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 18 1 = true := by
  decide +kernel

theorem w150D6Packet0348_planes_all : sliceLedger w150D6Packet0348Packet.geometry.planes (fun G => G.check w150D6Packet0348Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_planes01, w150D6Packet0348_planes02, w150D6Packet0348_planes03, w150D6Packet0348_planes04, w150D6Packet0348_planes05, w150D6Packet0348_planes06, w150D6Packet0348_planes07] <;> decide

theorem w150D6Packet0348_pairs01 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0348_pairs02 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0348_pairs03 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0348_pairs04 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0348_pairs05 : sliceAll (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0348_pairs_all : sliceLedger (List.range w150D6Packet0348Packet.geometry.faces.length) w150D6Packet0348Packet.pairTests 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_pairs01, w150D6Packet0348_pairs02, w150D6Packet0348_pairs03, w150D6Packet0348_pairs04, w150D6Packet0348_pairs05] <;> decide

theorem w150D6Packet0348_volumes01 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes02 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes03 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes04 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes05 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes06 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes07 : sliceAll (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 2 = true := by
  decide +kernel

theorem w150D6Packet0348_volumes_all : sliceLedger (List.finRange w150D6Packet0348Packet.masses.length) (w150D6Packet0348Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0348_volumes01, w150D6Packet0348_volumes02, w150D6Packet0348_volumes03, w150D6Packet0348_volumes04, w150D6Packet0348_volumes05, w150D6Packet0348_volumes06, w150D6Packet0348_volumes07] <;> decide

def w150D6Packet0348 : List (ChamberPacket 5) := [w150D6Packet0348Packet]

theorem w150D6Packet0348_checked : w150D6Packet0348.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0348_misc w150D6Packet0348_vertices_all_standard w150D6Packet0348_planes_all w150D6Packet0348_pairs_all w150D6Packet0348_volumes_all, rfl⟩

theorem w150D6Packet0348_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0348) 32651735040000000000000 1640448000 = true := by decide +kernel


end Goldbach.DS7.Finite
