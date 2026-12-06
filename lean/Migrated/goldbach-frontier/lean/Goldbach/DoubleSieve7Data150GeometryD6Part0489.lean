import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part138
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0489Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8364, 8508, 11772, 11932, 12016, 12208], 18⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![480, 480, 644, 660, 660, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![464, 464, 660, 668, 668, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![480, 488, 636, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 10, 1, 2, 3], ![0, 9, 10, 1, 8, 3], ![0, 9, 10, 11, 8, 3], ![0, 9, 10, 11, 12, 3], ![0, 9, 10, 13, 2, 3], ![0, 9, 10, 13, 12, 3], ![0, 9, 14, 10, 1, 8], ![0, 9, 14, 10, 11, 8], ![0, 9, 14, 15, 11, 8], ![0, 10, 1, 2, 3, 5], ![0, 10, 1, 2, 7, 5], ![0, 10, 1, 8, 3, 5], ![0, 10, 11, 8, 3, 5], ![0, 10, 11, 12, 3, 5], ![0, 10, 11, 12, 16, 5], ![0, 10, 13, 2, 3, 5], ![0, 10, 13, 2, 7, 5], ![0, 10, 13, 17, 7, 5], ![0, 10, 13, 17, 16, 5], ![0, 10, 13, 12, 3, 5], ![0, 10, 13, 12, 16, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨4080, 0⟩⟩, [0, 13, 19], [1, 2, 14, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨4692, 0⟩⟩, [0, 1, 2, 4, 13, 14], [3, 5, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨1980, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨708, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2892⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4692, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨4080, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 1092⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4692⟩⟩, [6, 7, 16, 17, 18], [8, 9, 19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1800, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨5400, 0⟩⟩, [10, 21], [11, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7380, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 3372⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 9⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 12756⟩⟩, [13, 14, 15], [19, 20, 21, 22, 23, 24]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 11436⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩], ⟨14880, 0⟩⟩, [17, 23], [18, 24]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩], ⟨13560, 0⟩⟩, [19, 20], [21, 22]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1320, 0⟩⟩, [19, 20], [23, 24]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 4080⟩⟩, [21, 22], [23, 24]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [12, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [0, 1, 14, 14, 14, 15, 15, 15, 15, 15, 15], [1, 14, 14, 14, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15], [16, 16, 10, 10, 10, 10, 10, 10], [17, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [0, 18, 18, 19, 19], [18, 18, 19, 19], [12, 20, 20], [20, 20], [17], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨37, by decide⟩],
    161390602950985728260058146049113980437899296408015932285041773474231424857621252418947837130781154777227266638770864128⟩

theorem w150D6Packet0489_misc : w150D6Packet0489Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0489_vertices01 : sliceAll w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0489_vertices02 : sliceAll w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0489_vertices03 : sliceAll w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0489_vertices04 : sliceAll w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0489_vertices05 : sliceAll w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0489_vertices_all : sliceLedger w150D6Packet0489Packet.geometry.vertices (fastVertexTest w150D6Packet0489Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0489_vertices01, w150D6Packet0489_vertices02, w150D6Packet0489_vertices03, w150D6Packet0489_vertices04, w150D6Packet0489_vertices05] <;> decide

theorem w150D6Packet0489_vertices_all_standard : sliceLedger w150D6Packet0489Packet.geometry.vertices (w150D6Packet0489Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0489_vertices_all

theorem w150D6Packet0489_planes01 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes02 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes03 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes04 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes05 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes06 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes07 : sliceAll w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0489_planes_all : sliceLedger w150D6Packet0489Packet.geometry.planes (fun G => G.check w150D6Packet0489Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0489_planes01, w150D6Packet0489_planes02, w150D6Packet0489_planes03, w150D6Packet0489_planes04, w150D6Packet0489_planes05, w150D6Packet0489_planes06, w150D6Packet0489_planes07] <;> decide

theorem w150D6Packet0489_pairs01 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs02 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs03 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs04 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs05 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs06 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs07 : sliceAll (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 24 1 = true := by
  decide +kernel

theorem w150D6Packet0489_pairs_all : sliceLedger (List.range w150D6Packet0489Packet.geometry.faces.length) w150D6Packet0489Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0489_pairs01, w150D6Packet0489_pairs02, w150D6Packet0489_pairs03, w150D6Packet0489_pairs04, w150D6Packet0489_pairs05, w150D6Packet0489_pairs06, w150D6Packet0489_pairs07] <;> decide

theorem w150D6Packet0489_volumes01 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes02 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes03 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes04 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes05 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes06 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes07 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes08 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes09 : sliceAll (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0489_volumes_all : sliceLedger (List.finRange w150D6Packet0489Packet.masses.length) (w150D6Packet0489Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0489_volumes01, w150D6Packet0489_volumes02, w150D6Packet0489_volumes03, w150D6Packet0489_volumes04, w150D6Packet0489_volumes05, w150D6Packet0489_volumes06, w150D6Packet0489_volumes07, w150D6Packet0489_volumes08, w150D6Packet0489_volumes09] <;> decide

def w150D6Packet0489 : List (ChamberPacket 5) := [w150D6Packet0489Packet]

theorem w150D6Packet0489_checked : w150D6Packet0489.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0489_misc w150D6Packet0489_vertices_all_standard w150D6Packet0489_planes_all w150D6Packet0489_pairs_all w150D6Packet0489_volumes_all, rfl⟩

theorem w150D6Packet0489_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0489) 32651735040000000000000 1072742400 = true := by decide +kernel


end Goldbach.DS7.Finite
