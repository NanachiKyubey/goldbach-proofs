import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part024
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0102Packet : ChamberPacket 5 :=
  ⟨⟨⟨![15706, 15922, 16030, 16202, 16942, 19998], 28⟩, [⟨![2924, 2924, 2924, 2924, 2924, 3380], 5⟩, ⟨![524, 600, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 570, 570, 660, 676], 1⟩, ⟨![562, 562, 562, 578, 660, 676], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![554, 570, 570, 570, 660, 676], 1⟩, ⟨![558, 558, 570, 570, 660, 684], 1⟩, ⟨![562, 562, 600, 600, 600, 676], 1⟩, ⟨![562, 562, 562, 619, 619, 676], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![558, 558, 600, 600, 600, 684], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 566, 566, 566, 786], 1⟩, ⟨![550, 566, 566, 566, 566, 786], 1⟩, ⟨![558, 558, 558, 570, 570, 786], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![566, 566, 566, 566, 660, 676], 1⟩, ⟨![2814, 2814, 2814, 2814, 2814, 3930], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 9, 3, 4], ![0, 1, 8, 9, 4, 10], ![0, 1, 8, 7, 4, 10], ![0, 1, 8, 7, 11, 10], ![0, 1, 7, 4, 12, 10], ![0, 1, 7, 4, 5, 12], ![0, 1, 7, 11, 12, 10], ![0, 13, 7, 4, 12, 10], ![0, 13, 7, 4, 5, 12], ![0, 13, 7, 11, 12, 10], ![0, 13, 14, 15, 16, 17], ![0, 13, 14, 11, 12, 10], ![0, 13, 14, 15, 12, 10], ![0, 13, 14, 15, 16, 10], ![0, 18, 2, 3, 4, 5], ![0, 18, 2, 3, 6, 5], ![0, 18, 2, 7, 4, 5], ![0, 18, 13, 7, 4, 5], ![0, 19, 14, 15, 16, 17]], [
      ⟨⟨![⟨90, 0⟩, ⟨180, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨98, 0⟩], ⟨263160, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 90⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨0, 45⟩, ⟨94, 0⟩, ⟨94, 0⟩, ⟨37, 0⟩], ⟨131580, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 49⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 3, 4], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 57⟩, ⟨0, 57⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 37⟩], ⟨0, 131580⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [19, 20, 21, 22]⟩,
      ⟨⟨![⟨0, 114⟩, ⟨0, 114⟩, ⟨0, 389⟩, ⟨0, 389⟩, ⟨0, 389⟩], ⟨0, 815796⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩, ⟨37, 0⟩], ⟨131580, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 51⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 39⟩, ⟨0, 35⟩, ⟨0, 43⟩], ⟨0, 114036⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 63⟩, ⟨0, 55⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 184212⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 315⟩, ⟨0, 315⟩, ⟨0, 275⟩, ⟨0, 327⟩, ⟨0, 343⟩], ⟨0, 921060⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨993, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨469, 0⟩], ⟨1043868, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 969⟩, ⟨0, 2979⟩, ⟨871, 0⟩, ⟨0, 871⟩, ⟨0, 1407⟩], ⟨0, 3131604⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨0, 27⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 149124⟩⟩, [12, 13, 14], [15]⟩,
      ⟨⟨![⟨0, 969⟩, ⟨0, 969⟩, ⟨0, 1139⟩, ⟨0, 871⟩, ⟨0, 1407⟩], ⟨0, 3131604⟩⟩, [12, 13, 14], [16, 17, 18]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨67, 0⟩], ⟨149124, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22]⟩,
      ⟨⟨![⟨141, 0⟩, ⟨141, 0⟩, ⟨0, 134⟩, ⟨0, 134⟩, ⟨0, 134⟩], ⟨0, 70176⟩⟩, [12, 13, 14, 15, 16, 17, 18], [23]⟩,
      ⟨⟨![⟨0, 2397⟩, ⟨0, 2397⟩, ⟨2278, 0⟩, ⟨4020, 0⟩, ⟨536, 0⟩], ⟨1192992, 0⟩⟩, [15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 3876⟩, ⟨54213, 0⟩, ⟨0, 62645⟩, ⟨0, 3484⟩, ⟨0, 5628⟩], ⟨0, 12526416⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨50337, 0⟩, ⟨50337, 0⟩, ⟨0, 125290⟩, ⟨0, 6968⟩, ⟨0, 11256⟩], ⟨0, 25052832⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [19, 20], [21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [19, 20, 21], [22]⟩,
      ⟨⟨![⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 188⟩, ⟨0, 463⟩], ⟨0, 710532⟩⟩, [19, 20, 21, 22], [23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [7, 8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [8, 8, 3, 3, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [9, 9, 9, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [13, 14, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [14, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6], [15, 16, 17, 18, 18, 18, 19, 19, 19, 19, 20], [16, 17, 18, 18, 18, 19, 19, 19, 19, 20], [17, 18, 18, 18, 19, 19, 19, 19, 20], [21, 21, 21, 19, 19, 19, 19, 20], [22, 22, 19, 19, 19, 19, 20], [23, 19, 19, 19, 19, 20], [19, 19, 19, 19, 20], [24, 25, 26, 27], [25, 26, 27], [26, 27], [27], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0143 w150MassD6Chunk0143_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0144 w150MassD6Chunk0144_checked ⟨13, by decide⟩],
    161390602950985728260060282036213558722242144119034567232529977081494991147366576425442569985479297728766023255168385024⟩

theorem w150D6Packet0102_misc : w150D6Packet0102Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0102_vertices01 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0102_vertices02 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0102_vertices03 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0102_vertices04 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0102_vertices05 : sliceAll w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0102_vertices_all : sliceLedger w150D6Packet0102Packet.geometry.vertices (fastVertexTest w150D6Packet0102Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_vertices01, w150D6Packet0102_vertices02, w150D6Packet0102_vertices03, w150D6Packet0102_vertices04, w150D6Packet0102_vertices05] <;> decide

theorem w150D6Packet0102_vertices_all_standard : sliceLedger w150D6Packet0102Packet.geometry.vertices (w150D6Packet0102Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0102_vertices_all

theorem w150D6Packet0102_planes01 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes02 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes03 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes04 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes05 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes06 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes07 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes08 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes09 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0102_planes10 : sliceAll w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0102_planes_all : sliceLedger w150D6Packet0102Packet.geometry.planes (fun G => G.check w150D6Packet0102Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_planes01, w150D6Packet0102_planes02, w150D6Packet0102_planes03, w150D6Packet0102_planes04, w150D6Packet0102_planes05, w150D6Packet0102_planes06, w150D6Packet0102_planes07, w150D6Packet0102_planes08, w150D6Packet0102_planes09, w150D6Packet0102_planes10] <;> decide

theorem w150D6Packet0102_pairs01 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs02 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs03 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs04 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs05 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs06 : sliceAll (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0102_pairs_all : sliceLedger (List.range w150D6Packet0102Packet.geometry.faces.length) w150D6Packet0102Packet.pairTests 0 [4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_pairs01, w150D6Packet0102_pairs02, w150D6Packet0102_pairs03, w150D6Packet0102_pairs04, w150D6Packet0102_pairs05, w150D6Packet0102_pairs06] <;> decide

theorem w150D6Packet0102_volumes01 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes02 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes03 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes04 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes05 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes06 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes07 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes08 : sliceAll (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0102_volumes_all : sliceLedger (List.finRange w150D6Packet0102Packet.masses.length) (w150D6Packet0102Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0102_volumes01, w150D6Packet0102_volumes02, w150D6Packet0102_volumes03, w150D6Packet0102_volumes04, w150D6Packet0102_volumes05, w150D6Packet0102_volumes06, w150D6Packet0102_volumes07, w150D6Packet0102_volumes08] <;> decide

def w150D6Packet0102 : List (ChamberPacket 5) := [w150D6Packet0102Packet]

theorem w150D6Packet0102_checked : w150D6Packet0102.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0102_misc w150D6Packet0102_vertices_all_standard w150D6Packet0102_planes_all w150D6Packet0102_pairs_all w150D6Packet0102_volumes_all, rfl⟩

theorem w150D6Packet0102_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0102) 32651735040000000000000 400022078400 = true := by decide +kernel


end Goldbach.DS7.Finite
