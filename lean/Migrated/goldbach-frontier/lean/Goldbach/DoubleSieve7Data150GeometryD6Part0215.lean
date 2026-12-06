import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part047
import Goldbach.DoubleSieve7Data150MassD6Part048
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0215Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9180, 11192, 12192, 12692, 13260, 13484], 20⟩, [⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 600, 600, 600, 672, 672], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 11, 3, 4, 5], ![0, 1, 11, 3, 6, 5], ![0, 1, 11, 12, 4, 5], ![0, 1, 11, 12, 10, 5], ![0, 1, 11, 9, 6, 5], ![0, 1, 11, 9, 10, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 5], ![0, 13, 2, 7, 6, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 5], ![0, 13, 14, 15, 4, 5], ![0, 16, 11, 3, 4, 5], ![0, 16, 11, 3, 6, 5], ![0, 16, 11, 12, 4, 5], ![0, 16, 11, 12, 10, 5], ![0, 16, 11, 9, 6, 5], ![0, 16, 11, 9, 10, 5], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 5], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 12, 4, 5], ![0, 16, 17, 12, 10, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨39, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17784, 0⟩⟩, [0, 6, 12, 15, 18, 24], [1, 7, 13, 16, 19, 25]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨17784, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 2, 6, 7, 8, 18, 19, 20, 27], [3, 4, 5, 9, 10, 11, 21, 22, 23, 28]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨44, 0⟩, ⟨44, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩], ⟨133128, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩], ⟨114192, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨38448, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩], ⟨114192, 0⟩⟩, [4, 10, 22], [5, 11, 23]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨44, 0⟩, ⟨46, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨133128, 0⟩⟩, [6, 7, 18, 19], [8, 9, 20, 21]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 14⟩, ⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 38448⟩⟩, [8, 9, 20, 21], [10, 11, 22, 23]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨15, 0⟩, ⟨14, 0⟩], ⟨42052, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 39⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 47484⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨14, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨28548, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨42, 0⟩, ⟨44, 0⟩, ⟨43, 0⟩, ⟨42, 0⟩], ⟨126156, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 9, 9, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 2, 2, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [1, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [0, 13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [0, 9, 9, 2, 2, 4, 4, 4, 14, 14, 14], [9, 9, 2, 2, 4, 4, 4, 14, 14, 14], [2, 10, 10, 4, 4, 4, 14, 14, 14], [10, 10, 4, 4, 4, 14, 14, 14], [8, 4, 4, 4, 14, 14, 14], [4, 4, 4, 14, 14, 14], [0, 13, 15, 15, 15], [13, 15, 15, 15], [15, 15, 15], [2, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0280 w150MassD6Chunk0280_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0281 w150MassD6Chunk0281_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0282 w150MassD6Chunk0282_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0283 w150MassD6Chunk0283_checked ⟨1, by decide⟩],
    161390602950985728260060282036149901348455975827241599899440851495318204211483543338922881992082374564385585762041593856⟩

theorem w150D6Packet0215_misc : w150D6Packet0215Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0215_vertices01 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0215_vertices02 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0215_vertices03 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0215_vertices04 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0215_vertices05 : sliceAll w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0215_vertices_all : sliceLedger w150D6Packet0215Packet.geometry.vertices (fastVertexTest w150D6Packet0215Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_vertices01, w150D6Packet0215_vertices02, w150D6Packet0215_vertices03, w150D6Packet0215_vertices04, w150D6Packet0215_vertices05] <;> decide

theorem w150D6Packet0215_vertices_all_standard : sliceLedger w150D6Packet0215Packet.geometry.vertices (w150D6Packet0215Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0215_vertices_all

theorem w150D6Packet0215_planes01 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0215_planes02 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0215_planes03 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0215_planes04 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0215_planes05 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0215_planes06 : sliceAll w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 15 1 = true := by
  decide +kernel

theorem w150D6Packet0215_planes_all : sliceLedger w150D6Packet0215Packet.geometry.planes (fun G => G.check w150D6Packet0215Packet.geometry) 0 [3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_planes01, w150D6Packet0215_planes02, w150D6Packet0215_planes03, w150D6Packet0215_planes04, w150D6Packet0215_planes05, w150D6Packet0215_planes06] <;> decide

theorem w150D6Packet0215_pairs01 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs02 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs03 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs04 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs05 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs06 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs07 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs08 : sliceAll (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0215_pairs_all : sliceLedger (List.range w150D6Packet0215Packet.geometry.faces.length) w150D6Packet0215Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_pairs01, w150D6Packet0215_pairs02, w150D6Packet0215_pairs03, w150D6Packet0215_pairs04, w150D6Packet0215_pairs05, w150D6Packet0215_pairs06, w150D6Packet0215_pairs07, w150D6Packet0215_pairs08] <;> decide

theorem w150D6Packet0215_volumes01 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes02 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes03 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes04 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes05 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes06 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes07 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes08 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes09 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes10 : sliceAll (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0215_volumes_all : sliceLedger (List.finRange w150D6Packet0215Packet.masses.length) (w150D6Packet0215Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0215_volumes01, w150D6Packet0215_volumes02, w150D6Packet0215_volumes03, w150D6Packet0215_volumes04, w150D6Packet0215_volumes05, w150D6Packet0215_volumes06, w150D6Packet0215_volumes07, w150D6Packet0215_volumes08, w150D6Packet0215_volumes09, w150D6Packet0215_volumes10] <;> decide

def w150D6Packet0215 : List (ChamberPacket 5) := [w150D6Packet0215Packet]

theorem w150D6Packet0215_checked : w150D6Packet0215.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0215_misc w150D6Packet0215_vertices_all_standard w150D6Packet0215_planes_all w150D6Packet0215_pairs_all w150D6Packet0215_volumes_all, rfl⟩

theorem w150D6Packet0215_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0215) 32651735040000000000000 25266662400 = true := by decide +kernel


end Goldbach.DS7.Finite
