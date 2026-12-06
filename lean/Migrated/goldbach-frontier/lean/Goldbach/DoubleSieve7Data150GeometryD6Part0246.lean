import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part061
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0246Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10420, 12252, 13144, 13590, 14664, 15130], 22⟩, [⟨![1368, 1796, 1796, 1796, 2016, 2028], 3⟩, ⟨![456, 570, 570, 570, 660, 774], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 564, 564, 660, 672, 684], 1⟩, ⟨![552, 564, 564, 564, 672, 684], 1⟩, ⟨![456, 564, 564, 564, 672, 780], 1⟩, ⟨![456, 600, 600, 600, 668, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![456, 600, 600, 600, 660, 684], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![456, 570, 570, 660, 668, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![456, 568, 568, 660, 672, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![548, 568, 568, 568, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 7, 3, 6], ![0, 4, 5, 9, 10, 11], ![0, 4, 5, 9, 10, 12], ![0, 4, 5, 9, 13, 12], ![0, 4, 9, 10, 12, 14], ![0, 4, 9, 13, 12, 14], ![0, 4, 9, 13, 15, 14], ![0, 16, 1, 2, 4, 5], ![0, 16, 4, 5, 10, 11], ![0, 16, 4, 5, 10, 12], ![0, 16, 4, 10, 12, 14], ![0, 16, 1, 4, 5, 11], ![0, 17, 4, 5, 13, 12], ![0, 17, 4, 13, 12, 14], ![0, 17, 4, 13, 15, 14], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 3, 6, 5], ![0, 17, 2, 7, 3, 6], ![0, 17, 16, 2, 4, 5], ![0, 17, 16, 4, 5, 12], ![0, 17, 16, 4, 12, 14], ![0, 17, 18, 2, 3, 4], ![0, 17, 18, 2, 7, 3], ![0, 17, 18, 4, 15, 14], ![0, 17, 18, 16, 2, 7], ![0, 17, 18, 16, 19, 7], ![0, 17, 18, 16, 2, 4], ![0, 17, 18, 16, 4, 14]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨172, 0⟩], ⟨72480, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨172, 0⟩], ⟨72480, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 26⟩, ⟨172, 0⟩], ⟨60624, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨52, 0⟩, ⟨3, 0⟩], ⟨99000, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 18120⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨26, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [0, 1, 2, 3], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [4, 11], [5, 6, 12]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [4, 5, 6, 11, 12, 15, 22], [7, 8, 9, 13, 16, 17, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6060⟩⟩, [4, 5, 6, 7, 8, 9, 15, 16, 17, 26], [10, 11, 12, 13, 14, 21, 22, 23, 29, 30]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [4, 5, 6, 7, 8, 9], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨113796, 0⟩⟩, [5, 7], [6, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨113796, 0⟩⟩, [8, 16], [9, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨4, 0⟩, ⟨0, 185⟩], ⟨0, 70440⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨387, 0⟩, ⟨387, 0⟩, ⟨0, 0⟩, ⟨0, 1849⟩], ⟨0, 795576⟩⟩, [10], [14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 129⟩, ⟨0, 43⟩], ⟨0, 313932⟩⟩, [11, 12, 13], [14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 6516⟩⟩, [15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 46⟩, ⟨0, 44⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 79452⟩⟩, [15, 16, 17], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 23⟩, ⟨0, 25⟩, ⟨0, 24⟩, ⟨0, 8⟩], ⟨0, 59424⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨10992, 0⟩⟩, [18, 19, 24], [20, 25]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨7428, 0⟩⟩, [18, 19, 20, 24, 25], [21, 22, 23, 29, 30]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨23, 0⟩, ⟨25, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [18, 19, 20], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨129, 0⟩, ⟨43, 0⟩], ⟨313932, 0⟩⟩, [21, 29], [22, 23, 30]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨46, 0⟩], ⟨40404, 0⟩⟩, [21, 22, 23], [24, 25, 26, 27, 28, 29, 30]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨6516, 0⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨23, 0⟩], ⟨70416, 0⟩⟩, [24, 25], [27, 28]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 26484⟩⟩, [26], [27, 28]⟩,
      ⟨⟨![⟨78, 0⟩, ⟨72, 0⟩, ⟨72, 0⟩, ⟨72, 0⟩, ⟨115, 0⟩], ⟨242160, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 46⟩], ⟨0, 40404⟩⟩, [27, 28], [29, 30]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 12, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [6, 7, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [7, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14], [7, 7, 16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [11, 16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [16, 16, 16, 8, 8, 8, 17, 17, 17, 17, 17, 17, 17], [18, 19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [20, 20, 20, 21, 21, 21, 21, 21, 21, 21], [22, 22, 23, 23, 23, 23, 23, 23, 23], [7, 23, 23, 23, 23, 23, 23, 23], [23, 23, 23, 23, 23, 23, 23], [19, 24, 25, 25, 20, 20], [24, 25, 25, 20, 20], [26, 26, 8, 8], [27, 28, 28], [28, 28], [22], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0361 w150MassD6Chunk0361_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0362 w150MassD6Chunk0362_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0363 w150MassD6Chunk0363_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0364 w150MassD6Chunk0364_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725552762985917294926089314278077153311264657109588504991055311850700800⟩

theorem w150D6Packet0246_misc : w150D6Packet0246Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0246_vertices01 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0246_vertices02 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0246_vertices03 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0246_vertices04 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0246_vertices05 : sliceAll w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0246_vertices_all : sliceLedger w150D6Packet0246Packet.geometry.vertices (fastVertexTest w150D6Packet0246Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_vertices01, w150D6Packet0246_vertices02, w150D6Packet0246_vertices03, w150D6Packet0246_vertices04, w150D6Packet0246_vertices05] <;> decide

theorem w150D6Packet0246_vertices_all_standard : sliceLedger w150D6Packet0246Packet.geometry.vertices (w150D6Packet0246Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0246_vertices_all

theorem w150D6Packet0246_planes01 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes02 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes03 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes04 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes05 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes06 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes07 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes08 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes09 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0246_planes10 : sliceAll w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0246_planes_all : sliceLedger w150D6Packet0246Packet.geometry.planes (fun G => G.check w150D6Packet0246Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_planes01, w150D6Packet0246_planes02, w150D6Packet0246_planes03, w150D6Packet0246_planes04, w150D6Packet0246_planes05, w150D6Packet0246_planes06, w150D6Packet0246_planes07, w150D6Packet0246_planes08, w150D6Packet0246_planes09, w150D6Packet0246_planes10] <;> decide

theorem w150D6Packet0246_pairs01 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs02 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs03 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs04 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs05 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs06 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs07 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs08 : sliceAll (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 28 3 = true := by
  decide +kernel

theorem w150D6Packet0246_pairs_all : sliceLedger (List.range w150D6Packet0246Packet.geometry.faces.length) w150D6Packet0246Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_pairs01, w150D6Packet0246_pairs02, w150D6Packet0246_pairs03, w150D6Packet0246_pairs04, w150D6Packet0246_pairs05, w150D6Packet0246_pairs06, w150D6Packet0246_pairs07, w150D6Packet0246_pairs08] <;> decide

theorem w150D6Packet0246_volumes01 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes02 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes03 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes04 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes05 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes06 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes07 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes08 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes09 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes10 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes11 : sliceAll (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0246_volumes_all : sliceLedger (List.finRange w150D6Packet0246Packet.masses.length) (w150D6Packet0246Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0246_volumes01, w150D6Packet0246_volumes02, w150D6Packet0246_volumes03, w150D6Packet0246_volumes04, w150D6Packet0246_volumes05, w150D6Packet0246_volumes06, w150D6Packet0246_volumes07, w150D6Packet0246_volumes08, w150D6Packet0246_volumes09, w150D6Packet0246_volumes10, w150D6Packet0246_volumes11] <;> decide

def w150D6Packet0246 : List (ChamberPacket 5) := [w150D6Packet0246Packet]

theorem w150D6Packet0246_checked : w150D6Packet0246.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0246_misc w150D6Packet0246_vertices_all_standard w150D6Packet0246_planes_all w150D6Packet0246_pairs_all w150D6Packet0246_volumes_all, rfl⟩

theorem w150D6Packet0246_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0246) 32651735040000000000000 1772666860800 = true := by decide +kernel


end Goldbach.DS7.Finite
