import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part102
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0343Packet : ChamberPacket 5 :=
  ⟨⟨⟨![8964, 9540, 10596, 11352, 12132, 12216], 18⟩, [⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 562, 562, 660, 672, 676], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![554, 562, 562, 574, 672, 676], 1⟩, ⟨![464, 562, 562, 660, 676, 676], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![554, 562, 562, 570, 676, 676], 1⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 3, 8, 4, 5], ![0, 1, 3, 8, 9, 5], ![0, 1, 3, 10, 8, 9], ![0, 1, 3, 10, 11, 8], ![0, 1, 3, 11, 6, 4], ![0, 1, 3, 11, 8, 4], ![0, 1, 12, 7, 6, 4], ![0, 1, 12, 11, 6, 4], ![0, 1, 12, 11, 8, 4], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 6, 4], ![0, 13, 2, 7, 6, 4], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 6, 4], ![0, 13, 14, 15, 4, 5], ![0, 16, 3, 8, 4, 5], ![0, 16, 3, 8, 9, 5], ![0, 16, 3, 10, 8, 9], ![0, 16, 3, 10, 11, 8], ![0, 16, 3, 11, 6, 4], ![0, 16, 3, 11, 8, 4], ![0, 16, 14, 3, 4, 5], ![0, 16, 14, 3, 6, 4], ![0, 16, 14, 15, 4, 5], ![0, 16, 17, 8, 4, 5], ![0, 16, 17, 8, 9, 5], ![0, 16, 17, 15, 4, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 12, 15, 24], [1, 13, 16, 25]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [0, 1, 12, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨29304, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 27, 28], [12, 13, 14, 15, 16, 17, 24, 25, 26, 29]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨2021, 0⟩, ⟨2209, 0⟩, ⟨0, 0⟩, ⟨180, 0⟩], ⟨2582460, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨57388, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨54684, 0⟩⟩, [5, 20], [6, 21]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 90⟩], ⟨0, 6156⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 360⟩, ⟨0, 2021⟩, ⟨0, 2209⟩, ⟨0, 0⟩, ⟨3870, 0⟩], ⟨54900, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨26836, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨26836, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨79128, 0⟩⟩, [15, 16, 24, 25], [17, 26]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [18, 27], [19, 28]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 19200⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨51540, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨80040, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨43, 0⟩], ⟨0, 72060⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨30216, 0⟩⟩, [24, 25, 26], [27, 28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 8, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 11, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 9, 9, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [13, 13, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [14, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 1, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [1, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [0, 17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [18, 19, 19, 20, 20, 4, 4, 4, 21, 21, 21], [19, 19, 20, 20, 4, 4, 4, 21, 21, 21], [10, 22, 22, 4, 4, 4, 21, 21, 21], [22, 22, 4, 4, 4, 21, 21, 21], [23, 4, 4, 4, 21, 21, 21], [4, 4, 4, 21, 21, 21], [0, 17, 24, 24, 24], [17, 24, 24, 24], [24, 24, 24], [18, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0608 w150MassD6Chunk0608_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0609 w150MassD6Chunk0609_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0610 w150MassD6Chunk0610_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0611 w150MassD6Chunk0611_checked ⟨6, by decide⟩],
    161390602950985728260060282036118072660851465084627608246448374926881069693957683873012715428399040447049996345832112128⟩

theorem w150D6Packet0343_misc : w150D6Packet0343Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0343_vertices01 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0343_vertices02 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0343_vertices03 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0343_vertices04 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0343_vertices05 : sliceAll w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0343_vertices_all : sliceLedger w150D6Packet0343Packet.geometry.vertices (fastVertexTest w150D6Packet0343Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_vertices01, w150D6Packet0343_vertices02, w150D6Packet0343_vertices03, w150D6Packet0343_vertices04, w150D6Packet0343_vertices05] <;> decide

theorem w150D6Packet0343_vertices_all_standard : sliceLedger w150D6Packet0343Packet.geometry.vertices (w150D6Packet0343Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0343_vertices_all

theorem w150D6Packet0343_planes01 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes02 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes03 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes04 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes05 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes06 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes07 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes08 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0343_planes09 : sliceAll w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 24 1 = true := by
  decide +kernel

theorem w150D6Packet0343_planes_all : sliceLedger w150D6Packet0343Packet.geometry.planes (fun G => G.check w150D6Packet0343Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_planes01, w150D6Packet0343_planes02, w150D6Packet0343_planes03, w150D6Packet0343_planes04, w150D6Packet0343_planes05, w150D6Packet0343_planes06, w150D6Packet0343_planes07, w150D6Packet0343_planes08, w150D6Packet0343_planes09] <;> decide

theorem w150D6Packet0343_pairs01 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs02 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs03 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs04 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs05 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs06 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs07 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs08 : sliceAll (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0343_pairs_all : sliceLedger (List.range w150D6Packet0343Packet.geometry.faces.length) w150D6Packet0343Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_pairs01, w150D6Packet0343_pairs02, w150D6Packet0343_pairs03, w150D6Packet0343_pairs04, w150D6Packet0343_pairs05, w150D6Packet0343_pairs06, w150D6Packet0343_pairs07, w150D6Packet0343_pairs08] <;> decide

theorem w150D6Packet0343_volumes01 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes02 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes03 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes04 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes05 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes06 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes07 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes08 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes09 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes10 : sliceAll (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0343_volumes_all : sliceLedger (List.finRange w150D6Packet0343Packet.masses.length) (w150D6Packet0343Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0343_volumes01, w150D6Packet0343_volumes02, w150D6Packet0343_volumes03, w150D6Packet0343_volumes04, w150D6Packet0343_volumes05, w150D6Packet0343_volumes06, w150D6Packet0343_volumes07, w150D6Packet0343_volumes08, w150D6Packet0343_volumes09, w150D6Packet0343_volumes10] <;> decide

def w150D6Packet0343 : List (ChamberPacket 5) := [w150D6Packet0343Packet]

theorem w150D6Packet0343_checked : w150D6Packet0343.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0343_misc w150D6Packet0343_vertices_all_standard w150D6Packet0343_planes_all w150D6Packet0343_pairs_all w150D6Packet0343_volumes_all, rfl⟩

theorem w150D6Packet0343_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0343) 32651735040000000000000 26777088000 = true := by decide +kernel


end Goldbach.DS7.Finite
