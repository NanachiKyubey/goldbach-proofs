import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part090
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0325Packet : ChamberPacket 5 :=
  ⟨⟨⟨![11042, 11610, 11686, 13018, 14836, 17008], 22⟩, [⟨![513, 513, 513, 603, 672, 786], 1⟩, ⟨![456, 558, 558, 570, 672, 786], 1⟩, ⟨![456, 558, 558, 566, 676, 786], 1⟩, ⟨![507, 507, 515, 609, 676, 786], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![464, 550, 558, 566, 676, 786], 1⟩, ⟨![503, 511, 511, 613, 676, 786], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![507, 507, 519, 609, 672, 786], 1⟩, ⟨![468, 546, 558, 570, 672, 786], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![501, 513, 513, 615, 672, 786], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![480, 546, 546, 570, 672, 786], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 592, 672, 764], 1⟩, ⟨![511, 511, 511, 605, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 4, 9, 5], ![0, 1, 8, 4, 10, 9], ![0, 1, 11, 6, 3, 4], ![0, 1, 11, 6, 7, 4], ![0, 1, 11, 8, 3, 4], ![0, 1, 11, 8, 4, 10], ![0, 1, 11, 7, 4, 10], ![0, 1, 11, 7, 12, 10], ![0, 13, 1, 2, 4, 5], ![0, 13, 1, 2, 7, 4], ![0, 13, 1, 4, 9, 5], ![0, 13, 1, 4, 10, 9], ![0, 13, 1, 7, 4, 10], ![0, 13, 1, 7, 12, 10], ![0, 13, 14, 1, 2, 5], ![0, 13, 14, 1, 9, 5], ![0, 13, 14, 15, 2, 5], ![0, 13, 16, 1, 10, 9], ![0, 13, 16, 1, 12, 10], ![0, 13, 16, 14, 1, 9], ![0, 17, 2, 3, 4, 5], ![0, 17, 2, 6, 3, 4], ![0, 17, 2, 6, 7, 4], ![0, 17, 13, 2, 4, 5], ![0, 17, 13, 2, 7, 4], ![0, 17, 13, 15, 2, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 17⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨60792, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 1188⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 13512⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨55, 0⟩, ⟨0, 31⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨33768, 0⟩⟩, [1, 6, 25], [2, 7, 26]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨6, 0⟩, ⟨0, 11⟩, ⟨0, 37⟩], ⟨0, 30984⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨18972, 0⟩⟩, [3, 4, 5, 14, 15, 21], [6, 7, 8, 9, 10, 11, 16, 17, 22]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 37⟩], ⟨0, 12012⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨0, 7⟩, ⟨6, 0⟩, ⟨0, 11⟩], ⟨5460, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨0, 7⟩, ⟨6, 0⟩, ⟨0, 41⟩], ⟨0, 14700⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨449, 0⟩, ⟨0, 68⟩, ⟨561, 0⟩, ⟨561, 0⟩], ⟨898416, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨4, 0⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨60, 0⟩, ⟨60, 0⟩, ⟨22, 0⟩, ⟨0, 495⟩], ⟨0, 215748⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 135⟩, ⟨0, 187⟩, ⟨0, 187⟩], ⟨0, 299472⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 7⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 28296⟩⟩, [12, 13, 14, 15, 16, 17], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨33, 0⟩], ⟨16020, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨74, 0⟩, ⟨52, 0⟩, ⟨44, 0⟩, ⟨0, 429⟩], ⟨0, 159156⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨225, 0⟩, ⟨0, 105⟩, ⟨22, 0⟩, ⟨0, 495⟩], ⟨0, 215748⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 22⟩], ⟨0, 6216⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨22, 0⟩], ⟨0, 8292⟩⟩, [18, 19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩], ⟨0, 3108⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [21, 22], [23]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨56916, 0⟩⟩, [24, 27], [25, 26, 28]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 31⟩, ⟨0, 39⟩, ⟨12, 0⟩], ⟨0, 23148⟩⟩, [24, 25, 26], [27, 28, 29]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 56916⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [6, 6, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 1, 9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [8, 10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [10, 10, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [11, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [12, 13, 13, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [13, 13, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [18, 7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [7, 7, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [19, 15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [15, 15, 15, 16, 16, 16, 17, 17, 17, 17, 17, 17], [20, 21, 22, 22, 22, 17, 17, 17, 17, 17, 17], [21, 22, 22, 22, 17, 17, 17, 17, 17, 17], [22, 22, 22, 17, 17, 17, 17, 17, 17], [7, 23, 17, 17, 17, 17, 17, 17], [23, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [24, 24, 25, 25, 25], [5, 25, 25, 25], [25, 25, 25], [24, 26], [26], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0538 w150MassD6Chunk0538_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0539 w150MassD6Chunk0539_checked ⟨10, by decide⟩],
    161390602950985728260060282036118072660851465084627830718664524753937969046549565188122242070728739437675525941747515392⟩

theorem w150D6Packet0325_misc : w150D6Packet0325Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0325_vertices01 : sliceAll w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0325_vertices02 : sliceAll w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0325_vertices03 : sliceAll w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0325_vertices04 : sliceAll w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0325_vertices05 : sliceAll w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0325_vertices_all : sliceLedger w150D6Packet0325Packet.geometry.vertices (fastVertexTest w150D6Packet0325Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0325_vertices01, w150D6Packet0325_vertices02, w150D6Packet0325_vertices03, w150D6Packet0325_vertices04, w150D6Packet0325_vertices05] <;> decide

theorem w150D6Packet0325_vertices_all_standard : sliceLedger w150D6Packet0325Packet.geometry.vertices (w150D6Packet0325Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0325_vertices_all

theorem w150D6Packet0325_planes01 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes02 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes03 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes04 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes05 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes06 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes07 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes08 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes09 : sliceAll w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0325_planes_all : sliceLedger w150D6Packet0325Packet.geometry.planes (fun G => G.check w150D6Packet0325Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0325_planes01, w150D6Packet0325_planes02, w150D6Packet0325_planes03, w150D6Packet0325_planes04, w150D6Packet0325_planes05, w150D6Packet0325_planes06, w150D6Packet0325_planes07, w150D6Packet0325_planes08, w150D6Packet0325_planes09] <;> decide

theorem w150D6Packet0325_pairs01 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs02 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs03 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs04 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs05 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs06 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs07 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs08 : sliceAll (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0325_pairs_all : sliceLedger (List.range w150D6Packet0325Packet.geometry.faces.length) w150D6Packet0325Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0325_pairs01, w150D6Packet0325_pairs02, w150D6Packet0325_pairs03, w150D6Packet0325_pairs04, w150D6Packet0325_pairs05, w150D6Packet0325_pairs06, w150D6Packet0325_pairs07, w150D6Packet0325_pairs08] <;> decide

theorem w150D6Packet0325_volumes01 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes02 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes03 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes04 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes05 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes06 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes07 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes08 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes09 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes10 : sliceAll (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0325_volumes_all : sliceLedger (List.finRange w150D6Packet0325Packet.masses.length) (w150D6Packet0325Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0325_volumes01, w150D6Packet0325_volumes02, w150D6Packet0325_volumes03, w150D6Packet0325_volumes04, w150D6Packet0325_volumes05, w150D6Packet0325_volumes06, w150D6Packet0325_volumes07, w150D6Packet0325_volumes08, w150D6Packet0325_volumes09, w150D6Packet0325_volumes10] <;> decide

def w150D6Packet0325 : List (ChamberPacket 5) := [w150D6Packet0325Packet]

theorem w150D6Packet0325_checked : w150D6Packet0325.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0325_misc w150D6Packet0325_vertices_all_standard w150D6Packet0325_planes_all w150D6Packet0325_pairs_all w150D6Packet0325_volumes_all, rfl⟩

theorem w150D6Packet0325_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0325) 32651735040000000000000 6074688000 = true := by decide +kernel


end Goldbach.DS7.Finite
