import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part018
import Goldbach.DoubleSieve7Data150MassD6Part019
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0084Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12098, 12533, 13616, 14903, 15329, 17921], 24⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![558, 558, 558, 621, 621, 684], 1⟩, ⟨![524, 524, 524, 638, 638, 752], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![534, 558, 558, 582, 660, 708], 1⟩, ⟨![495, 558, 558, 621, 621, 747], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 582, 609, 609, 786], 1⟩, ⟨![507, 507, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![546, 546, 570, 570, 660, 708], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![516, 516, 600, 600, 600, 768], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 8, 9, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 10, 3, 4], ![0, 1, 10, 3, 7, 4], ![0, 1, 10, 11, 7, 4], ![0, 12, 13, 14, 15, 16], ![0, 17, 1, 2, 3, 6], ![0, 17, 1, 2, 3, 7], ![0, 17, 1, 8, 3, 6], ![0, 17, 1, 8, 10, 3], ![0, 17, 1, 10, 3, 7], ![0, 17, 1, 10, 11, 7], ![0, 17, 14, 2, 3, 6], ![0, 17, 14, 2, 3, 7], ![0, 17, 14, 18, 3, 6], ![0, 17, 14, 18, 3, 7], ![0, 17, 14, 18, 16, 7], ![0, 17, 14, 18, 15, 16], ![0, 17, 19, 1, 2, 7], ![0, 17, 19, 1, 11, 7], ![0, 17, 19, 14, 2, 7], ![0, 17, 19, 14, 16, 7], ![0, 17, 19, 13, 14, 16], ![0, 17, 13, 14, 15, 16]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 23⟩], ⟨0, 30600⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨42876, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 4932⟩⟩, [0, 1, 2], [7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 34656⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [9, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 42876⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [3], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 28368⟩⟩, [3, 4, 5, 6, 12, 13], [7, 8, 14, 15]⟩,
      ⟨⟨![⟨143, 0⟩, ⟨0, 299⟩, ⟨0, 78⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 257256⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 23904⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 4932⟩⟩, [7, 14], [8, 15]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨61020, 0⟩⟩, [9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 39⟩, ⟨0, 63⟩], ⟨0, 91800⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨247, 0⟩, ⟨78, 0⟩, ⟨221, 0⟩, ⟨357, 0⟩], ⟨569304, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨399, 0⟩, ⟨126, 0⟩, ⟨221, 0⟩, ⟨357, 0⟩], ⟨622872, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36888⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 30600⟩⟩, [10, 11, 12, 13, 14, 15], [22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨6696, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨9432, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 247⟩, ⟨0, 78⟩, ⟨0, 221⟩, ⟨34, 0⟩], ⟨0, 311244⟩⟩, [16, 17], [18]⟩,
      ⟨⟨![⟨0, 271⟩, ⟨0, 76⟩, ⟨0, 24⟩, ⟨0, 323⟩, ⟨0, 68⟩], ⟨0, 432132⟩⟩, [16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 20148⟩⟩, [16, 17, 18, 19, 20, 21], [27]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 4⟩], ⟨0, 17148⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 247⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 299⟩, ⟨0, 92⟩], ⟨0, 394404⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 169⟩, ⟨0, 52⟩, ⟨0, 0⟩, ⟨0, 221⟩, ⟨0, 68⟩], ⟨0, 291516⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 8⟩], ⟨0, 34296⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨36, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨25668, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 36⟩, ⟨0, 23⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 51⟩, ⟨0, 25⟩, ⟨0, 68⟩, ⟨0, 0⟩], ⟨0, 103788⟩⟩, [22, 23], [26]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 17⟩, ⟨0, 43⟩, ⟨9, 0⟩], ⟨0, 61020⟩⟩, [22, 23, 24, 25, 26], [27]⟩,
      ⟨⟨![⟨0, 339⟩, ⟨0, 144⟩, ⟨0, 92⟩, ⟨0, 391⟩, ⟨0, 0⟩], ⟨0, 539028⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 46872⟩⟩, [24, 25], [26]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 10, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [11, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5], [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [14, 14, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [18, 8, 8, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [8, 8, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [11, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 4], [19, 20, 21, 21, 21, 22, 22, 22, 22, 22, 23], [20, 21, 21, 21, 22, 22, 22, 22, 22, 23], [24, 24, 24, 22, 22, 22, 22, 22, 23], [25, 26, 22, 22, 22, 22, 22, 23], [27, 22, 22, 22, 22, 22, 23], [22, 22, 22, 22, 22, 23], [28, 29, 29, 30, 31], [29, 29, 30, 31], [32, 33, 31], [33, 31], [31], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0108 w150MassD6Chunk0108_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0109 w150MassD6Chunk0109_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0110 w150MassD6Chunk0110_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0111 w150MassD6Chunk0111_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0112 w150MassD6Chunk0112_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0113 w150MassD6Chunk0113_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722242144119921657317665901733298714611789696128556712102172596331338817693525475328⟩

theorem w150D6Packet0084_misc : w150D6Packet0084Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0084_vertices01 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0084_vertices02 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0084_vertices03 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0084_vertices04 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0084_vertices05 : sliceAll w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0084_vertices_all : sliceLedger w150D6Packet0084Packet.geometry.vertices (fastVertexTest w150D6Packet0084Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_vertices01, w150D6Packet0084_vertices02, w150D6Packet0084_vertices03, w150D6Packet0084_vertices04, w150D6Packet0084_vertices05] <;> decide

theorem w150D6Packet0084_vertices_all_standard : sliceLedger w150D6Packet0084Packet.geometry.vertices (w150D6Packet0084Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0084_vertices_all

theorem w150D6Packet0084_planes01 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes02 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes03 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes04 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes05 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes06 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes07 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes08 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes09 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes10 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes11 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0084_planes12 : sliceAll w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 33 1 = true := by
  decide +kernel

theorem w150D6Packet0084_planes_all : sliceLedger w150D6Packet0084Packet.geometry.planes (fun G => G.check w150D6Packet0084Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_planes01, w150D6Packet0084_planes02, w150D6Packet0084_planes03, w150D6Packet0084_planes04, w150D6Packet0084_planes05, w150D6Packet0084_planes06, w150D6Packet0084_planes07, w150D6Packet0084_planes08, w150D6Packet0084_planes09, w150D6Packet0084_planes10, w150D6Packet0084_planes11, w150D6Packet0084_planes12] <;> decide

theorem w150D6Packet0084_pairs01 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs02 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs03 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs04 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs05 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs06 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs07 : sliceAll (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0084_pairs_all : sliceLedger (List.range w150D6Packet0084Packet.geometry.faces.length) w150D6Packet0084Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_pairs01, w150D6Packet0084_pairs02, w150D6Packet0084_pairs03, w150D6Packet0084_pairs04, w150D6Packet0084_pairs05, w150D6Packet0084_pairs06, w150D6Packet0084_pairs07] <;> decide

theorem w150D6Packet0084_volumes01 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes02 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes03 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes04 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes05 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes06 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes07 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes08 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes09 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes10 : sliceAll (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 1 = true := by
  decide +kernel

theorem w150D6Packet0084_volumes_all : sliceLedger (List.finRange w150D6Packet0084Packet.masses.length) (w150D6Packet0084Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0084_volumes01, w150D6Packet0084_volumes02, w150D6Packet0084_volumes03, w150D6Packet0084_volumes04, w150D6Packet0084_volumes05, w150D6Packet0084_volumes06, w150D6Packet0084_volumes07, w150D6Packet0084_volumes08, w150D6Packet0084_volumes09, w150D6Packet0084_volumes10] <;> decide

def w150D6Packet0084 : List (ChamberPacket 5) := [w150D6Packet0084Packet]

theorem w150D6Packet0084_checked : w150D6Packet0084.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0084_misc w150D6Packet0084_vertices_all_standard w150D6Packet0084_planes_all w150D6Packet0084_pairs_all w150D6Packet0084_volumes_all, rfl⟩

theorem w150D6Packet0084_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0084) 32651735040000000000000 2405358089280 = true := by decide +kernel


end Goldbach.DS7.Finite
