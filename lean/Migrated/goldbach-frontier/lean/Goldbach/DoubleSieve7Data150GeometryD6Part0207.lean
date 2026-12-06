import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part046
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0207Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9168, 9528, 11016, 11112, 11952, 12024], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 570, 570, 672, 672], 1⟩, ⟨![546, 570, 570, 570, 672, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 8, 1, 2, 3, 4], ![0, 8, 1, 2, 7, 3], ![0, 8, 9, 1, 3, 4], ![0, 10, 11, 9, 3, 4], ![0, 10, 11, 12, 13, 4], ![0, 10, 11, 12, 9, 4], ![0, 10, 8, 11, 12, 9], ![0, 10, 8, 11, 9, 3], ![0, 10, 8, 14, 11, 12], ![0, 10, 8, 14, 15, 12], ![0, 10, 8, 14, 7, 3], ![0, 10, 8, 14, 11, 3], ![0, 10, 8, 2, 3, 4], ![0, 10, 8, 2, 7, 3], ![0, 10, 8, 9, 3, 4], ![0, 16, 1, 2, 4, 5], ![0, 16, 17, 2, 4, 5], ![0, 16, 17, 10, 2, 4], ![0, 16, 17, 10, 13, 4], ![0, 16, 8, 1, 2, 4], ![0, 16, 8, 9, 1, 4], ![0, 16, 10, 12, 13, 4], ![0, 16, 10, 12, 9, 4], ![0, 16, 10, 8, 2, 4], ![0, 16, 10, 8, 9, 4], ![0, 16, 10, 8, 12, 9], ![0, 16, 10, 8, 15, 12]], [
      ⟨⟨![⟨18, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨59904, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 6, 7, 8, 24, 25], [2, 9, 10, 11, 12, 13, 14, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩, ⟨17, 0⟩, ⟨26, 0⟩], ⟨78768, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 31968⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 13⟩], ⟨0, 26040⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 39384⟩⟩, [3, 4, 5], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 12⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 12⟩], ⟨0, 50952⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨13, 0⟩, ⟨41, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨57288, 0⟩⟩, [6, 7, 8], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨12, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩], ⟨60192, 0⟩⟩, [7, 24], [8, 25]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 16⟩], ⟨0, 15072⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨30, 0⟩, ⟨15, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [9, 10, 28], [11, 12, 29]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [9, 10, 15], [13, 14, 16]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 24⟩, ⟨0, 43⟩], ⟨0, 74760⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨15, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨11016, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 11016⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨30, 0⟩], ⟨22032, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨0, 38808⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 24⟩], ⟨0, 39852⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4716, 0⟩⟩, [18, 19, 20, 21], [22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩], ⟨30888, 0⟩⟩, [18], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨28, 0⟩], ⟨49284, 0⟩⟩, [19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [20], [21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨21456, 0⟩⟩, [22, 23], [24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨12, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 5832⟩⟩, [24, 25], [26, 27]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨29, 0⟩, ⟨30, 0⟩], ⟨71856, 0⟩⟩, [26, 27], [28, 29]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [1, 1, 1, 1, 1, 1, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 14, 15, 15, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [14, 14, 15, 15, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [17, 18, 18, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [18, 18, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [19, 16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [16, 16, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11], [21, 21, 21, 22, 22, 23, 23, 23, 23, 23, 23], [24, 24, 25, 25, 22, 22, 22, 22, 22, 22], [26, 25, 25, 22, 22, 22, 22, 22, 22], [25, 25, 22, 22, 22, 22, 22, 22], [27, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28], [12, 29, 29, 1, 1], [29, 29, 1, 1], [30, 31, 31], [31, 31], [14], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0272 w150MassD6Chunk0272_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0273 w150MassD6Chunk0273_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0274 w150MassD6Chunk0274_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0275 w150MassD6Chunk0275_checked ⟨0, by decide⟩],
    161390602950985728260060282036149901349404544622270243246521216442540535599088906370321214194092810403728154959598845952⟩

theorem w150D6Packet0207_misc : w150D6Packet0207Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0207_vertices01 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0207_vertices02 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0207_vertices03 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0207_vertices04 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0207_vertices05 : sliceAll w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0207_vertices_all : sliceLedger w150D6Packet0207Packet.geometry.vertices (fastVertexTest w150D6Packet0207Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_vertices01, w150D6Packet0207_vertices02, w150D6Packet0207_vertices03, w150D6Packet0207_vertices04, w150D6Packet0207_vertices05] <;> decide

theorem w150D6Packet0207_vertices_all_standard : sliceLedger w150D6Packet0207Packet.geometry.vertices (w150D6Packet0207Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0207_vertices_all

theorem w150D6Packet0207_planes01 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes02 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes03 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes04 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes05 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes06 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes07 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes08 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes09 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes10 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0207_planes11 : sliceAll w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 30 2 = true := by
  decide +kernel

theorem w150D6Packet0207_planes_all : sliceLedger w150D6Packet0207Packet.geometry.planes (fun G => G.check w150D6Packet0207Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_planes01, w150D6Packet0207_planes02, w150D6Packet0207_planes03, w150D6Packet0207_planes04, w150D6Packet0207_planes05, w150D6Packet0207_planes06, w150D6Packet0207_planes07, w150D6Packet0207_planes08, w150D6Packet0207_planes09, w150D6Packet0207_planes10, w150D6Packet0207_planes11] <;> decide

theorem w150D6Packet0207_pairs01 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs02 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs03 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs04 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs05 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs06 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs07 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs08 : sliceAll (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0207_pairs_all : sliceLedger (List.range w150D6Packet0207Packet.geometry.faces.length) w150D6Packet0207Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_pairs01, w150D6Packet0207_pairs02, w150D6Packet0207_pairs03, w150D6Packet0207_pairs04, w150D6Packet0207_pairs05, w150D6Packet0207_pairs06, w150D6Packet0207_pairs07, w150D6Packet0207_pairs08] <;> decide

theorem w150D6Packet0207_volumes01 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes02 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes03 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes04 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes05 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes06 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes07 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes08 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes09 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes10 : sliceAll (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0207_volumes_all : sliceLedger (List.finRange w150D6Packet0207Packet.masses.length) (w150D6Packet0207Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0207_volumes01, w150D6Packet0207_volumes02, w150D6Packet0207_volumes03, w150D6Packet0207_volumes04, w150D6Packet0207_volumes05, w150D6Packet0207_volumes06, w150D6Packet0207_volumes07, w150D6Packet0207_volumes08, w150D6Packet0207_volumes09, w150D6Packet0207_volumes10] <;> decide

def w150D6Packet0207 : List (ChamberPacket 5) := [w150D6Packet0207Packet]

theorem w150D6Packet0207_checked : w150D6Packet0207.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0207_misc w150D6Packet0207_vertices_all_standard w150D6Packet0207_planes_all w150D6Packet0207_pairs_all w150D6Packet0207_volumes_all, rfl⟩

theorem w150D6Packet0207_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0207) 32651735040000000000000 39582950400 = true := by decide +kernel


end Goldbach.DS7.Finite
