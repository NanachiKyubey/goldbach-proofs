import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part004
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0023Packet : ChamberPacket 5 :=
  ⟨⟨⟨![9252, 9972, 10944, 11052, 11592, 11988], 18⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 8, 6, 7], ![0, 1, 2, 8, 9, 7], ![0, 1, 2, 10, 8, 9], ![0, 1, 8, 4, 11, 5], ![0, 1, 8, 4, 12, 11], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 9, 11, 5], ![0, 1, 8, 9, 7, 5], ![0, 13, 1, 3, 4, 5], ![0, 13, 1, 4, 11, 5], ![0, 13, 1, 4, 12, 11], ![0, 13, 14, 1, 3, 4], ![0, 13, 14, 1, 4, 12], ![0, 13, 14, 15, 4, 12], ![0, 14, 1, 2, 3, 4], ![0, 14, 1, 2, 6, 4], ![0, 14, 1, 8, 4, 12], ![0, 14, 1, 8, 6, 4], ![0, 14, 1, 2, 10, 8], ![0, 14, 1, 2, 8, 6], ![0, 14, 16, 8, 4, 12], ![0, 14, 16, 8, 6, 4], ![0, 14, 16, 15, 4, 12], ![0, 14, 17, 2, 10, 8], ![0, 14, 17, 2, 8, 6], ![0, 14, 17, 16, 8, 6]], [
      ⟨⟨![⟨117, 0⟩, ⟨299, 0⟩, ⟨182, 0⟩, ⟨308, 0⟩, ⟨252, 0⟩], ⟨687996, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩], ⟨40044, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [0, 1, 2, 12], [6, 7, 8, 9, 10, 11, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 9⟩], ⟨0, 29952⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨117, 0⟩, ⟨299, 0⟩, ⟨308, 0⟩, ⟨182, 0⟩, ⟨252, 0⟩], ⟨687996, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨39, 0⟩, ⟨17, 0⟩, ⟨28, 0⟩], ⟨80088, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 234⟩, ⟨0, 286⟩, ⟨0, 403⟩, ⟨0, 169⟩, ⟨0, 207⟩], ⟨0, 760932⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨130, 0⟩, ⟨247, 0⟩, ⟨121, 0⟩, ⟨99, 0⟩], ⟨480132, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨22, 0⟩, ⟨31, 0⟩, ⟨13, 0⟩, ⟨18, 0⟩], ⟨59904, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 11⟩, ⟨0, 0⟩], ⟨0, 33480⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨15564, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨18720, 0⟩⟩, [12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨1980, 0⟩⟩, [13, 15], [14, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨3, 0⟩], ⟨3096, 0⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨52, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 15⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 56880⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨56688, 0⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 13⟩, ⟨0, 41⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 54648⟩⟩, [18, 19, 20, 21, 22, 23], [24, 25, 26]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨24, 0⟩, ⟨19, 0⟩], ⟨58920, 0⟩⟩, [18, 19, 20, 21, 22, 23], [27, 28, 29]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨13, 0⟩, ⟨26, 0⟩, ⟨13, 0⟩, ⟨10, 0⟩], ⟨50748, 0⟩⟩, [20, 24], [21, 25]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [20, 21, 24, 25, 26], [22, 23, 27, 28, 29]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 19⟩], ⟨0, 56688⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 12⟩, ⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 10⟩], ⟨0, 49632⟩⟩, [24, 25], [26]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨0, 0⟩], ⟨2232, 0⟩⟩, [27], [28]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨11, 0⟩, ⟨6, 0⟩], ⟨6192, 0⟩⟩, [27, 28], [29]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [11, 12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [12, 12, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [13, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [16, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15], [18, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22], [19, 19, 20, 20, 21, 21, 21, 22, 22, 22], [23, 24, 24, 21, 21, 21, 22, 22, 22], [24, 24, 21, 21, 21, 22, 22, 22], [25, 21, 21, 21, 22, 22, 22], [21, 21, 21, 22, 22, 22], [23, 26, 24, 24, 24], [26, 24, 24, 24], [24, 24, 24], [27, 28], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0020 w150MassD6Chunk0020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0021 w150MassD6Chunk0021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0022 w150MassD6Chunk0022_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073393986390966878153593583135134819345759231667077120⟩

theorem w150D6Packet0023_misc : w150D6Packet0023Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0023_vertices01 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0023_vertices02 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0023_vertices03 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0023_vertices04 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0023_vertices05 : sliceAll w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 16 2 = true := by
  decide +kernel

theorem w150D6Packet0023_vertices_all : sliceLedger w150D6Packet0023Packet.geometry.vertices (fastVertexTest w150D6Packet0023Packet witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_vertices01, w150D6Packet0023_vertices02, w150D6Packet0023_vertices03, w150D6Packet0023_vertices04, w150D6Packet0023_vertices05] <;> decide

theorem w150D6Packet0023_vertices_all_standard : sliceLedger w150D6Packet0023Packet.geometry.vertices (w150D6Packet0023Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0023_vertices_all

theorem w150D6Packet0023_planes01 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes02 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes03 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes04 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes05 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes06 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes07 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes08 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes09 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0023_planes10 : sliceAll w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 27 2 = true := by
  decide +kernel

theorem w150D6Packet0023_planes_all : sliceLedger w150D6Packet0023Packet.geometry.planes (fun G => G.check w150D6Packet0023Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_planes01, w150D6Packet0023_planes02, w150D6Packet0023_planes03, w150D6Packet0023_planes04, w150D6Packet0023_planes05, w150D6Packet0023_planes06, w150D6Packet0023_planes07, w150D6Packet0023_planes08, w150D6Packet0023_planes09, w150D6Packet0023_planes10] <;> decide

theorem w150D6Packet0023_pairs01 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs02 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs03 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs04 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs05 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs06 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs07 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs08 : sliceAll (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 28 2 = true := by
  decide +kernel

theorem w150D6Packet0023_pairs_all : sliceLedger (List.range w150D6Packet0023Packet.geometry.faces.length) w150D6Packet0023Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_pairs01, w150D6Packet0023_pairs02, w150D6Packet0023_pairs03, w150D6Packet0023_pairs04, w150D6Packet0023_pairs05, w150D6Packet0023_pairs06, w150D6Packet0023_pairs07, w150D6Packet0023_pairs08] <;> decide

theorem w150D6Packet0023_volumes01 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes02 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes03 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes04 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes05 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes06 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes07 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes08 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes09 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes10 : sliceAll (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0023_volumes_all : sliceLedger (List.finRange w150D6Packet0023Packet.masses.length) (w150D6Packet0023Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0023_volumes01, w150D6Packet0023_volumes02, w150D6Packet0023_volumes03, w150D6Packet0023_volumes04, w150D6Packet0023_volumes05, w150D6Packet0023_volumes06, w150D6Packet0023_volumes07, w150D6Packet0023_volumes08, w150D6Packet0023_volumes09, w150D6Packet0023_volumes10] <;> decide

def w150D6Packet0023 : List (ChamberPacket 5) := [w150D6Packet0023Packet]

theorem w150D6Packet0023_checked : w150D6Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0023_misc w150D6Packet0023_vertices_all_standard w150D6Packet0023_planes_all w150D6Packet0023_pairs_all w150D6Packet0023_volumes_all, rfl⟩

theorem w150D6Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0023) 32651735040000000000000 182424960000 = true := by decide +kernel


end Goldbach.DS7.Finite
