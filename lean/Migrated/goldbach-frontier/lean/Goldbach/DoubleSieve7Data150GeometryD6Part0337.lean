import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part098
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0337Packet : ChamberPacket 5 :=
  ⟨⟨⟨![10884, 11522, 12606, 13788, 14832, 15568], 22⟩, [⟨![456, 558, 558, 660, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![456, 558, 558, 660, 672, 696], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 7, 8, 5], ![0, 1, 2, 8, 9, 6], ![0, 1, 2, 8, 5, 6], ![0, 1, 10, 2, 3, 6], ![0, 1, 10, 2, 9, 6], ![0, 1, 10, 11, 3, 6], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 3, 5, 6], ![0, 1, 12, 11, 3, 6], ![0, 13, 10, 2, 3, 6], ![0, 13, 10, 2, 9, 6], ![0, 13, 10, 11, 3, 6], ![0, 13, 14, 10, 2, 3], ![0, 13, 14, 10, 11, 3], ![0, 13, 14, 15, 2, 3], ![0, 13, 14, 16, 11, 3], ![0, 13, 14, 16, 15, 3], ![0, 17, 1, 2, 3, 4], ![0, 17, 1, 2, 7, 4], ![0, 17, 1, 10, 2, 3], ![0, 17, 1, 10, 11, 3], ![0, 17, 1, 12, 3, 4], ![0, 17, 1, 12, 11, 3], ![0, 17, 15, 2, 3, 4], ![0, 17, 15, 2, 7, 4], ![0, 17, 15, 18, 7, 4], ![0, 17, 14, 10, 2, 3], ![0, 17, 14, 10, 11, 3], ![0, 17, 14, 15, 2, 3], ![0, 17, 14, 16, 11, 3], ![0, 17, 14, 16, 15, 3], ![0, 17, 19, 12, 3, 4], ![0, 17, 19, 12, 11, 3], ![0, 17, 19, 16, 11, 3], ![0, 17, 19, 16, 15, 3], ![0, 17, 19, 15, 3, 4], ![0, 17, 19, 15, 18, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 1974⟩], ⟨0, 1226880⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨51, 0⟩, ⟨141, 0⟩], ⟨202860, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨752, 0⟩, ⟨658, 0⟩, ⟨765, 0⟩, ⟨0, 0⟩], ⟨1613160, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 141⟩], ⟨0, 150408⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 21, 22, 23, 24, 25, 34, 35], [12, 13, 14, 15, 16, 17, 18, 19, 29, 30, 31, 32, 33, 36, 37]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨142020, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 30420⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨13680, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨32, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨123048, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 123048⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨51, 0⟩, ⟨153, 0⟩], ⟨154056, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨0, 28392⟩⟩, [9, 24, 34], [10, 25, 35]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 135⟩], ⟨0, 148584⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨34800, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 34800⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨27984, 0⟩⟩, [12, 13, 14, 15, 16, 17, 18, 19], [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [15, 22, 29], [16, 23, 30]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [15, 16, 29, 30], [17, 31]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [15, 16, 29, 30], [18, 19, 32, 33]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2232⟩⟩, [17, 26, 27, 28, 31], [18, 19, 32, 33, 34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 15624⟩⟩, [18, 32, 36], [19, 33, 37]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨90, 0⟩], ⟨111060, 0⟩⟩, [20, 26], [21, 27]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 45⟩], ⟨0, 29304⟩⟩, [20, 21, 26, 27, 28], [22, 23, 29, 30, 31, 32, 33]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨0, 15744⟩⟩, [20, 21], [24, 25]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 51⟩], ⟨0, 89160⟩⟩, [20, 21, 22, 23, 24, 25], [26, 27, 28]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 8⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 98088⟩⟩, [20, 21, 22, 23, 24, 25], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [22, 23], [24, 25]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨90, 0⟩], ⟨6156, 0⟩⟩, [26, 27], [28]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨24840, 0⟩⟩, [29, 30, 31, 32, 33], [34, 35, 36, 37, 38, 39]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 51⟩], ⟨0, 84696⟩⟩, [34, 35], [38, 39]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨45, 0⟩], ⟨31536, 0⟩⟩, [36, 37], [38, 39]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨90, 0⟩], ⟨10620, 0⟩⟩, [38], [39]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 12, 12, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [14, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [15, 16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [16, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 20, 21, 21, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 21, 21, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [24, 25, 25, 26, 26, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [25, 25, 26, 26, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [19, 29, 29, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [29, 29, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [13, 27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [27, 27, 27, 5, 5, 5, 5, 5, 28, 28, 28, 28, 28, 28], [24, 30, 25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [30, 25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [25, 25, 25, 25, 25, 22, 22, 22, 22, 22, 22], [19, 20, 21, 21, 31, 31, 31, 31, 31, 31], [20, 21, 21, 31, 31, 31, 31, 31, 31], [22, 22, 31, 31, 31, 31, 31, 31], [23, 31, 31, 31, 31, 31, 31], [31, 31, 31, 31, 31, 31], [13, 5, 5, 32, 32], [5, 5, 32, 32], [23, 33, 33], [33, 33], [34], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0583 w150MassD6Chunk0583_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0584 w150MassD6Chunk0584_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0585 w150MassD6Chunk0585_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0586 w150MassD6Chunk0586_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0587 w150MassD6Chunk0587_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨2, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030792003876411084307627238727825917555817578496⟩

theorem w150D6Packet0337_misc : w150D6Packet0337Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0337_vertices01 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0337_vertices02 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0337_vertices03 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0337_vertices04 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0337_vertices05 : sliceAll w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0337_vertices_all : sliceLedger w150D6Packet0337Packet.geometry.vertices (fastVertexTest w150D6Packet0337Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_vertices01, w150D6Packet0337_vertices02, w150D6Packet0337_vertices03, w150D6Packet0337_vertices04, w150D6Packet0337_vertices05] <;> decide

theorem w150D6Packet0337_vertices_all_standard : sliceLedger w150D6Packet0337Packet.geometry.vertices (w150D6Packet0337Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0337_vertices_all

theorem w150D6Packet0337_planes01 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes02 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes03 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes04 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes05 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes06 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes07 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes08 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes09 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes10 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes11 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0337_planes12 : sliceAll w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0337_planes_all : sliceLedger w150D6Packet0337Packet.geometry.planes (fun G => G.check w150D6Packet0337Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_planes01, w150D6Packet0337_planes02, w150D6Packet0337_planes03, w150D6Packet0337_planes04, w150D6Packet0337_planes05, w150D6Packet0337_planes06, w150D6Packet0337_planes07, w150D6Packet0337_planes08, w150D6Packet0337_planes09, w150D6Packet0337_planes10, w150D6Packet0337_planes11, w150D6Packet0337_planes12] <;> decide

theorem w150D6Packet0337_pairs01 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs02 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs03 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs04 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs05 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs06 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs07 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs08 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs09 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 32 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs10 : sliceAll (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 36 4 = true := by
  decide +kernel

theorem w150D6Packet0337_pairs_all : sliceLedger (List.range w150D6Packet0337Packet.geometry.faces.length) w150D6Packet0337Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_pairs01, w150D6Packet0337_pairs02, w150D6Packet0337_pairs03, w150D6Packet0337_pairs04, w150D6Packet0337_pairs05, w150D6Packet0337_pairs06, w150D6Packet0337_pairs07, w150D6Packet0337_pairs08, w150D6Packet0337_pairs09, w150D6Packet0337_pairs10] <;> decide

theorem w150D6Packet0337_volumes01 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes02 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes03 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes04 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes05 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes06 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes07 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes08 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes09 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes10 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes11 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes12 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes13 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 36 3 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes14 : sliceAll (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 39 1 = true := by
  decide +kernel

theorem w150D6Packet0337_volumes_all : sliceLedger (List.finRange w150D6Packet0337Packet.masses.length) (w150D6Packet0337Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0337_volumes01, w150D6Packet0337_volumes02, w150D6Packet0337_volumes03, w150D6Packet0337_volumes04, w150D6Packet0337_volumes05, w150D6Packet0337_volumes06, w150D6Packet0337_volumes07, w150D6Packet0337_volumes08, w150D6Packet0337_volumes09, w150D6Packet0337_volumes10, w150D6Packet0337_volumes11, w150D6Packet0337_volumes12, w150D6Packet0337_volumes13, w150D6Packet0337_volumes14] <;> decide

def w150D6Packet0337 : List (ChamberPacket 5) := [w150D6Packet0337Packet]

theorem w150D6Packet0337_checked : w150D6Packet0337.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0337_misc w150D6Packet0337_vertices_all_standard w150D6Packet0337_planes_all w150D6Packet0337_pairs_all w150D6Packet0337_volumes_all, rfl⟩

theorem w150D6Packet0337_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0337) 32651735040000000000000 215738649600 = true := by decide +kernel


end Goldbach.DS7.Finite
