import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part099
import Goldbach.DoubleSieve7Data150MassD6Part100
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0339Packet : ChamberPacket 5 :=
  ⟨⟨⟨![12210, 12286, 13834, 14654, 16184, 17232], 24⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![554, 554, 562, 562, 676, 692], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![546, 558, 558, 570, 672, 696], 1⟩, ⟨![516, 528, 528, 600, 672, 756], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![1556, 1580, 1580, 1792, 2028, 2264], 3⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![550, 558, 558, 566, 676, 692], 1⟩, ⟨![552, 552, 564, 564, 672, 696], 1⟩, ⟨![520, 520, 532, 596, 672, 760], 1⟩, ⟨![1564, 1564, 1588, 1784, 2028, 2272], 3⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 2, 7, 8, 6], ![0, 1, 2, 9, 4, 5], ![0, 1, 2, 9, 7, 5], ![0, 1, 10, 3, 4, 5], ![0, 1, 10, 3, 5, 6], ![0, 1, 10, 11, 5, 6], ![0, 1, 12, 7, 5, 6], ![0, 1, 12, 7, 8, 6], ![0, 1, 12, 11, 5, 6], ![0, 13, 1, 2, 9, 7], ![0, 13, 1, 2, 7, 8], ![0, 13, 1, 12, 7, 8], ![0, 13, 2, 14, 15, 16], ![0, 13, 2, 7, 15, 16], ![0, 13, 2, 7, 8, 16], ![0, 13, 2, 9, 7, 15], ![0, 2, 17, 18, 15, 16], ![0, 2, 17, 18, 19, 16], ![0, 2, 17, 14, 15, 16], ![0, 2, 3, 17, 18, 19], ![0, 2, 3, 4, 5, 18], ![0, 2, 3, 5, 18, 19], ![0, 2, 3, 5, 6, 19], ![0, 2, 7, 18, 15, 16], ![0, 2, 7, 18, 19, 16], ![0, 2, 7, 5, 18, 19], ![0, 2, 7, 5, 6, 19], ![0, 2, 7, 8, 19, 16], ![0, 2, 7, 8, 6, 19], ![0, 2, 9, 4, 5, 18], ![0, 2, 9, 7, 18, 15], ![0, 2, 9, 7, 5, 18]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1116⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 16⟩, ⟨0, 31⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨528648, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 49⟩], ⟨0, 52104⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 848⟩, ⟨0, 113⟩, ⟨0, 833⟩, ⟨0, 833⟩], ⟨0, 1600008⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨49, 0⟩], ⟨34248, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨30600, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨376, 0⟩, ⟨0, 424⟩, ⟨0, 31⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨528648, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 752⟩, ⟨848, 0⟩, ⟨113, 0⟩, ⟨17, 0⟩, ⟨833, 0⟩], ⟨689352, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨0, 11⟩, ⟨5, 0⟩, ⟨245, 0⟩], ⟨153384, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 18⟩, ⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 22320⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨29784, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩, ⟨49, 0⟩], ⟨52104, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 53⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63612⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [12, 13, 14, 15, 16, 17, 18], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 107544⟩⟩, [15, 19, 20, 21], [16, 17, 26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [15, 19, 20, 21], [18, 32, 33, 34]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 893⟩, ⟨0, 94⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 215088⟩⟩, [16, 26, 27], [17, 30, 31]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 50628⟩⟩, [16, 17, 26, 27, 28, 29, 30, 31], [18, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 94⟩], ⟨0, 118260⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨94, 0⟩], ⟨118260, 0⟩⟩, [19, 20], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [19, 20, 21], [22, 23, 24, 25]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [22], [23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46224⟩⟩, [22], [24, 25]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨31128, 0⟩⟩, [22, 23, 24, 25], [26, 27, 28, 29, 30, 31]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [22, 23, 24, 25], [32, 33, 34]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27252, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨70, 0⟩, ⟨0, 100⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 46224⟩⟩, [24], [25]⟩,
      ⟨⟨![⟨705, 0⟩, ⟨0, 94⟩, ⟨0, 94⟩, ⟨697, 0⟩, ⟨0, 1598⟩], ⟨0, 397260⟩⟩, [26], [27]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 153⟩, ⟨0, 2397⟩], ⟨0, 1785648⟩⟩, [26, 27], [28, 29]⟩,
      ⟨⟨![⟨658, 0⟩, ⟨0, 872⟩, ⟨0, 107⟩, ⟨0, 153⟩, ⟨0, 867⟩], ⟨0, 851808⟩⟩, [28], [29]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨62256, 0⟩⟩, [28, 29], [30, 31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 45⟩], ⟨0, 33792⟩⟩, [30], [31]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨30672, 0⟩⟩, [32], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [33], [34]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 11, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [13, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [17, 17, 18, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [19, 20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [20, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16], [21, 22, 23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [22, 23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [23, 23, 23, 23, 17, 17, 17, 17, 17, 17, 18, 18, 18], [24, 25, 25, 26, 26, 26, 26, 26, 26, 27, 27, 27], [28, 28, 26, 26, 26, 26, 26, 26, 27, 27, 27], [29, 26, 26, 26, 26, 26, 26, 27, 27, 27], [26, 26, 26, 26, 26, 26, 27, 27, 27], [30, 31, 31, 19, 19, 20, 20, 20], [31, 31, 19, 19, 20, 20, 20], [32, 33, 33, 20, 20, 20], [33, 33, 20, 20, 20], [34, 20, 20, 20], [20, 20, 20], [35, 35], [36], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0592 w150MassD6Chunk0592_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0593 w150MassD6Chunk0593_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0594 w150MassD6Chunk0594_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0595 w150MassD6Chunk0595_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0596 w150MassD6Chunk0596_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0597 w150MassD6Chunk0597_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0598 w150MassD6Chunk0598_checked ⟨1, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030836605366808143018609109707912411285423128576⟩

theorem w150D6Packet0339_misc : w150D6Packet0339Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0339_vertices01 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0339_vertices02 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0339_vertices03 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0339_vertices04 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0339_vertices05 : sliceAll w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0339_vertices_all : sliceLedger w150D6Packet0339Packet.geometry.vertices (fastVertexTest w150D6Packet0339Packet witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_vertices01, w150D6Packet0339_vertices02, w150D6Packet0339_vertices03, w150D6Packet0339_vertices04, w150D6Packet0339_vertices05] <;> decide

theorem w150D6Packet0339_vertices_all_standard : sliceLedger w150D6Packet0339Packet.geometry.vertices (w150D6Packet0339Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0339_vertices_all

theorem w150D6Packet0339_planes01 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes02 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes03 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes04 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes05 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes06 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes07 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes08 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes09 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes10 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes11 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes12 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 33 3 = true := by
  decide +kernel

theorem w150D6Packet0339_planes13 : sliceAll w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 36 1 = true := by
  decide +kernel

theorem w150D6Packet0339_planes_all : sliceLedger w150D6Packet0339Packet.geometry.planes (fun G => G.check w150D6Packet0339Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_planes01, w150D6Packet0339_planes02, w150D6Packet0339_planes03, w150D6Packet0339_planes04, w150D6Packet0339_planes05, w150D6Packet0339_planes06, w150D6Packet0339_planes07, w150D6Packet0339_planes08, w150D6Packet0339_planes09, w150D6Packet0339_planes10, w150D6Packet0339_planes11, w150D6Packet0339_planes12, w150D6Packet0339_planes13] <;> decide

theorem w150D6Packet0339_pairs01 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs02 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs03 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs04 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs05 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs06 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs07 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs08 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs09 : sliceAll (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0339_pairs_all : sliceLedger (List.range w150D6Packet0339Packet.geometry.faces.length) w150D6Packet0339Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_pairs01, w150D6Packet0339_pairs02, w150D6Packet0339_pairs03, w150D6Packet0339_pairs04, w150D6Packet0339_pairs05, w150D6Packet0339_pairs06, w150D6Packet0339_pairs07, w150D6Packet0339_pairs08, w150D6Packet0339_pairs09] <;> decide

theorem w150D6Packet0339_volumes01 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes02 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes03 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes04 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes05 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes06 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes07 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes08 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes09 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes10 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes11 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes12 : sliceAll (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0339_volumes_all : sliceLedger (List.finRange w150D6Packet0339Packet.masses.length) (w150D6Packet0339Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0339_volumes01, w150D6Packet0339_volumes02, w150D6Packet0339_volumes03, w150D6Packet0339_volumes04, w150D6Packet0339_volumes05, w150D6Packet0339_volumes06, w150D6Packet0339_volumes07, w150D6Packet0339_volumes08, w150D6Packet0339_volumes09, w150D6Packet0339_volumes10, w150D6Packet0339_volumes11, w150D6Packet0339_volumes12] <;> decide

def w150D6Packet0339 : List (ChamberPacket 5) := [w150D6Packet0339Packet]

theorem w150D6Packet0339_checked : w150D6Packet0339.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0339_misc w150D6Packet0339_vertices_all_standard w150D6Packet0339_planes_all w150D6Packet0339_pairs_all w150D6Packet0339_volumes_all, rfl⟩

theorem w150D6Packet0339_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0339) 32651735040000000000000 34151116800 = true := by decide +kernel


end Goldbach.DS7.Finite
