import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part098
import Goldbach.DoubleSieve7Data150MassD6Part099
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0338Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13132, 13658, 14710, 16692, 17524, 17884], 26⟩, [⟨![1588, 1588, 1588, 1980, 2028, 2028], 3⟩, ⟨![524, 524, 524, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 600, 676, 752], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![464, 554, 554, 660, 676, 692], 1⟩, ⟨![464, 464, 644, 660, 676, 692], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 566, 676, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![464, 558, 558, 660, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 574, 676, 676], 1⟩, ⟨![472, 472, 644, 660, 676, 676], 1⟩, ⟨![472, 558, 558, 660, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 5], ![0, 1, 2, 4, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 4, 6, 5], ![0, 9, 2, 4, 7, 6], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 11, 4, 6, 5], ![0, 9, 11, 4, 7, 6], ![0, 9, 11, 13, 6, 5], ![0, 9, 11, 13, 12, 5], ![0, 9, 11, 14, 7, 6], ![0, 9, 11, 14, 13, 6], ![0, 15, 8, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 17, 11, 12], ![0, 15, 16, 17, 18, 12], ![0, 19, 9, 10, 11, 12], ![0, 19, 9, 11, 13, 12], ![0, 19, 9, 11, 14, 13], ![0, 19, 16, 10, 11, 12], ![0, 19, 16, 17, 11, 12], ![0, 19, 16, 17, 18, 12], ![0, 19, 20, 11, 13, 12], ![0, 19, 20, 11, 14, 13], ![0, 19, 20, 17, 11, 12], ![0, 19, 20, 17, 18, 12], ![0, 19, 20, 21, 13, 12], ![0, 19, 20, 21, 18, 12]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨28392, 0⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 42⟩], ⟨0, 26412⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨55428, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 1116⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80988, 0⟩⟩, [0, 1, 2, 3], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨28392, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨227, 0⟩, ⟨98, 0⟩, ⟨98, 0⟩, ⟨129, 0⟩, ⟨0, 2370⟩], ⟨0, 1293072⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨0, 564⟩], ⟨4254456, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 46⟩], ⟨0, 27528⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨105, 0⟩, ⟨105, 0⟩, ⟨86, 0⟩, ⟨86, 0⟩], ⟨264168, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 141⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨2162, 0⟩], ⟨1358496, 0⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨56, 0⟩, ⟨49, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨132084, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1739⟩, ⟨0, 4606⟩, ⟨0, 0⟩, ⟨0, 1935⟩, ⟨97290, 0⟩], ⟨61132320, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨26085, 0⟩, ⟨36848, 0⟩, ⟨32242, 0⟩, ⟨29025, 0⟩, ⟨0, 8460⟩], ⟨63816840, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2303, 0⟩, ⟨2303, 0⟩, ⟨1935, 0⟩, ⟨6345, 0⟩], ⟨8924940, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨645, 0⟩, ⟨784, 0⟩, ⟨686, 0⟩, ⟨645, 0⟩, ⟨0, 1560⟩], ⟨490680, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [12, 13, 24], [14, 15, 25]⟩,
      ⟨⟨![⟨1739, 0⟩, ⟨2401, 0⟩, ⟨2205, 0⟩, ⟨1935, 0⟩, ⟨1935, 0⟩], ⟨5943780, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 15⟩, ⟨42, 0⟩], ⟨85188, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨115464, 0⟩⟩, [16], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨32244, 0⟩⟩, [16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨480, 0⟩, ⟨705, 0⟩, ⟨705, 0⟩, ⟨574, 0⟩, ⟨630, 0⟩], ⟨1805160, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨287, 0⟩, ⟨315, 0⟩], ⟨902580, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [20, 26], [21, 22, 27, 28]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 27, 31], [22, 28, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨30420, 0⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [23, 24, 25, 29, 30, 33], [26, 27, 28, 31, 32, 34]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨33564, 0⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨0, 73884⟩⟩, [29], [30]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨51, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨134724, 0⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩], ⟨33564, 0⟩⟩, [31, 32], [33, 34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 14, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [14, 14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 17, 17, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [17, 17, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [18, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [19, 19, 19, 20, 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [22, 22, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [24, 23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [23, 23, 23, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [25, 25, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [26, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21], [27, 27, 28, 28, 28, 29, 29, 29, 29, 29, 29], [17, 28, 28, 28, 29, 29, 29, 29, 29, 29], [28, 28, 28, 29, 29, 29, 29, 29, 29], [25, 25, 30, 30, 30, 30, 30, 30], [26, 30, 30, 30, 30, 30, 30], [30, 30, 30, 30, 30, 30], [31, 28, 28, 32, 32], [28, 28, 32, 32], [26, 33, 33], [33, 33], [28], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0588 w150MassD6Chunk0588_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0589 w150MassD6Chunk0589_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0590 w150MassD6Chunk0590_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0591 w150MassD6Chunk0591_checked ⟨8, by decide⟩],
    161390602950985728260060282036118072660851465084627823926021712131999427030078380030058104525554420771629845174714105856⟩

theorem w150D6Packet0338_misc : w150D6Packet0338Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0338_vertices01 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices02 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices03 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices04 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices05 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices06 : sliceAll w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0338_vertices_all : sliceLedger w150D6Packet0338Packet.geometry.vertices (fastVertexTest w150D6Packet0338Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_vertices01, w150D6Packet0338_vertices02, w150D6Packet0338_vertices03, w150D6Packet0338_vertices04, w150D6Packet0338_vertices05, w150D6Packet0338_vertices06] <;> decide

theorem w150D6Packet0338_vertices_all_standard : sliceLedger w150D6Packet0338Packet.geometry.vertices (w150D6Packet0338Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0338_vertices_all

theorem w150D6Packet0338_planes01 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes02 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes03 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes04 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes05 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes06 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes07 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes08 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes09 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes10 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes11 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0338_planes12 : sliceAll w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 33 1 = true := by
  decide +kernel

theorem w150D6Packet0338_planes_all : sliceLedger w150D6Packet0338Packet.geometry.planes (fun G => G.check w150D6Packet0338Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_planes01, w150D6Packet0338_planes02, w150D6Packet0338_planes03, w150D6Packet0338_planes04, w150D6Packet0338_planes05, w150D6Packet0338_planes06, w150D6Packet0338_planes07, w150D6Packet0338_planes08, w150D6Packet0338_planes09, w150D6Packet0338_planes10, w150D6Packet0338_planes11, w150D6Packet0338_planes12] <;> decide

theorem w150D6Packet0338_pairs01 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs02 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs03 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs04 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs05 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs06 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs07 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs08 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs09 : sliceAll (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0338_pairs_all : sliceLedger (List.range w150D6Packet0338Packet.geometry.faces.length) w150D6Packet0338Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_pairs01, w150D6Packet0338_pairs02, w150D6Packet0338_pairs03, w150D6Packet0338_pairs04, w150D6Packet0338_pairs05, w150D6Packet0338_pairs06, w150D6Packet0338_pairs07, w150D6Packet0338_pairs08, w150D6Packet0338_pairs09] <;> decide

theorem w150D6Packet0338_volumes01 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes02 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes03 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes04 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes05 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes06 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes07 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes08 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes09 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes10 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes11 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes12 : sliceAll (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0338_volumes_all : sliceLedger (List.finRange w150D6Packet0338Packet.masses.length) (w150D6Packet0338Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0338_volumes01, w150D6Packet0338_volumes02, w150D6Packet0338_volumes03, w150D6Packet0338_volumes04, w150D6Packet0338_volumes05, w150D6Packet0338_volumes06, w150D6Packet0338_volumes07, w150D6Packet0338_volumes08, w150D6Packet0338_volumes09, w150D6Packet0338_volumes10, w150D6Packet0338_volumes11, w150D6Packet0338_volumes12] <;> decide

def w150D6Packet0338 : List (ChamberPacket 5) := [w150D6Packet0338Packet]

theorem w150D6Packet0338_checked : w150D6Packet0338.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0338_misc w150D6Packet0338_vertices_all_standard w150D6Packet0338_planes_all w150D6Packet0338_pairs_all w150D6Packet0338_volumes_all, rfl⟩

theorem w150D6Packet0338_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0338) 32651735040000000000000 532256524800 = true := by decide +kernel


end Goldbach.DS7.Finite
