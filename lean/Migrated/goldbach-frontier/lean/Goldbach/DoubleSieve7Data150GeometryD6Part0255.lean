import Goldbach.DoubleSieve7FiniteCutCheck
import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150MassD6Part066
import Goldbach.DoubleSieve7Data150MassD6Part067
import Goldbach.DoubleSieve7Data150Tables

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0255Packet : ChamberPacket 5 :=
  ⟨⟨⟨![13244, 13714, 14654, 16740, 17316, 17932], 26⟩, [⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![524, 524, 524, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 616, 660, 752], 1⟩, ⟨![524, 524, 524, 604, 672, 752], 1⟩, ⟨![468, 468, 636, 660, 672, 696], 1⟩, ⟨![468, 552, 552, 660, 672, 696], 1⟩, ⟨![480, 480, 612, 660, 660, 708], 1⟩, ⟨![480, 546, 546, 660, 660, 708], 1⟩, ⟨![524, 524, 524, 660, 672, 696], 1⟩, ⟨![558, 558, 558, 582, 660, 684], 1⟩, ⟨![558, 558, 558, 570, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![468, 558, 558, 660, 672, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![480, 558, 558, 660, 660, 684], 1⟩, ⟨![1592, 1592, 1592, 1980, 2016, 2028], 3⟩, ⟨![558, 558, 558, 578, 672, 676], 1⟩, ⟨![476, 476, 640, 660, 672, 676], 1⟩, ⟨![476, 558, 558, 660, 672, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 4, 5], ![0, 9, 2, 6, 7, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 13, 6, 4, 5], ![0, 9, 13, 6, 7, 5], ![0, 9, 13, 11, 4, 5], ![0, 9, 13, 11, 12, 5], ![0, 9, 13, 14, 7, 5], ![0, 9, 13, 14, 12, 5], ![0, 15, 8, 3, 4, 5], ![0, 15, 10, 3, 4, 5], ![0, 15, 10, 11, 4, 5], ![0, 15, 10, 11, 12, 5], ![0, 15, 16, 10, 11, 12], ![0, 15, 16, 17, 11, 12], ![0, 15, 16, 17, 18, 12], ![0, 19, 9, 10, 11, 12], ![0, 19, 9, 13, 11, 12], ![0, 19, 9, 13, 14, 12], ![0, 19, 16, 10, 11, 12], ![0, 19, 16, 17, 11, 12], ![0, 19, 16, 17, 18, 12], ![0, 19, 20, 13, 11, 12], ![0, 19, 20, 13, 14, 12], ![0, 19, 20, 17, 11, 12], ![0, 19, 20, 17, 18, 12], ![0, 19, 20, 21, 14, 12], ![0, 19, 20, 21, 18, 12]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩], ⟨0, 9240⟩⟩, [0, 4], [1, 2, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨14, 0⟩], ⟨11220, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨21252, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨10092, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨81804, 0⟩⟩, [0, 1, 2, 3], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [1, 5, 10], [2, 6, 11]⟩,
      ⟨⟨![⟨187, 0⟩, ⟨82, 0⟩, ⟨82, 0⟩, ⟨105, 0⟩, ⟨802, 0⟩], ⟨786288, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨533, 0⟩, ⟨533, 0⟩, ⟨385, 0⟩, ⟨0, 312⟩], ⟨736296, 0⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨50, 0⟩], ⟨43752, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨108756, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨408, 0⟩, ⟨615, 0⟩, ⟨615, 0⟩, ⟨490, 0⟩, ⟨490, 0⟩], ⟨1522584, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩, ⟨0, 650⟩], ⟨0, 514656⟩⟩, [7, 8, 9], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨204, 0⟩, ⟨328, 0⟩, ⟨287, 0⟩, ⟨245, 0⟩, ⟨245, 0⟩], ⟨761292, 0⟩⟩, [8, 12], [9, 13]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨35, 0⟩, ⟨76, 0⟩], ⟨135816, 0⟩⟩, [10, 11, 14], [12, 13, 15]⟩,
      ⟨⟨![⟨221, 0⟩, ⟨615, 0⟩, ⟨451, 0⟩, ⟨385, 0⟩, ⟨0, 312⟩], ⟨736296, 0⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 117⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 35⟩, ⟨0, 650⟩], ⟨0, 514656⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 15⟩, ⟨42, 0⟩], ⟨85188, 0⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨56, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨115464, 0⟩⟩, [16], [20, 21, 22]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 13476⟩⟩, [16, 17, 18, 19, 20, 21, 22], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨480, 0⟩, ⟨705, 0⟩, ⟨705, 0⟩, ⟨574, 0⟩, ⟨630, 0⟩], ⟨1805160, 0⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨41, 0⟩, ⟨45, 0⟩], ⟨128940, 0⟩⟩, [17, 18, 19], [20, 21, 22]⟩,
      ⟨⟨![⟨240, 0⟩, ⟨376, 0⟩, ⟨329, 0⟩, ⟨287, 0⟩, ⟨315, 0⟩], ⟨902580, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [20, 26], [21, 22, 27, 28]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨131580, 0⟩⟩, [21, 27, 31], [22, 28, 32]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [23], [24, 25]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩], ⟨10092, 0⟩⟩, [23, 24, 25, 29, 30, 33], [26, 27, 28, 31, 32, 34]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨111396, 0⟩⟩, [23, 24, 25], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9900⟩⟩, [24, 29], [25, 30]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 9516⟩⟩, [26, 27, 28], [29, 30, 31, 32, 33, 34]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨43, 0⟩, ⟨39, 0⟩, ⟨39, 0⟩, ⟨35, 0⟩], ⟨111396, 0⟩⟩, [29, 30], [33, 34]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 35⟩], ⟨0, 9516⟩⟩, [31, 32], [33, 34]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 0, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 10, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 11, 11, 11, 11, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [5, 13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 13, 14, 14, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [15, 15, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [13, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [16, 16, 16, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [19, 19, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [21, 20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [20, 20, 20, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [22, 22, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [23, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], [24, 24, 25, 25, 25, 26, 26, 26, 26, 26, 26], [27, 25, 25, 25, 26, 26, 26, 26, 26, 26], [25, 25, 25, 26, 26, 26, 26, 26, 26], [22, 22, 28, 28, 28, 28, 28, 28], [23, 28, 28, 28, 28, 28, 28], [28, 28, 28, 28, 28, 28], [27, 25, 25, 29, 29], [25, 25, 29, 29], [23, 30, 30], [30, 30], [25], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0396 w150MassD6Chunk0396_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0397 w150MassD6Chunk0397_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0398 w150MassD6Chunk0398_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0399 w150MassD6Chunk0399_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901347981691429725768389903108665765856223729410283974294220075582979438647310748221440⟩

theorem w150D6Packet0255_misc : w150D6Packet0255Packet.miscTest witness150Geometry = true := by decide +kernel

theorem w150D6Packet0255_vertices01 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 0 4 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices02 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 4 4 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices03 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 8 4 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices04 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 12 4 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices05 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 16 4 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices06 : sliceAll w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 20 2 = true := by
  decide +kernel

theorem w150D6Packet0255_vertices_all : sliceLedger w150D6Packet0255Packet.geometry.vertices (fastVertexTest w150D6Packet0255Packet witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_vertices01, w150D6Packet0255_vertices02, w150D6Packet0255_vertices03, w150D6Packet0255_vertices04, w150D6Packet0255_vertices05, w150D6Packet0255_vertices06] <;> decide

theorem w150D6Packet0255_vertices_all_standard : sliceLedger w150D6Packet0255Packet.geometry.vertices (w150D6Packet0255Packet.vertexTest witness150Geometry) 0 [4, 4, 4, 4, 4, 2] = true := by
  simpa only [fastVertexTest_eq] using w150D6Packet0255_vertices_all

theorem w150D6Packet0255_planes01 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes02 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes03 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes04 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes05 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes06 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes07 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes08 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes09 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes10 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0255_planes11 : sliceAll w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 30 1 = true := by
  decide +kernel

theorem w150D6Packet0255_planes_all : sliceLedger w150D6Packet0255Packet.geometry.planes (fun G => G.check w150D6Packet0255Packet.geometry) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_planes01, w150D6Packet0255_planes02, w150D6Packet0255_planes03, w150D6Packet0255_planes04, w150D6Packet0255_planes05, w150D6Packet0255_planes06, w150D6Packet0255_planes07, w150D6Packet0255_planes08, w150D6Packet0255_planes09, w150D6Packet0255_planes10, w150D6Packet0255_planes11] <;> decide

theorem w150D6Packet0255_pairs01 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 0 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs02 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 4 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs03 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 8 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs04 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 12 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs05 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 16 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs06 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 20 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs07 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 24 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs08 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 28 4 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs09 : sliceAll (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 32 3 = true := by
  decide +kernel

theorem w150D6Packet0255_pairs_all : sliceLedger (List.range w150D6Packet0255Packet.geometry.faces.length) w150D6Packet0255Packet.pairTests 0 [4, 4, 4, 4, 4, 4, 4, 4, 3] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_pairs01, w150D6Packet0255_pairs02, w150D6Packet0255_pairs03, w150D6Packet0255_pairs04, w150D6Packet0255_pairs05, w150D6Packet0255_pairs06, w150D6Packet0255_pairs07, w150D6Packet0255_pairs08, w150D6Packet0255_pairs09] <;> decide

theorem w150D6Packet0255_volumes01 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes02 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 3 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes03 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 6 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes04 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 9 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes05 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 12 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes06 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 15 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes07 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 18 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes08 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 21 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes09 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 24 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes10 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 27 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes11 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 30 3 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes12 : sliceAll (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 33 2 = true := by
  decide +kernel

theorem w150D6Packet0255_volumes_all : sliceLedger (List.finRange w150D6Packet0255Packet.masses.length) (w150D6Packet0255Packet.massTest witness150Geometry [1, 2, 3, 4, 5]) 0 [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2] = true := by
  simp only [sliceLedger, Nat.reduceAdd, Bool.true_and, Bool.and_self, w150D6Packet0255_volumes01, w150D6Packet0255_volumes02, w150D6Packet0255_volumes03, w150D6Packet0255_volumes04, w150D6Packet0255_volumes05, w150D6Packet0255_volumes06, w150D6Packet0255_volumes07, w150D6Packet0255_volumes08, w150D6Packet0255_volumes09, w150D6Packet0255_volumes10, w150D6Packet0255_volumes11, w150D6Packet0255_volumes12] <;> decide

def w150D6Packet0255 : List (ChamberPacket 5) := [w150D6Packet0255Packet]

theorem w150D6Packet0255_checked : w150D6Packet0255.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true :=
  Bool.and_eq_true_iff.mpr ⟨ChamberPacket.check_of_slices w150D6Packet0255_misc w150D6Packet0255_vertices_all_standard w150D6Packet0255_planes_all w150D6Packet0255_pairs_all w150D6Packet0255_volumes_all, rfl⟩

theorem w150D6Packet0255_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0255) 32651735040000000000000 1326667046400 = true := by decide +kernel


end Goldbach.DS7.Finite
