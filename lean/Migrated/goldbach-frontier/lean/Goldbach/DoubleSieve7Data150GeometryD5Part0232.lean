import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0232 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4596, 6664, 6770, 6790, 11180], 10⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![456, 672, 676, 680, 1116], 1⟩, ⟨![456, 672, 678, 678, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 1, 3, 4], ![0, 6, 1, 4, 5], ![0, 6, 7, 1, 5], ![0, 6, 7, 8, 1], ![0, 6, 9, 7, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨8112, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨8, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨14196, 0⟩⟩, [3], [6]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨8112, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [3, 3, 3, 3], [4, 4, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨32, by decide⟩],
    14134775043854942629325867178646250637914228436595563124189392686093959168⟩,
  ⟨⟨⟨![3208, 4636, 4740, 4780, 7836], 7⟩, [⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![464, 660, 676, 684, 1116], 1⟩, ⟨![456, 668, 676, 684, 1116], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 2, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3600⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨35, by decide⟩],
    14134775043854942629325867178646250637914228446499083438472434885253398528⟩,
  ⟨⟨⟨![3660, 5292, 5418, 5430, 9000], 8⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 684, 684, 1116], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 684, 1124], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4], ![0, 5, 6, 7, 1]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2916⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨39, by decide⟩],
    14134775043854942629325867178646250637914228446499234554199884514876981248⟩,
  ⟨⟨⟨![2284, 3304, 3382, 3386, 5644], 5⟩, [⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨40, by decide⟩],
    14134775043854942629325867178646228859842745506437572898225008881711448064⟩]

theorem w150D5Packet0232_fast : w150D5Packet0232.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0232_checked : w150D5Packet0232.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0232_fast

theorem w150D5Packet0232_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0232) 96745881600000000 783360 = true := by decide +kernel

def w150D5Packet0233 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7196, 7992, 8384, 9678, 9950], 12⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 5, 2, 4], ![0, 7, 5, 6, 4], ![0, 8, 3, 11, 9], ![0, 8, 3, 9, 4], ![0, 8, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19056⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5046⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 43752⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨61, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨57900, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 67800⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨39, 0⟩], ⟨20718, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨12120, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨2633, 0⟩, ⟨0, 0⟩, ⟨0, 234⟩], ⟨1581792, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨330, 0⟩, ⟨2915, 0⟩, ⟨282, 0⟩, ⟨330, 0⟩], ⟨2596992, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [3, 7, 7, 7], [7, 7, 7], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0165 w150MassD5Chunk0165_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨5, by decide⟩],
    14134775043854942629325843794620706685612025379488013472044577467519729664⟩,
  ⟨⟨⟨![6228, 7992, 8552, 9872, 10556], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 6, 2], ![0, 7, 8, 9, 2], ![0, 8, 1, 2, 3], ![0, 8, 1, 6, 2], ![0, 8, 9, 2, 3], ![0, 8, 9, 10, 3], ![0, 8, 11, 1, 3], ![0, 8, 11, 10, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨31584, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨6, 0⟩, ⟨0, 165⟩], ⟨0, 293604⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 27528⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 146928⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1155, 0⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨816888, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨4, 0⟩, ⟨0, 106⟩], ⟨0, 906492⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 220⟩, ⟨0, 159⟩, ⟨0, 159⟩], ⟨0, 473028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨0, 32244⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨17, by decide⟩],
    14134775043854942629325843794620706685612025379488089029908298983796637696⟩]

theorem w150D5Packet0233_fast : w150D5Packet0233.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0233_checked : w150D5Packet0233.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0233_fast

theorem w150D5Packet0233_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0233) 96745881600000000 3223231488 = true := by decide +kernel


end Goldbach.DS7.Finite
