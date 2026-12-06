import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part029
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0242 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7038, 8080, 8096, 9796, 10190], 12⟩, [⟨![660, 672, 672, 798, 798], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 794, 794], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 2, 4], ![0, 7, 5, 4, 6], ![0, 7, 8, 4, 6], ![0, 7, 8, 9, 6], ![0, 7, 10, 5, 6], ![0, 7, 10, 9, 6], ![0, 11, 1, 5, 6], ![0, 11, 10, 5, 6], ![0, 11, 10, 9, 6]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨609708, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 9306⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 931⟩, ⟨935, 0⟩, ⟨0, 30⟩], ⟨0, 18612⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 2797⟩, ⟨2703, 0⟩, ⟨0, 94⟩], ⟨0, 132900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨4260, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩, ⟨0, 47⟩], ⟨0, 66450⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2814⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 18⟩], ⟨0, 25140⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 1470⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [7, 10], [8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨32904, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [11, 11], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0170 w150MassD5Chunk0170_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨7, by decide⟩],
    14134774938542652530044090943372869960888948862509522097084327329217380352⟩,
  ⟨⟨⟨![4100, 5384, 5400, 6732, 7184], 8⟩, [⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨146928, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 109968⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨11, by decide⟩],
    14134774938542652530044090943372869960888948862509597654948048845494288384⟩,
  ⟨⟨⟨![2284, 3364, 3376, 4486, 4490], 5⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨12, by decide⟩],
    14134774938542652530044090943372869960888948862509578765482134959099478016⟩,
  ⟨⟨⟨![4088, 5392, 5400, 6728, 7192], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3]], [
      ⟨⟨![⟨53, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨109056, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 39444⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨16, by decide⟩],
    14134774938542652530044090943372869960888948862509597950094828124940271616⟩]

theorem w150D5Packet0242_fast : w150D5Packet0242.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0242_checked : w150D5Packet0242.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0242_fast

theorem w150D5Packet0242_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0242) 96745881600000000 29457408 = true := by decide +kernel

def w150D5Packet0243 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6096, 8080, 8096, 10056, 10872], 12⟩, [⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨30672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49500, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4716, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨2, 0⟩], ⟨40104, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨2700, 0⟩⟩, [4, 6, 7, 8], [5, 9, 10, 11]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨57, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨135036, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [3, 6, 6, 5, 5], [6, 6, 5, 5], [5, 7, 7], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨28, by decide⟩],
    14134774938542652530044090943372521511745221821523011454496817994291740672⟩,
  ⟨⟨⟨![4398, 6060, 6072, 7368, 8502], 9⟩, [⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 672, 676, 786, 1010], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨0, 912⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 30672⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29100, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨0, 2484⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨34, by decide⟩],
    14134774938542652530044090943372347287173358301029718206697812928967475200⟩,
  ⟨⟨⟨![6416, 6744, 7460, 7644, 7736], 10⟩, [⟨![660, 672, 756, 756, 756], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 15768⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨31584, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨45984, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0171 w150MassD5Chunk0171_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨0, by decide⟩],
    14134774938542650960768680480729573194675738396571654366078279869897113600⟩]

theorem w150D5Packet0243_fast : w150D5Packet0243.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0243_checked : w150D5Packet0243.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0243_fast

theorem w150D5Packet0243_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0243) 96745881600000000 77744128 = true := by decide +kernel

def w150D5Packet0244 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5096, 5392, 5828, 6012, 6472], 8⟩, [⟨![660, 676, 739, 739, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨43, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨23472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 23472⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨4, by decide⟩],
    14134774938542650960768680480728876296388284314598481374882259608600051712⟩,
  ⟨⟨⟨![7552, 8088, 8404, 9064, 10092], 12⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 6, 2, 5], ![0, 7, 8, 2, 5], ![0, 7, 8, 9, 2], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 11, 2, 3], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 5], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 27528⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 4716⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 8⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 14916⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨27528, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 13344⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 38532⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 2, 2], [7, 7, 2, 2], [8, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0172 w150MassD5Chunk0172_checked ⟨16, by decide⟩],
    14134774938542650960768680480728876296388284319550241532023780708129439744⟩]

theorem w150D5Packet0244_fast : w150D5Packet0244.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0244_checked : w150D5Packet0244.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0244_fast

theorem w150D5Packet0244_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0244) 96745881600000000 623990784 = true := by decide +kernel


end Goldbach.DS7.Finite
