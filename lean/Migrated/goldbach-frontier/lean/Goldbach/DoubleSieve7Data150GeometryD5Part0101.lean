import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0101 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6720, 7416, 9328, 9440, 17496], 14⟩, [⟨![456, 456, 672, 676, 1340], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 5, 4, 6], ![0, 1, 5, 6, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 7], ![0, 9, 10, 3, 7], ![0, 10, 3, 4, 6], ![0, 10, 3, 7, 6], ![0, 10, 11, 4, 6], ![0, 9, 1, 7, 6], ![0, 9, 1, 6, 8], ![0, 9, 11, 6, 8], ![0, 9, 11, 12, 8], ![0, 9, 11, 12, 13], ![0, 9, 12, 1, 8], ![0, 9, 10, 7, 6], ![0, 9, 10, 11, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨1, 0⟩, ⟨24, 0⟩, ⟨36, 0⟩], ⟨56880, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨24336, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨65400, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨1, 0⟩, ⟨58, 0⟩, ⟨36, 0⟩], ⟨95232, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨36, 0⟩], ⟨16584, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩, ⟨36, 0⟩], ⟨18528, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨18, 0⟩], ⟨9264, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1356, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩], ⟨25920, 0⟩⟩, [6, 7, 8], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 46104⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨105, 0⟩], ⟨76404, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨38, 0⟩, ⟨3, 0⟩], ⟨30300, 0⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨38, 0⟩, ⟨108, 0⟩], ⟨101280, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨666, 0⟩], ⟨491280, 0⟩⟩, [12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨49440, 0⟩⟩, [12, 13], [17]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 17⟩, ⟨0, 192⟩, ⟨18, 0⟩], ⟨0, 116400⟩⟩, [12, 13], [18, 19]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨19, 0⟩, ⟨684, 0⟩, ⟨1944, 0⟩], ⟨1823040, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨108, 0⟩, ⟨3, 0⟩, ⟨703, 0⟩, ⟨1998, 0⟩], ⟨1873680, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 12624⟩⟩, [14, 15, 16], [17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 38⟩, ⟨0, 108⟩], ⟨0, 101280⟩⟩, [14, 15, 16], [18, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩, ⟨54, 0⟩], ⟨50640, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 18⟩, ⟨0, 228⟩, ⟨0, 18⟩], ⟨0, 165840⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨69, 0⟩, ⟨0, 1⟩, ⟨34, 0⟩, ⟨1224, 0⟩], ⟨881280, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14], [15, 16, 16, 16, 17, 18, 18], [16, 16, 16, 17, 18, 18], [19, 20, 21, 22, 22], [23, 21, 22, 22], [21, 22, 22], [24, 24], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨26, by decide⟩],
    14134775254479530674266588882545240803885914746290659282973271159782506496⟩,
  ⟨⟨⟨![5512, 6396, 7960, 8088, 15244], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 9, 4, 5], ![0, 10, 9, 11, 5], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6]], [
      ⟨⟨![⟨18, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨22032, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 37⟩], ⟨0, 26136⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨14280, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨15480, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨26136, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 21⟩], ⟨0, 7368⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨18384, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [4, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0068 w150MassD5Chunk0068_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨6, by decide⟩],
    14134775254479530674266588882545240803885914746290659873268518568534736896⟩]

theorem w150D5Packet0101_fast : w150D5Packet0101.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0101_checked : w150D5Packet0101.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0101_fast

theorem w150D5Packet0101_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0101) 96745881600000000 151093248 = true := by decide +kernel

def w150D5Packet0102 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5496, 5524, 7948, 8088, 16144], 12⟩, [⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3348⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 5808⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3348⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨5, 0⟩], ⟨204, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨18, by decide⟩],
    14134775254479530674266588882545240803885914746290659910152999516699099136⟩,
  ⟨⟨⟨![3652, 3660, 5288, 5392, 10808], 8⟩, [⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 456, 662, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨2472, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1152, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨1152, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨22, by decide⟩],
    14134775254479530674266588882545235359368044011275244496159280608407715840⟩,
  ⟨⟨⟨![5064, 5208, 5328, 6144, 7056], 8⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨26, by decide⟩],
    14134775254479530674266542114493532224241648681985339810437697819088257024⟩]

theorem w150D5Packet0102_fast : w150D5Packet0102.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0102_checked : w150D5Packet0102.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0102_fast

theorem w150D5Packet0102_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0102) 96745881600000000 216883200 = true := by decide +kernel


end Goldbach.DS7.Finite
