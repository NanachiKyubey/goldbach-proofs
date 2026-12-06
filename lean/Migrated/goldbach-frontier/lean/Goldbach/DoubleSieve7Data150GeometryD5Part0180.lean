import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part022
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0180 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5982, 7002, 9024, 10320, 10872], 12⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4], ![0, 11, 1, 3, 4]], [
      ⟨⟨![⟨20, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨47928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨18, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49500, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3600⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 45696⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1242⟩⟩, [3, 5, 6, 9], [4, 7, 8, 10]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨49296, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩], ⟨44328, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 42096⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46812, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 4, 4, 7, 7, 7], [4, 4, 7, 7, 7], [8, 7, 7, 7], [7, 7, 7], [4, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨0, by decide⟩],
    14134775254479525966440217190456413603811759124720941859756862723539861504⟩,
  ⟨⟨⟨![7951, 9261, 11508, 14344, 14536], 16⟩, [⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![456, 558, 786, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 2, 3], ![0, 9, 11, 5, 4], ![0, 9, 11, 12, 4], ![0, 13, 1, 2, 3], ![0, 13, 1, 6, 3], ![0, 13, 10, 2, 3], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 15, 7, 4], ![0, 14, 15, 12, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 12, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨51, 0⟩], ⟨140184, 0⟩⟩, [0, 2, 3, 6], [1, 4, 5, 7]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 51⟩], ⟨42912, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨91548, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 53⟩, ⟨0, 50⟩, ⟨0, 0⟩], ⟨0, 90000⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 94284⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨1548, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 16212⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩], ⟨15720, 0⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨55800, 0⟩⟩, [6, 7, 8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨59808, 0⟩⟩, [8, 11, 12, 13], [9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 3828⟩⟩, [9, 14, 15, 18], [10, 16, 17, 19]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 17124⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 28572⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 32652⟩⟩, [14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨81288, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 0, 0, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 4, 5, 5, 7, 7, 7, 8, 8, 8, 8, 8, 8], [4, 5, 5, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 8, 8, 8, 8, 8, 8], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8], [11, 12, 9, 9, 9, 9, 9, 9], [12, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9], [6, 10, 10, 13, 13], [10, 10, 13, 13], [13, 14, 14], [14, 14], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨20, by decide⟩],
    14134775254479525966440217190456413603811759134624462174039904922699300864⟩]

theorem w150D5Packet0180_fast : w150D5Packet0180.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0180_checked : w150D5Packet0180.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0180_fast

theorem w150D5Packet0180_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0180) 96745881600000000 3387472896 = true := by decide +kernel

def w150D5Packet0181 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8520, 9880, 11272, 13424, 14504], 16⟩, [⟨![619, 619, 676, 786, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 3], ![0, 7, 8, 9, 2], ![0, 7, 8, 1, 2], ![0, 7, 10, 9, 2], ![0, 7, 10, 2, 3], ![0, 7, 10, 11, 3], ![0, 12, 9, 2, 5], ![0, 12, 9, 13, 5], ![0, 12, 1, 2, 5], ![0, 12, 1, 6, 5], ![0, 12, 8, 9, 2], ![0, 12, 8, 1, 2], ![0, 14, 9, 2, 5], ![0, 14, 9, 13, 5], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 4], ![0, 14, 15, 3, 4], ![0, 14, 15, 11, 3], ![0, 14, 10, 9, 2], ![0, 14, 10, 2, 3], ![0, 14, 10, 11, 3]], [
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 2581⟩, ⟨0, 2793⟩], ⟨0, 7276464⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2581⟩, ⟨0, 2809⟩, ⟨0, 5488⟩, ⟨0, 2793⟩], ⟨0, 9241596⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨155, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨149040, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [0, 1, 2, 3], [4, 5, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨57, 0⟩], ⟨188604, 0⟩⟩, [0, 1, 2, 3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 53⟩, ⟨0, 41⟩, ⟨0, 41⟩], ⟨0, 118128⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 8148⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 31332⟩⟩, [4, 9, 10, 13], [5, 11, 12, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨157272, 0⟩⟩, [4, 5, 9, 10, 11, 12, 13, 14], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨19, 0⟩], ⟨47472, 0⟩⟩, [6, 15, 16, 21], [7, 17, 18, 22]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨153216, 0⟩⟩, [6, 15, 16, 21], [8, 19, 20, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨150072, 0⟩⟩, [7, 17, 18, 22], [8, 19, 20, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 8⟩], ⟨62664, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 102⟩, ⟨0, 102⟩], ⟨0, 149124⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨0, 102⟩, ⟨0, 2499⟩, ⟨196, 0⟩], ⟨0, 1535268⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 98⟩], ⟨0, 111504⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 897⟩, ⟨0, 973⟩, ⟨0, 935⟩, ⟨0, 969⟩], ⟨0, 2551224⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨70, 0⟩, ⟨51, 0⟩, ⟨19, 0⟩], ⟨112548, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨50, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨132300, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [12, 7, 7, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 13, 13, 8, 8, 8, 8, 8, 8, 8, 8, 8], [14, 15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8], [15, 15, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8], [16, 9, 9, 10, 10, 17, 17, 17], [9, 9, 10, 10, 17, 17, 17], [18, 11, 11, 19, 19, 19], [11, 11, 19, 19, 19], [20, 21, 21, 21], [21, 21, 21], [9, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0129 w150MassD5Chunk0129_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0130 w150MassD5Chunk0130_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨3, by decide⟩],
    14134775254479525966440217190456413603809162976291693335408511361770061824⟩,
  ⟨⟨⟨![4080, 4880, 5424, 7136, 7280], 8⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨100, 0⟩, ⟨49, 0⟩], ⟨168828, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨134352, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨7, by decide⟩],
    14134775254479525966440217190456413603809162986195213649691553560929501184⟩]

theorem w150D5Packet0181_fast : w150D5Packet0181.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0181_checked : w150D5Packet0181.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0181_fast

theorem w150D5Packet0181_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0181) 96745881600000000 3373286400 = true := by decide +kernel

def w150D5Packet0182 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8172, 9764, 11508, 13700, 14456], 16⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![562, 562, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 5, 3], ![0, 2, 7, 8, 9], ![0, 2, 7, 10, 9], ![0, 2, 10, 3, 4], ![0, 2, 10, 9, 4], ![0, 2, 5, 7, 10], ![0, 2, 5, 10, 3], ![0, 11, 1, 2, 4], ![0, 11, 2, 8, 9], ![0, 11, 2, 9, 4], ![0, 11, 12, 1, 4], ![0, 11, 12, 9, 4], ![0, 11, 12, 13, 9], ![0, 12, 1, 3, 4], ![0, 12, 1, 6, 3], ![0, 12, 10, 3, 4], ![0, 12, 10, 9, 4], ![0, 12, 14, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 15, 6, 3], ![0, 12, 15, 10, 3], ![0, 12, 15, 14, 10]], [
      ⟨⟨![⟨2640, 0⟩, ⟨2750, 0⟩, ⟨2593, 0⟩, ⟨2695, 0⟩], ⟨7207548, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1320, 0⟩, ⟨1375, 0⟩, ⟨96, 0⟩, ⟨0, 0⟩], ⟨1584876, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 64524⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨68952, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 82404⟩⟩, [0, 1, 2, 9], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 34476⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 27276⟩⟩, [3, 4, 7, 10], [5, 6, 8, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3600, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 23124⟩⟩, [3, 4, 5, 6, 7, 8, 10, 11], [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 98⟩, ⟨0, 64⟩, ⟨735, 0⟩, ⟨833, 0⟩], ⟨1155516, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 26724⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 146928⟩⟩, [12, 15, 16, 21], [13, 17, 18, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [12, 15, 16, 21], [14, 19, 20, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [13, 17, 18, 22], [14, 19, 20, 23]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨25, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨52788, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 392⟩, ⟨0, 440⟩], ⟨0, 622932⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 897⟩, ⟨0, 973⟩, ⟨0, 255⟩, ⟨0, 289⟩], ⟨0, 1482264⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨35, 0⟩, ⟨0, 120⟩, ⟨0, 136⟩], ⟨0, 172452⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 8802⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [2, 2, 4, 4, 4, 12, 12, 12, 12, 12, 12, 12, 12, 12], [6, 9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12], [9, 9, 9, 12, 12, 12, 12, 12, 12, 12, 12, 12], [13, 14, 12, 12, 12, 12, 12, 12, 12, 12, 12], [15, 12, 12, 12, 12, 12, 12, 12, 12, 12], [12, 12, 12, 12, 12, 12, 12, 12, 12], [16, 13, 13, 14, 14, 17, 17, 17], [13, 13, 14, 14, 17, 17, 17], [18, 15, 15, 19, 19, 19], [15, 15, 19, 19, 19], [20, 21, 21, 21], [21, 21, 21], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0131 w150MassD5Chunk0131_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0132 w150MassD5Chunk0132_checked ⟨7, by decide⟩],
    14134775254479525966440217190456413603809162976291674445942597475375251456⟩]

theorem w150D5Packet0182_fast : w150D5Packet0182.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0182_checked : w150D5Packet0182.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0182_fast

theorem w150D5Packet0182_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0182) 96745881600000000 438841344 = true := by decide +kernel


end Goldbach.DS7.Finite
