import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part012
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0103 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5607, 5829, 5976, 6852, 8136], 9⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![594, 660, 660, 786, 900], 1⟩, ⟨![627, 627, 660, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨32460, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨23880, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨35100, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨23880, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨32, by decide⟩],
    14134775254479530674266542114493183775097921640998753314839687688439726080⟩,
  ⟨⟨⟨![5571, 5817, 6012, 6828, 8172], 9⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![621, 621, 660, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 6, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6096, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨8736, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 26208⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨38, by decide⟩],
    14134775254479530674266542114493183775097921640998828872703409204716634112⟩,
  ⟨⟨⟨![4860, 5028, 5328, 6120, 7464], 8⟩, [⟨![621, 621, 660, 786, 912], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16848⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15276⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨42, by decide⟩],
    14134775254479530674266542114493009550526058120505535624904404139392368640⟩]

theorem w150D5Packet0103_fast : w150D5Packet0103.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0103_checked : w150D5Packet0103.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0103_fast

theorem w150D5Packet0103_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0103) 96745881600000000 469794816 = true := by decide +kernel

def w150D5Packet0104 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6804, 7584, 7992, 9096, 11724], 12⟩, [⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 2⟩], ⟨7368, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 30⟩], ⟨0, 60840⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 32⟩], ⟨0, 53472⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 40110⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩], ⟨0, 47478⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1926⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 0, 0], [0, 0], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0069 w150MassD5Chunk0069_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨7, by decide⟩],
    14134775254479530674266542114493009550526058120505535920051183418838351872⟩]

theorem w150D5Packet0104_fast : w150D5Packet0104.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0104_checked : w150D5Packet0104.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0104_fast

theorem w150D5Packet0104_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0104) 96745881600000000 1805276160 = true := by decide +kernel

def w150D5Packet0105 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9570, 9962, 10656, 11580, 15832], 16⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![570, 570, 660, 786, 1014], 1⟩, ⟨![582, 582, 660, 786, 990], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![558, 582, 660, 786, 1014], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4], ![0, 11, 12, 6, 4], ![0, 11, 12, 9, 4], ![0, 11, 12, 13, 9], ![0, 14, 1, 5, 4], ![0, 14, 1, 6, 4], ![0, 14, 10, 5, 4], ![0, 14, 10, 9, 4], ![0, 14, 12, 6, 4], ![0, 14, 12, 9, 4], ![0, 14, 12, 13, 9], ![0, 14, 15, 1, 6], ![0, 14, 15, 12, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 9⟩], ⟨0, 13344⟩⟩, [0, 1, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [0, 1, 2, 15, 16], [3, 4, 5, 6, 7, 8, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 6⟩], ⟨32244, 0⟩⟩, [0, 1, 2, 15, 16, 22], [9, 10, 11, 12, 13, 14, 19, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨11220, 0⟩⟩, [3, 4, 7, 17], [5, 6, 8, 18]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [3, 4, 5, 6, 7, 8, 17, 18], [9, 10, 11, 12, 13, 14, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 137496⟩⟩, [9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 74736⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 4056⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 64896⟩⟩, [12], [14]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 11⟩, ⟨0, 18⟩], ⟨0, 33948⟩⟩, [15, 16], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 67⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [17, 18], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨660, 0⟩, ⟨2255, 0⟩, ⟨294, 0⟩], ⟨2122644, 0⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨660, 0⟩, ⟨2255, 0⟩, ⟨0, 246⟩], ⟨1757604, 0⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [19, 20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨205, 0⟩, ⟨0, 123⟩], ⟨91752, 0⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8], [11, 11, 12, 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13], [9, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13], [14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13], [15, 16, 13, 13, 13, 13, 13, 13, 13, 13, 13], [17, 13, 13, 13, 13, 13, 13, 13, 13, 13], [13, 13, 13, 13, 13, 13, 13, 13, 13], [1, 2, 2, 3, 3, 3, 18, 18], [2, 2, 3, 3, 3, 18, 18], [5, 7, 7, 7, 19, 19], [7, 7, 7, 19, 19], [20, 21, 22, 22], [23, 22, 22], [22, 22], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0070 w150MassD5Chunk0070_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨6, by decide⟩],
    14134775254479530674266542114493009550526058120505535938479913094038421504⟩,
  ⟨⟨⟨![3816, 4944, 5328, 6120, 8592], 8⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 10560⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 8988⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0071 w150MassD5Chunk0071_checked ⟨10, by decide⟩],
    14134775254479530674266542114492922438242722518591677024248988333500268544⟩]

theorem w150D5Packet0105_fast : w150D5Packet0105.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0105_checked : w150D5Packet0105.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0105_fast

theorem w150D5Packet0105_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0105) 96745881600000000 1650631680 = true := by decide +kernel


end Goldbach.DS7.Finite
