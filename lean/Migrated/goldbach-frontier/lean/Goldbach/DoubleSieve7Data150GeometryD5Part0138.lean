import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part016
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0138 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5583, 5821, 6072, 6836, 8088], 9⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 107940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 81576⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 105300⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 78936⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨18, by decide⟩],
    14134775254479527535715674421153150306346937078152207317123697103347908608⟩,
  ⟨⟨⟨![7404, 7748, 8088, 9088, 10872], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![615, 615, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 6, 5], ![0, 7, 3, 4, 5], ![0, 7, 3, 6, 5], ![0, 7, 8, 4, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 6, 5], ![0, 7, 10, 9, 5], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 8, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨27780, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨114924, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨27780, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨0, 82⟩, ⟨1927, 0⟩, ⟨94, 0⟩], ⟨1368828, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨533, 0⟩, ⟨697, 0⟩, ⟨533, 0⟩, ⟨611, 0⟩], ⟨1602252, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨164, 0⟩, ⟨47, 0⟩], ⟨198072, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨0, 2⟩], ⟨0, 29124⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨23724, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨126900, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨37860, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨40500, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [6, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [9, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨30, by decide⟩],
    14134775254479527535715674421152801857203210037165620821525686972699377664⟩,
  ⟨⟨⟨![4820, 5004, 5392, 6104, 7480], 8⟩, [⟨![615, 615, 672, 786, 912], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 4⟩], ⟨0, 38532⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨4, 0⟩], ⟨38532, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨34, by decide⟩],
    14134775254479527535715674421152627632631346516672327573726681907375112192⟩]

theorem w150D5Packet0138_fast : w150D5Packet0138.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0138_checked : w150D5Packet0138.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0138_fast

theorem w150D5Packet0138_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0138) 96745881600000000 208043520 = true := by decide +kernel

def w150D5Packet0139 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6756, 7552, 8088, 9064, 11740], 12⟩, [⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 7, 6, 2, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 4], ![0, 8, 2, 3, 4], ![0, 8, 2, 5, 3], ![0, 8, 10, 5, 3], ![0, 8, 10, 11, 3], ![0, 8, 11, 3, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 33156⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨30420, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 64896⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 98⟩], ⟨0, 164268⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 124182⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 34⟩, ⟨0, 829⟩, ⟨0, 64⟩], ⟨0, 643872⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 705⟩, ⟨0, 799⟩, ⟨0, 1504⟩, ⟨0, 739⟩], ⟨0, 2448822⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 40110⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 43⟩], ⟨0, 55230⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0092 w150MassD5Chunk0092_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨9, by decide⟩],
    14134775254479527535715674421152627632631346516672327868873461186821095424⟩]

theorem w150D5Packet0139_fast : w150D5Packet0139.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0139_checked : w150D5Packet0139.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0139_fast

theorem w150D5Packet0139_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0139) 96745881600000000 695553024 = true := by decide +kernel

def w150D5Packet0140 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9522, 9914, 10784, 11548, 15832], 16⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![570, 570, 672, 786, 1002], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 660, 676, 692, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![617, 617, 676, 676, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 5, 4], ![0, 7, 10, 9, 5], ![0, 11, 1, 2, 5], ![0, 11, 8, 2, 5], ![0, 11, 8, 9, 5], ![0, 11, 12, 1, 5], ![0, 11, 12, 9, 5], ![0, 11, 12, 13, 9], ![0, 14, 1, 5, 4], ![0, 14, 1, 6, 4], ![0, 14, 10, 5, 4], ![0, 14, 10, 9, 5], ![0, 14, 15, 10, 9], ![0, 14, 15, 13, 9], ![0, 14, 12, 1, 5], ![0, 14, 12, 9, 5], ![0, 14, 12, 13, 9]], [
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 110⟩, ⟨0, 4⟩], ⟨0, 77064⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨55, 0⟩, ⟨0, 94⟩], ⟨0, 98964⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩], ⟨105252, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0, 1, 2, 15, 16], [9, 10, 11, 12, 13, 14, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 176028⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨51, 0⟩, ⟨0, 90⟩, ⟨0, 0⟩], ⟨0, 58200⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 29100⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨37116, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4716⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 107892⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 137496⟩⟩, [9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 2⟩], ⟨23724, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 74736⟩⟩, [10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 4056⟩⟩, [12, 21], [13, 22]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 96⟩], ⟨0, 64896⟩⟩, [12, 21], [14, 23]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [13, 22], [14, 23]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨110, 0⟩, ⟨4, 0⟩], ⟨77064, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 4⟩], ⟨34476, 0⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 98⟩], ⟨0, 103428⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨0, 2757⟩, ⟨0, 102⟩], ⟨0, 1932684⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 68952⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 61⟩, ⟨0, 2⟩], ⟨0, 42588⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩, ⟨2, 0⟩], ⟨0, 26364⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [11, 11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [6, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9], [12, 12, 13, 13, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14], [10, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14], [15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14], [16, 17, 14, 14, 14, 14, 14, 14, 14, 14, 14], [18, 14, 14, 14, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14, 14, 14, 14], [19, 20, 20, 21, 21, 3, 3, 3], [20, 20, 21, 21, 3, 3, 3], [22, 23, 23, 24, 24, 24], [23, 23, 24, 24, 24], [25, 26, 26, 26], [26, 26, 26], [16, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0093 w150MassD5Chunk0093_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨11, by decide⟩],
    14134775254479527535715674421152627632631346516672327887302190862021165056⟩,
  ⟨⟨⟨![3832, 4912, 5392, 6104, 8560], 8⟩, [⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 660, 676, 692, 1116], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34476⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨32244, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0094 w150MassD5Chunk0094_checked ⟨15, by decide⟩],
    14134775254479527535715674421152540520348010914758468973071266101483012096⟩]

theorem w150D5Packet0140_fast : w150D5Packet0140.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0140_checked : w150D5Packet0140.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0140_fast

theorem w150D5Packet0140_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0140) 96745881600000000 592598016 = true := by decide +kernel


end Goldbach.DS7.Finite
