import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part020
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0167 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3736, 3912, 5392, 7472, 8288], 8⟩, [⟨![456, 456, 672, 912, 1104], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨2, 0⟩], ⟨0, 25248⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨3, by decide⟩],
    14134775254479527535715633499106695255066301211583133732534022569531015168⟩,
  ⟨⟨⟨![3183, 3261, 3787, 3865, 3904], 5⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨4, by decide⟩],
    14134775254479525966440240574483656245687035353256940567725613632830046208⟩,
  ⟨⟨⟨![3183, 3261, 3735, 3813, 4008], 5⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨5, by decide⟩],
    14134775254479525966440240574482959347399581271283767576529593371532984320⟩,
  ⟨⟨⟨![5046, 5202, 5692, 6132, 6728], 8⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26364⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨9, by decide⟩],
    14134775254479525966440240574482959347399581276235527733671114471062372352⟩]

theorem w150D5Packet0167_fast : w150D5Packet0167.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0167_checked : w150D5Packet0167.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0167_fast

theorem w150D5Packet0167_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0167) 96745881600000000 2044303872 = true := by decide +kernel

def w150D5Packet0168 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7275, 7705, 8598, 9098, 10524], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 6, 5], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 10, 2, 5], ![0, 7, 10, 9, 5], ![0, 11, 1, 2, 4], ![0, 11, 7, 1, 2], ![0, 11, 7, 10, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 98964⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 81576⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 14196⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨0, 2255⟩, ⟨0, 1599⟩, ⟨2145, 0⟩], ⟨429156, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 2255⟩, ⟨0, 2255⟩, ⟨0, 2337⟩, ⟨0, 2145⟩], ⟨0, 6066492⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 656⟩, ⟨123, 0⟩, ⟨0, 0⟩, ⟨0, 624⟩], ⟨0, 791076⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 55⟩], ⟨0, 11004⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 39⟩], ⟨0, 105300⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨68748, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 60180⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 35100⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨21, by decide⟩],
    14134775254479525966440240574482959347399581276235603291534835987339280384⟩,
  ⟨⟨⟨![7062, 7634, 8574, 9058, 10872], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![613, 613, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 6, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 3], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 1, 4], ![0, 7, 10, 9, 4], ![0, 11, 1, 5, 6], ![0, 11, 7, 1, 6], ![0, 11, 7, 10, 1]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨102, 0⟩, ⟨0, 0⟩], ⟨68952, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨41, 0⟩, ⟨47, 0⟩], ⟨114924, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨10, 0⟩, ⟨4, 0⟩], ⟨18816, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 141552⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 36080⟩, ⟨0, 40590⟩, ⟨0, 34153⟩, ⟨0, 43945⟩], ⟨0, 104626908⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2255, 0⟩, ⟨2009, 0⟩, ⟨2585, 0⟩], ⟨6154524, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨328, 0⟩, ⟨369, 0⟩, ⟨328, 0⟩, ⟨376, 0⟩], ⟨946452, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 55⟩], ⟨0, 11004⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨126900, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨68748, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44580, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨45900, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0115 w150MassD5Chunk0115_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨8, by decide⟩],
    14134775254479525966440240574482610898255854235249016795936825856690749440⟩,
  ⟨⟨⟨![3093, 3399, 4563, 4665, 5880], 6⟩, [⟨![507, 507, 786, 786, 1014], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![558, 558, 735, 735, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0116 w150MassD5Chunk0116_checked ⟨10, by decide⟩],
    14134775254479525966440240574482436673686586863184990961952086039531094016⟩]

theorem w150D5Packet0168_fast : w150D5Packet0168.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0168_checked : w150D5Packet0168.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0168_fast

theorem w150D5Packet0168_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0168) 96745881600000000 9341373984 = true := by decide +kernel


end Goldbach.DS7.Finite
