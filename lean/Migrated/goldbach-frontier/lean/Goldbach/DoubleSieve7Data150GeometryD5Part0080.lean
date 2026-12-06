import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part010
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0080 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4536, 4560, 5538, 8124, 9642], 9⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 6], ![0, 1, 2, 3, 6], ![0, 7, 1, 5, 6], ![0, 7, 2, 5, 6], ![0, 7, 2, 3, 6], ![0, 7, 8, 2, 3]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 15⟩], ⟨0, 48480⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 31⟩, ⟨0, 32⟩, ⟨0, 32⟩], ⟨0, 63780⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨31, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨48480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 0⟩], ⟨0, 36828⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 0, 1, 2, 2, 2], [3, 1, 2, 2, 2], [1, 2, 2, 2], [4, 4, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨16, by decide⟩],
    14134775254479536951368242425134390332362108837822107954240690730353819648⟩,
  ⟨⟨⟨![2772, 2814, 2826, 4512, 5076], 5⟩, [⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨17, by decide⟩],
    14134775254479536951368242425134390332359512689392840521997695806989139968⟩,
  ⟨⟨⟨![3346, 3364, 3376, 5412, 6102], 6⟩, [⟨![562, 562, 562, 900, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![558, 564, 564, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨19, by decide⟩],
    14134775254479536951368242425134390332359512689392840540426425482189209600⟩,
  ⟨⟨⟨![4336, 4630, 5218, 8136, 10080], 9⟩, [⟨![528, 528, 528, 900, 1116], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 18⟩, ⟨0, 18⟩, ⟨0, 17⟩], ⟨0, 42228⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨8976, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26928, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨25, by decide⟩],
    14134775254479536951368242425134346776219153732728886581664391433696575488⟩]

theorem w150D5Packet0080_fast : w150D5Packet0080.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0080_checked : w150D5Packet0080.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0080_fast

theorem w150D5Packet0080_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0080) 96745881600000000 149133312 = true := by decide +kernel

def w150D5Packet0081 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4304, 4604, 5204, 8172, 10116], 9⟩, [⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![524, 524, 524, 912, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 1, 2, 5], ![0, 7, 1, 6, 5], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40656⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 40656⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0056 w150MassD5Chunk0056_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨0, by decide⟩],
    14134775254479536951368242425134346776219153752535927210230475832065785856⟩,
  ⟨⟨⟨![3672, 4086, 4866, 7224, 8952], 8⟩, [⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![456, 558, 558, 912, 1116], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩], ⟨0, 10044⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨6840, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨35388, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨4, by decide⟩],
    14134775254479536951368242425134346776219153098903586467549690685344972800⟩,
  ⟨⟨⟨![2298, 2310, 3288, 4512, 5592], 5⟩, [⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 912, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨5, by decide⟩],
    14134775254479536951368242425134346776219142957698784641714478711719329792⟩]

theorem w150D5Packet0081_fast : w150D5Packet0081.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0081_checked : w150D5Packet0081.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0081_fast

theorem w150D5Packet0081_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0081) 96745881600000000 154690560 = true := by decide +kernel

def w150D5Packet0082 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5688, 6012, 6660, 10872, 13968], 12⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 456, 648, 912, 1128], 1⟩, ⟨![456, 552, 552, 912, 1128], 1⟩, ⟨![520, 520, 520, 912, 1128], 1⟩, ⟨![456, 558, 558, 900, 1128], 1⟩, ⟨![524, 524, 524, 900, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 5, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨7632, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨7632, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨7872, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨23, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15504⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨16464, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩], ⟨40800, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 17⟩], ⟨0, 15504⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨17, by decide⟩],
    14134775254479536951368242425134324998147670812474265554255600198900252672⟩,
  ⟨⟨⟨![3732, 3858, 4110, 7248, 9852], 8⟩, [⟨![456, 456, 456, 900, 1332], 1⟩, ⟨![456, 456, 456, 912, 1320], 1⟩, ⟨![456, 456, 576, 912, 1200], 1⟩, ⟨![456, 516, 516, 912, 1200], 1⟩, ⟨![496, 496, 496, 912, 1200], 1⟩, ⟨![456, 456, 588, 900, 1200], 1⟩, ⟨![456, 522, 522, 900, 1200], 1⟩, ⟨![500, 500, 500, 900, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 10⟩], ⟨0, 7632⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0057 w150MassD5Chunk0057_checked ⟨21, by decide⟩],
    14134775254479536951368242425134314109111929342443434726268162382317486080⟩,
  ⟨⟨⟨![3127, 3229, 3348, 5897, 5999], 6⟩, [⟨![524, 524, 524, 1014, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩, ⟨![558, 558, 558, 963, 963], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨1, by decide⟩],
    14134775254479536951368236579127928121036378558359449781518796890340065280⟩,
  ⟨⟨⟨![2552, 2654, 2875, 4883, 5036], 5⟩, [⟨![507, 507, 609, 963, 1014], 1⟩, ⟨![558, 558, 558, 912, 1014], 1⟩, ⟨![456, 558, 558, 1014, 1014], 1⟩, ⟨![507, 507, 558, 1014, 1014], 1⟩, ⟨![524, 524, 592, 980, 980], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0058 w150MassD5Chunk0058_checked ⟨2, by decide⟩],
    14134775254479536951368236579127928121036378558359525339382518406616973312⟩]

theorem w150D5Packet0082_fast : w150D5Packet0082.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0082_checked : w150D5Packet0082.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0082_fast

theorem w150D5Packet0082_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0082) 96745881600000000 2141207136 = true := by decide +kernel


end Goldbach.DS7.Finite
