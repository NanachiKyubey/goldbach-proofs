import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part004
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0032 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6194, 6630, 7536, 8088, 14752], 12⟩, [⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 60⟩, ⟨0, 34⟩, ⟨0, 26⟩, ⟨0, 47⟩], ⟨0, 98940⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 25908⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨13860, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 23⟩], ⟨0, 18912⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 8⟩, ⟨0, 8⟩], ⟨0, 26676⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 14112⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 34⟩], ⟨0, 23508⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9324⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨27, by decide⟩],
    14134775254479536951368324269226004639675337953957075385328715623817019392⟩]

theorem w150D5Packet0032_fast : w150D5Packet0032.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0032_checked : w150D5Packet0032.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0032_fast

theorem w150D5Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0032) 96745881600000000 405175296 = true := by decide +kernel

def w150D5Packet0033 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7954, 8946, 9982, 10784, 19934], 16⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨156, 0⟩, ⟨13, 0⟩, ⟨190, 0⟩, ⟨169, 0⟩], ⟨318060, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨11, 0⟩, ⟨0, 34⟩], ⟨0, 9504⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨12, 0⟩, ⟨0, 21⟩], ⟨0, 108⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 1⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨0, 8⟩], ⟨9288, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨4, 0⟩, ⟨59, 0⟩, ⟨59, 0⟩], ⟨102924, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨234, 0⟩, ⟨13, 0⟩, ⟨268, 0⟩, ⟨13, 0⟩], ⟨300276, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 11028⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 1⟩], ⟨0, 22032⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 37⟩], ⟨0, 26136⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 4⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 33036⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 49⟩, ⟨0, 13⟩, ⟨0, 49⟩], ⟨0, 87912⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 55092⟩⟩, [10, 20], [11, 21]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩, ⟨0, 12⟩], ⟨3204, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 17316⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 25⟩], ⟨0, 19140⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29484⟩⟩, [18, 19], [22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 33132⟩⟩, [20, 21], [22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [14, 15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [15, 15, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [16, 12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [12, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13], [17, 3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [3, 3, 18, 18, 19, 19, 19, 19, 19, 19], [14, 20, 20, 19, 19, 19, 19, 19, 19], [20, 20, 19, 19, 19, 19, 19, 19], [3, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19], [21, 3, 3, 22, 22], [3, 3, 22, 22], [16, 23, 23], [23, 23], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0021 w150MassD5Chunk0021_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨2, by decide⟩],
    14134775254479536951368324269226004639675337953957075975623963032569249792⟩]

theorem w150D5Packet0033_fast : w150D5Packet0033.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0033_checked : w150D5Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0033_fast

theorem w150D5Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0033) 96745881600000000 176722944 = true := by decide +kernel

def w150D5Packet0034 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7930, 7978, 9970, 10784, 20938], 16⟩, [⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![457, 457, 660, 676, 1350], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 11, 5, 4], ![0, 9, 11, 10, 4], ![0, 9, 11, 10, 12], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 14, 8, 5, 4], ![0, 14, 8, 7, 4], ![0, 14, 13, 10, 12], ![0, 14, 13, 15, 12], ![0, 14, 13, 7, 4], ![0, 14, 13, 10, 4], ![0, 14, 11, 5, 4], ![0, 14, 11, 10, 4], ![0, 14, 11, 10, 12]], [
      ⟨⟨![⟨0, 49⟩, ⟨49, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨2640, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 32904⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 12], [3, 4, 5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨5, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 21⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 38484⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨16, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨12744, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩], ⟨0, 34248⟩⟩, [4, 15], [5, 16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 195⟩, ⟨0, 202⟩, ⟨0, 94⟩], ⟨0, 282780⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 4⟩], ⟨0, 11640⟩⟩, [6, 7], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 99⟩], ⟨0, 64692⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 6492⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 203⟩, ⟨0, 1⟩, ⟨0, 202⟩, ⟨0, 102⟩], ⟨0, 295500⟩⟩, [8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 101⟩, ⟨0, 49⟩], ⟨0, 144570⟩⟩, [9, 21], [10, 22]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2910⟩⟩, [9, 21], [11, 23]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 101⟩, ⟨0, 51⟩], ⟨0, 147750⟩⟩, [10, 22], [11, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 67⟩, ⟨0, 66⟩, ⟨132, 0⟩], ⟨13932, 0⟩⟩, [12, 13], [14]⟩,
      ⟨⟨![⟨0, 67⟩, ⟨0, 1⟩, ⟨0, 66⟩, ⟨0, 0⟩], ⟨0, 74772⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 5148⟩⟩, [15, 16], [17, 18]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 32⟩, ⟨0, 66⟩, ⟨0, 33⟩], ⟨0, 95112⟩⟩, [15, 16], [19, 20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 3804⟩⟩, [15, 16], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨0, 25⟩], ⟨0, 54186⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨33, 0⟩, ⟨0, 0⟩], ⟨37386, 0⟩⟩, [17, 18], [19, 20]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6492, 0⟩⟩, [17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 33⟩, ⟨33, 0⟩], ⟨0, 15210⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨99, 0⟩], ⟨64692, 0⟩⟩, [19, 20], [21, 22, 23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [12, 12, 12, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [13, 14, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [15, 10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [10, 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11], [2, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [16, 17, 17, 17, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17, 17, 17, 17], [7, 18, 18, 19, 19, 20, 20, 20], [18, 18, 19, 19, 20, 20, 20], [21, 22, 22, 23, 23, 23], [22, 22, 23, 23, 23], [24, 25, 25, 25], [25, 25, 25], [13, 14], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0022 w150MassD5Chunk0022_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨1, by decide⟩],
    14134775254479536951368324269226004639675337953957076012508443980733612032⟩,
  ⟨⟨⟨![5604, 5752, 5826, 6744, 12074], 10⟩, [⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 5856⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨5, by decide⟩],
    14134775254479536951368324269226004639672741805527656855787000746028826624⟩]

theorem w150D5Packet0034_fast : w150D5Packet0034.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0034_checked : w150D5Packet0034.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0034_fast

theorem w150D5Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0034) 96745881600000000 24269312 = true := by decide +kernel


end Goldbach.DS7.Finite
