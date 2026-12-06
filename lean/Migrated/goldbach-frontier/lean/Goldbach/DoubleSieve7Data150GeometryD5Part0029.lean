import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part003
import Goldbach.DoubleSieve7Data150MassD5Part004
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0029 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8432, 9504, 10120, 10784, 18760], 16⟩, [⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨255, 0⟩, ⟨225, 0⟩, ⟨49, 0⟩, ⟨255, 0⟩], ⟨471540, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 10740⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 32⟩], ⟨0, 3648⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨17832, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨75, 0⟩, ⟨16, 0⟩, ⟨80, 0⟩], ⟨153600, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨765, 0⟩, ⟨705, 0⟩, ⟨98, 0⟩, ⟨0, 0⟩], ⟨884940, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [6, 7, 10, 20], [8, 9, 11, 21]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 10512⟩⟩, [6, 7, 8, 9, 10, 11, 20, 21], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩], ⟨0, 34020⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨47, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩], ⟨51804, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 1368⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 11400⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨21600, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩], ⟨0, 12996⟩⟩, [14, 15], [16, 17]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [15, 3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [13, 18, 18, 17, 17, 17, 17, 17, 17], [18, 18, 17, 17, 17, 17, 17, 17], [3, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [1, 3, 3, 4, 4], [3, 3, 4, 4], [9, 11, 11], [11, 11], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨27, by decide⟩],
    14134775254479536951368324269226015528708483275558638799501888192235175936⟩]

theorem w150D5Packet0029_fast : w150D5Packet0029.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0029_checked : w150D5Packet0029.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0029_fast

theorem w150D5Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0029) 96745881600000000 84722688 = true := by decide +kernel

def w150D5Packet0030 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5872, 7560, 7600, 8088, 14080], 12⟩, [⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 10740⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 9600⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨4020, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨18060, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 10512⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [0, 8, 8, 8], [8, 8, 8], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨39, by decide⟩],
    14134775254479536951368324269226015528708483275558639389797135600987406336⟩,
  ⟨⟨⟨![5766, 6894, 7382, 8088, 15070], 12⟩, [⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨37, 0⟩], ⟨26136, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩], ⟨8496, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨13, 0⟩, ⟨85, 0⟩, ⟨49, 0⟩], ⟨128088, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 2940⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨128088, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨8496, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 5880⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨25, 0⟩], ⟨20256, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨11, by decide⟩],
    14134775254479536951368324269226004639675348095161877801459175006194892800⟩]

theorem w150D5Packet0030_fast : w150D5Packet0030.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0030_checked : w150D5Packet0030.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0030_fast

theorem w150D5Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0030) 96745881600000000 683174400 = true := by decide +kernel

def w150D5Packet0031 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5056, 5252, 5644, 6744, 13304], 10⟩, [⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9700⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 50⟩], ⟨0, 33600⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 16800⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨15, by decide⟩],
    14134775254479536951368324269226004639675348728987177952458356702710857728⟩,
  ⟨⟨⟨![7710, 8376, 9556, 10784, 21174], 16⟩, [⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩, ⟨![456, 562, 562, 676, 1344], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 3], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 13, 1, 2], ![0, 12, 13, 9, 2], ![0, 12, 1, 2, 3], ![0, 12, 1, 5, 3], ![0, 12, 8, 9, 2], ![0, 12, 8, 2, 3], ![0, 12, 8, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 14, 10, 9], ![0, 15, 11, 10, 9], ![0, 15, 14, 13, 9], ![0, 15, 14, 10, 9]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 36330⟩⟩, [0, 10], [1, 2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4260, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 7, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨39060, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2916, 0⟩⟩, [0, 1, 2, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 50⟩], ⟨0, 72660⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨183900, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1794, 0⟩⟩, [3, 5, 13], [6, 7, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 99⟩], ⟨0, 62460⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [3, 4, 5, 6, 7, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91950⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨86538, 0⟩⟩, [4, 12], [6, 14]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨101, 0⟩, ⟨95, 0⟩, ⟨98, 0⟩], ⟨173076, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨99, 0⟩], ⟨101520, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 19530⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨99, 0⟩], ⟨62460, 0⟩⟩, [8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨32, 0⟩, ⟨32, 0⟩, ⟨33, 0⟩], ⟨57168, 0⟩⟩, [8, 9], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨33, 0⟩, ⟨31, 0⟩, ⟨33, 0⟩], ⟨57168, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩], ⟨32016, 0⟩⟩, [15, 18], [16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 49⟩], ⟨0, 32016⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [0, 1, 1, 1, 3, 3, 16, 16, 16], [1, 1, 1, 3, 3, 16, 16, 16], [9, 10, 8, 8, 16, 16, 16], [6, 8, 8, 16, 16, 16], [8, 8, 16, 16, 16], [17, 16, 16, 16], [16, 16, 16], [18, 18], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0019 w150MassD5Chunk0019_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0020 w150MassD5Chunk0020_checked ⟨15, by decide⟩],
    14134775254479536951368324269226004639675348095161877838343655954359255040⟩]

theorem w150D5Packet0031_fast : w150D5Packet0031.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0031_checked : w150D5Packet0031.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0031_fast

theorem w150D5Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0031) 96745881600000000 353055232 = true := by decide +kernel


end Goldbach.DS7.Finite
