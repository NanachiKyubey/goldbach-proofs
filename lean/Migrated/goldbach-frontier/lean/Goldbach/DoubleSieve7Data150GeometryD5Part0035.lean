import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part004
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0035 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6568, 6884, 7102, 8088, 14558], 12⟩, [⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨1716, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨0, 10⟩], ⟨3432, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 21⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 23⟩], ⟨0, 17796⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 21204⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 19⟩], ⟨0, 12768⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 11400⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨12996, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨17, by decide⟩],
    14134775254479536951368324269226004639672741805527807971514450375652409344⟩,
  ⟨⟨⟨![6444, 6988, 7028, 8088, 14652], 12⟩, [⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 2⟩, ⟨0, 25⟩, ⟨0, 4⟩], ⟨0, 30804⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 25⟩], ⟨0, 18024⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [3, 10], [4, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5748⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨5, 0⟩], ⟨0, 1716⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 9⟩, ⟨12, 0⟩], ⟨0, 2088⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1344, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 23⟩, ⟨3, 0⟩, ⟨0, 18⟩], ⟨0, 32400⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨29, by decide⟩],
    14134775254479536951368324269226004639672741805527808561809697784404639744⟩]

theorem w150D5Packet0035_fast : w150D5Packet0035.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0035_checked : w150D5Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0035_fast

theorem w150D5Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0035) 96745881600000000 22872576 = true := by decide +kernel

def w150D5Packet0036 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4464, 4484, 4504, 5392, 9956], 8⟩, [⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![558, 558, 558, 676, 1250], 1⟩, ⟨![562, 562, 562, 676, 1238], 1⟩, ⟨![554, 562, 562, 676, 1246], 1⟩, ⟨![558, 558, 566, 676, 1242], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1344⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨33, by decide⟩],
    14134775254479536951368324269226004639672741805527808598694178732569001984⟩,
  ⟨⟨⟨![6812, 7212, 8012, 9440, 18924], 14⟩, [⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![1574, 1574, 1574, 2028, 4050], 3⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨53652, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 35⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨103, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9700⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨114750, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨26826, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨24, 0⟩], ⟨14550, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 8, 8, 1, 1], [8, 8, 1, 1], [1, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨45, by decide⟩],
    14134775254479536951368324269225999195157477993971762538464637794419474432⟩]

theorem w150D5Packet0036_fast : w150D5Packet0036.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0036_checked : w150D5Packet0036.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0036_fast

theorem w150D5Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0036) 96745881600000000 30823424 = true := by decide +kernel

def w150D5Packet0037 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6772, 7166, 7954, 9440, 19068], 14⟩, [⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 456, 644, 676, 1368], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![524, 524, 524, 676, 1352], 1⟩, ⟨![456, 550, 550, 676, 1368], 1⟩, ⟨![1556, 1556, 1556, 2028, 4104], 3⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 10, 9, 4], ![0, 7, 10, 6, 4], ![0, 11, 8, 9, 4], ![0, 11, 8, 3, 4], ![0, 11, 2, 3, 4]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 108360⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 456⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 36120⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10968, 0⟩⟩, [3, 9], [4, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨456, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨25152, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 48⟩], ⟨0, 32448⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [3, 8, 8, 7, 7, 7], [8, 8, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [4, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0023 w150MassD5Chunk0023_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨9, by decide⟩],
    14134775254479536951368324269225999195157478013778803167030722192788684800⟩,
  ⟨⟨⟨![5488, 6104, 7304, 8088, 16216], 12⟩, [⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 559, 559, 676, 1350], 1⟩, ⟨![456, 456, 660, 676, 1352], 1⟩, ⟨![458, 558, 558, 676, 1350], 1⟩, ⟨![456, 558, 558, 676, 1352], 1⟩, ⟨![458, 458, 658, 676, 1350], 1⟩, ⟨![456, 458, 660, 676, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 3], ![0, 7, 10, 8, 3], ![0, 7, 10, 5, 3], ![0, 11, 6, 2, 5], ![0, 11, 7, 2, 5], ![0, 11, 7, 10, 5]], [
      ⟨⟨![⟨102, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨229500, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨101, 0⟩, ⟨103, 0⟩, ⟨102, 0⟩], ⟨183900, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4260⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 99⟩], ⟨0, 62460⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 51⟩], ⟨0, 87924⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨51, 0⟩], ⟨72420, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨39060, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨84660, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨240, 0⟩⟩, [5, 6, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨50, 0⟩], ⟨72660, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [10, 7, 7, 7], [7, 7, 7], [2, 2], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0024 w150MassD5Chunk0024_checked ⟨21, by decide⟩],
    14134775254479536951368324269225999195157477360146462424349937046067871744⟩]

theorem w150D5Packet0037_fast : w150D5Packet0037.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0037_checked : w150D5Packet0037.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0037_fast

theorem w150D5Packet0037_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0037) 96745881600000000 106304512 = true := by decide +kernel


end Goldbach.DS7.Finite
