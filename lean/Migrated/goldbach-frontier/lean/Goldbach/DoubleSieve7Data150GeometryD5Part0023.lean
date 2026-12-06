import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0023 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4464, 4500, 4536, 5328, 9972], 8⟩, [⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![564, 564, 564, 672, 1236], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨33, by decide⟩],
    14134775254479536951368417805330793817459506841357102440807436712251752448⟩,
  ⟨⟨⟨![5800, 6184, 6952, 7992, 16272], 12⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 5, 6], ![0, 7, 8, 3, 5], ![0, 7, 8, 9, 5], ![0, 10, 2, 3, 4], ![0, 10, 2, 3, 5], ![0, 10, 8, 3, 5], ![0, 10, 8, 9, 5], ![0, 10, 11, 2, 5], ![0, 10, 11, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨54060, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨76500, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 14⟩], ⟨0, 6060⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨38250, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨40, 0⟩, ⟨34, 0⟩, ⟨51, 0⟩], ⟨87720, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨20, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27030, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 7⟩], ⟨0, 3030⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 2, 2, 8, 8], [2, 2, 8, 8], [6, 9, 9], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨45, by decide⟩],
    14134775254479536951368417805330788372944243029801056380577895774102224896⟩,
  ⟨⟨⟨![4304, 4604, 5204, 6012, 12276], 9⟩, [⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![524, 524, 524, 672, 1356], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 6], ![0, 1, 5, 2, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 12792⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨12792, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 25152⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0014 w150MassD5Chunk0014_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨3, by decide⟩],
    14134775254479536951368417805330788372944243049608097009143980172471435264⟩]

theorem w150D5Packet0023_fast : w150D5Packet0023.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0023_checked : w150D5Packet0023.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0023_fast

theorem w150D5Packet0023_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0023) 96745881600000000 394647552 = true := by decide +kernel

def w150D5Packet0024 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5520, 6144, 7296, 7992, 16248], 12⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![456, 558, 558, 672, 1356], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 8, 4], ![0, 7, 3, 9, 8], ![0, 7, 2, 3, 4], ![0, 10, 3, 8, 4], ![0, 10, 3, 9, 8], ![0, 10, 3, 4, 5], ![0, 10, 3, 5, 6], ![0, 10, 8, 4, 5], ![0, 10, 8, 11, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 34⟩], ⟨0, 61908⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 31⟩], ⟨0, 16368⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4248⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 33⟩, ⟨0, 35⟩, ⟨0, 34⟩], ⟨0, 76500⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5160⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4248, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41292⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 51⟩], ⟨0, 46428⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨10308, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨34, 0⟩], ⟨35208, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨17, 0⟩], ⟨0, 4284⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨252, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 14⟩], ⟨3528, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 8, 8, 9, 9], [8, 8, 9, 9], [10, 11, 11], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨15, by decide⟩],
    14134775254479536951368417805330788372944242395975756266463195025750622208⟩,
  ⟨⟨⟨![3684, 3708, 5256, 5328, 10824], 8⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 7, 1, 6, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5160, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6480, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨19, by decide⟩],
    14134775254479536951368417805330788372944232254770954440627983052124979200⟩,
  ⟨⟨⟨![3780, 3978, 4374, 5328, 11340], 8⟩, [⟨![456, 456, 456, 660, 1572], 1⟩, ⟨![456, 456, 456, 672, 1560], 1⟩, ⟨![456, 456, 648, 672, 1368], 1⟩, ⟨![456, 552, 552, 672, 1368], 1⟩, ⟨![520, 520, 520, 672, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![524, 524, 524, 660, 1368], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 9192⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨23, by decide⟩],
    14134775254479536951368417805330785650685307682100389302147120718325743616⟩]

theorem w150D5Packet0024_fast : w150D5Packet0024.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0024_checked : w150D5Packet0024.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0024_fast

theorem w150D5Packet0024_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0024) 96745881600000000 1544251392 = true := by decide +kernel

def w150D5Packet0025 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6304, 6440, 6508, 6744, 10004], 10⟩, [⟨![660, 660, 660, 672, 948], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 35⟩], ⟨0, 27480⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨0, 35⟩], ⟨0, 23520⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 35⟩], ⟨0, 23520⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨27, by decide⟩],
    14134775254479536951368324269226167975208863846086598961891986547914309632⟩,
  ⟨⟨⟨![9526, 10002, 10240, 10792, 17040], 16⟩, [⟨![638, 638, 638, 672, 1014], 1⟩, ⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![1910, 1910, 1910, 2028, 3042], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨43, 0⟩], ⟨28896, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨62, 0⟩, ⟨11, 0⟩], ⟨60984, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3, 4, 7], [5, 6, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 6⟩, ⟨62, 0⟩, ⟨11, 0⟩], ⟨60984, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨11, 0⟩], ⟨6116, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨0, 8⟩, ⟨94, 0⟩, ⟨43, 0⟩], ⟨111198, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨6, 0⟩, ⟨0, 33⟩], ⟨0, 18348⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨188, 0⟩, ⟨86, 0⟩], ⟨222396, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 3, 3, 4, 4, 5, 5, 5], [3, 3, 4, 4, 5, 5, 5], [6, 7, 7, 5, 5, 5], [7, 7, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0015 w150MassD5Chunk0015_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨9, by decide⟩],
    14134775254479536951368324269226080862922932085839952337992484015252176896⟩]

theorem w150D5Packet0025_fast : w150D5Packet0025.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0025_checked : w150D5Packet0025.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0025_fast

theorem w150D5Packet0025_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0025) 96745881600000000 314475520 = true := by decide +kernel


end Goldbach.DS7.Finite
