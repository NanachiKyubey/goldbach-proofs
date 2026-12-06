import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part027
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0116 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4622, 4889, 5822, 6080, 6439, 8148], 10⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩], ⟨76848, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨9, 0⟩], ⟨72384, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨19164, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0158 w150MassD6Chunk0158_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094139674415581090719602595676429482806726527457853177856000⟩]

theorem w150D6Packet0116_fast : w150D6Packet0116.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0116_checked : w150D6Packet0116.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0116_fast

theorem w150D6Packet0116_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0116) 32651735040000000000000 1308906961200 = true := by decide +kernel

def w150D6Packet0117 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7419, 7971, 8700, 9408, 10113, 13989], 16⟩, [⟨![456, 456, 564, 564, 660, 900], 1⟩, ⟨![456, 456, 570, 570, 660, 888], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 468, 558, 558, 660, 900], 1⟩, ⟨![468, 468, 558, 558, 648, 900], 1⟩, ⟨![507, 507, 558, 558, 609, 861], 1⟩, ⟨![468, 546, 558, 558, 570, 900], 1⟩, ⟨![468, 468, 480, 636, 648, 900], 1⟩, ⟨![456, 468, 468, 648, 660, 900], 1⟩, ⟨![456, 558, 558, 558, 570, 900], 1⟩, ⟨![456, 558, 558, 558, 660, 810], 1⟩, ⟨![456, 456, 468, 660, 660, 900], 1⟩, ⟨![456, 552, 564, 564, 564, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 11, 12, 13, 8], ![0, 6, 11, 12, 8, 9], ![0, 6, 11, 8, 9, 10], ![0, 14, 15, 3, 4, 5], ![0, 14, 15, 13, 4, 5], ![0, 14, 15, 13, 8, 5], ![0, 14, 15, 12, 13, 8], ![0, 14, 15, 12, 8, 9], ![0, 14, 2, 3, 4, 5], ![0, 14, 11, 12, 13, 8], ![0, 14, 11, 12, 8, 9], ![0, 14, 11, 8, 9, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2916⟩⟩, [0, 10], [1, 2, 3, 4, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩, ⟨0, 8⟩], ⟨0, 12828⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨37740, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨10500, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39972⟩⟩, [2, 8, 11], [3, 9, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 37740⟩⟩, [2, 3, 11, 12], [4, 13]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 5568⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 2⟩], ⟨0, 26832⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨16, 0⟩], ⟨25656, 0⟩⟩, [5, 6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 21000⟩⟩, [5, 6, 7, 8, 9], [11, 12, 13]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨0, 6⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 6⟩], ⟨0, 33216⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 23232⟩⟩, [6, 7], [8, 9]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 7, 7, 8, 9, 9, 9], [10, 11, 11, 8, 9, 9, 9], [11, 11, 8, 9, 9, 9], [4, 8, 9, 9, 9], [8, 9, 9, 9], [0, 0, 0], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0159 w150MassD6Chunk0159_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0160 w150MassD6Chunk0160_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨2, by decide⟩],
    161390602950985728260060282036213558722005001921163640545475094139674415581090893827166890912868783120872896606460968960⟩]

theorem w150D6Packet0117_fast : w150D6Packet0117.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0117_checked : w150D6Packet0117.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0117_fast

theorem w150D6Packet0117_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0117) 32651735040000000000000 3485962526400 = true := by decide +kernel

def w150D6Packet0118 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4706, 4973, 5783, 6125, 6355, 8058], 10⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![501, 501, 570, 615, 615, 798], 1⟩, ⟨![456, 456, 480, 660, 660, 888], 1⟩, ⟨![456, 516, 600, 600, 600, 828], 1⟩, ⟨![456, 546, 570, 570, 660, 798], 1⟩, ⟨![492, 492, 588, 588, 624, 816], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![456, 495, 621, 621, 621, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨37548, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨5, 0⟩, ⟨30, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨33084, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨11304, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0161 w150MassD6Chunk0161_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0162 w150MassD6Chunk0162_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722005001921163640545372250104841840203456034028685842022921385734925360211230195712⟩]

theorem w150D6Packet0118_fast : w150D6Packet0118.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0118_checked : w150D6Packet0118.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0118_fast

theorem w150D6Packet0118_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0118) 32651735040000000000000 600318961200 = true := by decide +kernel


end Goldbach.DS7.Finite
