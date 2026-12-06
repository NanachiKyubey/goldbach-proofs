import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part014
import Goldbach.DoubleSieve7Data150MassD6Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0067 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6201, 6890, 7124, 8229, 8398, 9958], 13⟩, [⟨![456, 519, 519, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 660, 660, 708], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 3, 5], ![0, 8, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627457880234902537959924378686669999866961199104⟩]

theorem w150D6Packet0067_fast : w150D6Packet0067.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0067_checked : w150D6Packet0067.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0067_fast

theorem w150D6Packet0067_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0067) 32651735040000000000000 584652809520 = true := by decide +kernel

def w150D6Packet0068 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9657, 10337, 11198, 12453, 12913, 15442], 20⟩, [⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![456, 480, 558, 660, 660, 786], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 6, 7, 5], ![0, 8, 9, 10, 11, 12], ![0, 8, 9, 11, 13, 1], ![0, 8, 9, 11, 12, 13], ![0, 8, 11, 1, 6, 7], ![0, 8, 11, 14, 1, 7], ![0, 8, 11, 14, 13, 1], ![0, 8, 11, 14, 12, 13], ![0, 15, 1, 2, 3, 6], ![0, 15, 1, 2, 6, 7], ![0, 15, 11, 1, 3, 6], ![0, 15, 11, 1, 6, 7], ![0, 15, 11, 14, 1, 7], ![0, 15, 11, 14, 13, 1], ![0, 15, 11, 14, 12, 13]], [
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 15288⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 9⟩], ⟨0, 12648⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 9⟩, ⟨4, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 17112⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 21⟩], ⟨0, 37800⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 28368⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 27456⟩⟩, [3], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 30⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 50124⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨29832, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨34296, 0⟩⟩, [4, 5, 6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 8⟩], ⟨0, 19788⟩⟩, [5, 8, 9, 15, 16], [6, 10, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 17556⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 299⟩, ⟨0, 0⟩, ⟨0, 331⟩, ⟨0, 136⟩], ⟨0, 437268⟩⟩, [7], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 8⟩], ⟨0, 24252⟩⟩, [8, 15], [9, 16]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [11, 12], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨22, 0⟩], ⟨60168, 0⟩⟩, [13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 5⟩, ⟨4, 0⟩], ⟨9516, 0⟩⟩, [14], [15, 16]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨0, 125⟩, ⟨96, 0⟩, ⟨0, 157⟩, ⟨0, 40⟩], ⟨0, 101964⟩⟩, [14], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3], [4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [9, 8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 8, 6, 6, 6, 6, 6, 6, 6], [10, 10, 11, 6, 6, 6, 6, 6, 6, 6], [12, 9, 6, 6, 6, 6, 6, 6, 6], [9, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6], [13, 14, 15, 15, 15, 15], [14, 15, 15, 15, 15], [16, 16, 16, 16], [17, 17, 18], [12, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0082 w150MassD6Chunk0082_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0083 w150MassD6Chunk0083_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627502481725299596670906249666756493596566749184⟩]

theorem w150D6Packet0068_fast : w150D6Packet0068.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0068_checked : w150D6Packet0068.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0068_fast

theorem w150D6Packet0068_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0068) 32651735040000000000000 1146548046960 = true := by decide +kernel

def w150D6Packet0069 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9943, 10614, 10776, 12215, 12864, 15588], 20⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![456, 558, 558, 582, 660, 786], 1⟩, ⟨![495, 519, 519, 621, 660, 786], 1⟩, ⟨![482, 532, 532, 634, 634, 786], 1⟩, ⟨![2436, 2712, 2712, 3144, 3144, 3852], 5⟩, ⟨![495, 519, 558, 621, 621, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![508, 532, 532, 608, 660, 760], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![990, 1077, 1077, 1242, 1242, 1572], 2⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 8, 6], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 9, 6, 7], ![0, 1, 9, 6, 7, 10], ![0, 11, 1, 3, 4, 5], ![0, 11, 1, 4, 6, 7], ![0, 11, 1, 4, 8, 6], ![0, 11, 1, 4, 5, 7], ![0, 11, 1, 6, 7, 10], ![0, 11, 12, 6, 7, 10], ![0, 11, 12, 13, 7, 10], ![0, 11, 12, 13, 14, 10], ![0, 11, 12, 1, 8, 6], ![0, 11, 12, 1, 6, 10], ![0, 11, 12, 14, 1, 10]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6288, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 13⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨29, 0⟩], ⟨27756, 0⟩⟩, [0], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [0, 1, 2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 29⟩], ⟨0, 46728⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨12576, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 25⟩, ⟨0, 43⟩, ⟨0, 34⟩, ⟨0, 51⟩], ⟨0, 106896⟩⟩, [1], [3]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 21⟩, ⟨0, 3⟩, ⟨0, 12⟩, ⟨5, 0⟩], ⟨0, 22548⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩], ⟨38592, 0⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨67, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨10, 0⟩], ⟨77184, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 442⟩, ⟨0, 397⟩, ⟨0, 317⟩, ⟨0, 0⟩, ⟨0, 85⟩], ⟨0, 656064⟩⟩, [7], [9]⟩,
      ⟨⟨![⟨212, 0⟩, ⟨167, 0⟩, ⟨87, 0⟩, ⟨0, 230⟩, ⟨0, 145⟩], ⟨8844, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨232, 0⟩, ⟨167, 0⟩, ⟨87, 0⟩, ⟨0, 210⟩, ⟨0, 145⟩], ⟨31164, 0⟩⟩, [7, 8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨6, 0⟩, ⟨0, 10⟩, ⟨0, 5⟩], ⟨10452, 0⟩⟩, [7, 8, 9, 10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 16⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 38592⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 116⟩, ⟨0, 181⟩, ⟨0, 261⟩, ⟨0, 558⟩, ⟨0, 493⟩], ⟨0, 948108⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨26, 0⟩, ⟨29, 0⟩], ⟨48156, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 4464⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 57084⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 18⟩, ⟨0, 34⟩, ⟨0, 29⟩], ⟨0, 57084⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [8, 7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [9, 9, 9, 9, 9, 9, 9, 9, 9, 9], [10, 11, 12, 13, 13, 13, 14, 14, 14], [15, 12, 13, 13, 13, 14, 14, 14], [12, 13, 13, 13, 14, 14, 14], [13, 13, 13, 14, 14, 14], [16, 16, 17, 17, 17], [18, 17, 17, 17], [17, 17, 17], [19, 20], [20], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0084 w150MassD6Chunk0084_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0085 w150MassD6Chunk0085_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558722242144119921664110308714355237256627502655949870811154292226061101932349849862144⟩]

theorem w150D6Packet0069_fast : w150D6Packet0069.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0069_checked : w150D6Packet0069.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0069_fast

theorem w150D6Packet0069_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0069) 32651735040000000000000 80527196520 = true := by decide +kernel


end Goldbach.DS7.Finite
