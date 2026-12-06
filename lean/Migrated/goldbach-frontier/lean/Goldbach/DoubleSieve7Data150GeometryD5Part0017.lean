import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0017 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5904, 7560, 7632, 7992, 14112], 12⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨660, 0⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 3960⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 10], [3, 4, 5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 10200⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨5, 0⟩], ⟨4620, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6240, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 4416⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 8, 8, 8], [0, 8, 8, 8], [8, 8, 8], [9, 9], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨3, by decide⟩],
    14134775254479536951368417805330804706495248311387933231910393580670156800⟩,
  ⟨⟨⟨![5742, 6966, 7422, 7992, 15078], 12⟩, [⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9648⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨9864, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 8, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩], ⟨10728, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 4824⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩, ⟨4, 0⟩], ⟨10512, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5256, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨10728, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨5040, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 1, 1, 7, 7], [1, 1, 7, 7], [6, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨15, by decide⟩],
    14134775254479536951368417805330793817462113130991171643572432985877643264⟩]

theorem w150D5Packet0017_fast : w150D5Packet0017.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0017_checked : w150D5Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0017_fast

theorem w150D5Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0017) 96745881600000000 1866364416 = true := by decide +kernel

def w150D5Packet0018 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4044, 4224, 4584, 5328, 10620], 8⟩, [⟨![530, 530, 530, 660, 1350], 1⟩, ⟨![526, 526, 526, 672, 1350], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 14⟩], ⟨0, 6060⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 10560⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 5280⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨19, by decide⟩],
    14134775254479536951368417805330793817462113764816471794571614682393608192⟩,
  ⟨⟨⟨![7734, 8448, 9564, 10656, 21198], 16⟩, [⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![558, 558, 558, 672, 1254], 1⟩, ⟨![462, 462, 654, 672, 1350], 1⟩, ⟨![462, 558, 558, 672, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩, ⟨![474, 558, 558, 660, 1350], 1⟩, ⟨![456, 561, 561, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![552, 564, 564, 672, 1248], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 564, 564, 672, 1344], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![456, 570, 570, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 9, 2], ![0, 7, 8, 2, 3], ![0, 7, 8, 10, 9], ![0, 7, 11, 10, 9], ![0, 12, 13, 1, 2], ![0, 12, 13, 9, 2], ![0, 12, 1, 2, 3], ![0, 12, 1, 5, 3], ![0, 12, 8, 9, 2], ![0, 12, 8, 2, 3], ![0, 12, 8, 10, 9], ![0, 12, 14, 13, 9], ![0, 12, 14, 10, 9], ![0, 15, 11, 10, 9], ![0, 15, 14, 13, 9], ![0, 15, 14, 10, 9]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 24⟩], ⟨0, 36486⟩⟩, [0, 10], [1, 2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4248, 0⟩⟩, [0, 1, 2, 10, 11], [3, 4, 5, 6, 7, 12, 13, 14]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨41292, 0⟩⟩, [0, 1, 2], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨6516, 0⟩⟩, [0, 1, 2, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 31⟩, ⟨0, 37⟩, ⟨0, 48⟩], ⟨0, 72972⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨33, 0⟩, ⟨35, 0⟩, ⟨34, 0⟩], ⟨61908, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1794, 0⟩⟩, [3, 5, 13], [6, 7, 14]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 31⟩], ⟨0, 16368⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [3, 4, 5, 6, 7, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30954⟩⟩, [4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩], ⟨28248, 0⟩⟩, [4, 12], [6, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨33, 0⟩, ⟨31, 0⟩, ⟨32, 0⟩], ⟨56496, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨31, 0⟩], ⟨37014, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 20646⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨31, 0⟩], ⟨16368, 0⟩⟩, [8, 9], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [8, 9], [15, 16]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨31, 0⟩, ⟨29, 0⟩, ⟨31, 0⟩], ⟨53568, 0⟩⟩, [8, 9, 10, 11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨4824, 0⟩⟩, [15, 18], [16, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩], ⟨0, 9648⟩⟩, [17], [18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 5, 5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [12, 13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [13, 13, 14, 14, 14, 15, 15, 16, 16, 16], [0, 1, 1, 1, 3, 3, 16, 16, 16], [1, 1, 1, 3, 3, 16, 16, 16], [9, 10, 8, 8, 16, 16, 16], [6, 8, 8, 16, 16, 16], [8, 8, 16, 16, 16], [17, 16, 16, 16], [16, 16, 16], [18, 18], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0010 w150MassD5Chunk0010_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨17, by decide⟩],
    14134775254479536951368417805330793817462113130991171680456913934042005504⟩]

theorem w150D5Packet0018_fast : w150D5Packet0018.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0018_checked : w150D5Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0018_fast

theorem w150D5Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0018) 96745881600000000 1100957184 = true := by decide +kernel

def w150D5Packet0019 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6234, 6654, 7584, 7992, 14736], 12⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 570, 672, 1242], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 11⟩, ⟨0, 8⟩, ⟨0, 15⟩], ⟨0, 31380⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 6⟩], ⟨0, 5160⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨4620, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 9⟩], ⟨0, 9420⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 4620⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 11⟩], ⟨0, 7920⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9240⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0011 w150MassD5Chunk0011_checked ⟨29, by decide⟩],
    14134775254479536951368417805330793817462102989786369227441973603499769856⟩]

theorem w150D5Packet0019_fast : w150D5Packet0019.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0019_checked : w150D5Packet0019.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0019_fast

theorem w150D5Packet0019_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0019) 96745881600000000 984130560 = true := by decide +kernel


end Goldbach.DS7.Finite
