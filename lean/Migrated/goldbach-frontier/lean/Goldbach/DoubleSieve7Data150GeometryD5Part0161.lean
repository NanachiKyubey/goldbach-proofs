import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part019
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0161 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6084, 7348, 8088, 9472, 12208], 12⟩, [⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 2], ![0, 10, 1, 2, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 1, 2], ![0, 10, 11, 9, 2], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 17⟩], ⟨0, 46266⟩⟩, [0, 6], [1, 2, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2, 6, 7], [3, 4, 5, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 12684⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3930⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 78816⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨42726, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨26106, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨35592, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨558, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 1, 1], [7, 7, 1, 1], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0110 w150MassD5Chunk0110_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨3, by decide⟩],
    14134775254479527535715651037126343225898723507371878098728686358397714432⟩,
  ⟨⟨⟨![5570, 5630, 6740, 7880, 10180], 10⟩, [⟨![564, 564, 672, 786, 1014], 1⟩, ⟨![558, 558, 672, 798, 1014], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![550, 566, 676, 786, 1022], 1⟩, ⟨![558, 570, 672, 786, 1014], 1⟩, ⟨![546, 570, 672, 786, 1026], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 676, 786, 1022], 1⟩, ⟨![558, 558, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 9, 8, 2, 4], ![0, 9, 1, 2, 4], ![0, 9, 1, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3930⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2], [3, 1, 1, 2, 2, 2], [1, 1, 2, 2, 2], [2, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨11, by decide⟩],
    14134775254479527535715651037126343225898723507371878117157416033597784064⟩]

theorem w150D5Packet0161_fast : w150D5Packet0161.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0161_checked : w150D5Packet0161.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0161_fast

theorem w150D5Packet0161_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0161) 96745881600000000 11707392 = true := by decide +kernel

def w150D5Packet0162 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5686, 6114, 8088, 9860, 13452], 12⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![456, 566, 676, 786, 1116], 1⟩, ⟨![456, 456, 676, 896, 1116], 1⟩, ⟨![511, 511, 676, 786, 1116], 1⟩, ⟨![456, 570, 672, 786, 1116], 1⟩, ⟨![513, 513, 672, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 5, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨165, 0⟩, ⟨55, 0⟩], ⟨210540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨130332, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 57⟩, ⟨0, 2⟩], ⟨0, 40104⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨23, by decide⟩],
    14134775254479527535715651037126299669758353775677822218445469263127904256⟩,
  ⟨⟨⟨![4255, 4557, 6072, 7376, 10140], 9⟩, [⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 558, 676, 786, 1124], 1⟩, ⟨![456, 456, 676, 888, 1124], 1⟩, ⟨![507, 507, 676, 786, 1124], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 49⟩], ⟨0, 88200⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 124248⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 89772⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨29, by decide⟩],
    14134775254479527535715651037126299669758353775677973334172918892751486976⟩]

theorem w150D5Packet0162_fast : w150D5Packet0162.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0162_checked : w150D5Packet0162.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0162_fast

theorem w150D5Packet0162_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0162) 96745881600000000 77755392 = true := by decide +kernel

def w150D5Packet0163 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5600, 5856, 8088, 9688, 13968], 12⟩, [⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![456, 456, 676, 884, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 7, 5, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6912, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨6912, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩, ⟨1, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨31368, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨931, 0⟩, ⟨49, 0⟩], ⟨713832, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨5, 0⟩, ⟨17, 0⟩, ⟨5, 0⟩], ⟨31368, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 51⟩, ⟨0, 2⟩], ⟨0, 36048⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 8, 8], [8, 8], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0111 w150MassD5Chunk0111_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨2, by decide⟩],
    14134775254479527535715651037126277891686870835616311678198043259585953792⟩,
  ⟨⟨⟨![3676, 3732, 5392, 6344, 9656], 8⟩, [⟨![456, 456, 672, 786, 1230], 1⟩, ⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 456, 676, 812, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 5340⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6912⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 6912⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨6, by decide⟩],
    14134775254479527535715651037126267002651129365585480850210605443003187200⟩]

theorem w150D5Packet0163_fast : w150D5Packet0163.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0163_checked : w150D5Packet0163.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0163_fast

theorem w150D5Packet0163_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0163) 96745881600000000 192076800 = true := by decide +kernel


end Goldbach.DS7.Finite
