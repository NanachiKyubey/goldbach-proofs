import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part015
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0129 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4263, 4581, 5976, 7392, 10188], 9⟩, [⟨![456, 456, 660, 900, 1128], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 570, 660, 786, 1128], 1⟩, ⟨![513, 513, 660, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43848, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨43848, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨5, by decide⟩],
    14134775254479530674266518730466659809581582439449368613648315861979627520⟩,
  ⟨⟨⟨![5610, 5886, 7992, 9708, 14004], 12⟩, [⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 456, 672, 888, 1128], 1⟩, ⟨![456, 456, 660, 888, 1140], 1⟩, ⟨![456, 558, 660, 786, 1140], 1⟩, ⟨![507, 507, 660, 786, 1140], 1⟩, ⟨![456, 558, 672, 786, 1128], 1⟩, ⟨![507, 507, 672, 786, 1128], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 5, 6], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 6], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 6], ![0, 10, 8, 5, 6], ![0, 10, 8, 9, 6]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨85, 0⟩, ⟨0, 17⟩], ⟨35640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩, ⟨0, 1⟩], ⟨1560, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20460⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 17⟩, ⟨85, 0⟩, ⟨0, 17⟩], ⟨35640, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29856⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 6276⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 29856⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 20460⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩], ⟨6276, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 1, 1], [7, 7, 1, 1], [1, 8, 8], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨17, by decide⟩],
    14134775254479530674266518730466659809581582439449519729375765491603210240⟩,
  ⟨⟨⟨![3684, 3756, 5328, 6360, 9672], 8⟩, [⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 672, 786, 1230], 1⟩, ⟨![456, 456, 672, 816, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![456, 456, 660, 828, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨96, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 1476⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 1476⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨21, by decide⟩],
    14134775254479530674266518730466648920545840969418688901388327675020443648⟩]

theorem w150D5Packet0129_fast : w150D5Packet0129.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0129_checked : w150D5Packet0129.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0129_fast

theorem w150D5Packet0129_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0129) 96745881600000000 727833600 = true := by decide +kernel

def w150D5Packet0130 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4050, 4854, 5352, 7260, 7284], 8⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 73536⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12336⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨25, by decide⟩],
    14134775254479530674266507038453887833430480910895612520542331023264841728⟩,
  ⟨⟨⟨![4128, 4896, 5304, 7224, 7248], 8⟩, [⟨![480, 660, 660, 900, 900], 1⟩, ⟨![570, 570, 660, 900, 900], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 30420⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨5940, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨0, 17⟩], ⟨0, 27180⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨29, by decide⟩],
    14134775254479530674266507038453887833427884762466288438330258145218134016⟩,
  ⟨⟨⟨![4092, 4884, 5328, 7224, 7272], 8⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![564, 564, 660, 900, 912], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 4], ![0, 5, 3, 7, 6], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨22164, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨0, 16⟩, ⟨0, 33⟩], ⟨0, 59628⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨33, by decide⟩],
    14134775254479530674266507038453887833427884762466363996193979661495042048⟩,
  ⟨⟨⟨![4074, 4878, 5352, 7236, 7260], 8⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![558, 558, 660, 912, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 3], ![0, 7, 1, 4, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨0, 18⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 7752⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨34, 0⟩, ⟨34, 0⟩], ⟨53448, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0087 w150MassD5Chunk0087_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0088 w150MassD5Chunk0088_checked ⟨2, by decide⟩],
    14134775254479530674266507038453887833427884762466345106728065775100231680⟩]

theorem w150D5Packet0130_fast : w150D5Packet0130.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0130_checked : w150D5Packet0130.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0130_fast

theorem w150D5Packet0130_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0130) 96745881600000000 49019904 = true := by decide +kernel


end Goldbach.DS7.Finite
