import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0013 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3732, 5070, 5154, 5328, 9516], 8⟩, [⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨216, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 2184⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨41, by decide⟩],
    14134775254479536951368417805330804706497854601022002471559870802460409856⟩,
  ⟨⟨⟨![6234, 6990, 7752, 7992, 14232], 12⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨10980, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [1, 6, 8, 9], [2, 7, 10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨11, 0⟩, ⟨8, 0⟩, ⟨15, 0⟩], ⟨31380, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 4620⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9240⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨7, 0⟩], ⟨4620, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [5, 3, 3], [3, 3], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0007 w150MassD5Chunk0007_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨10, by decide⟩],
    14134775254479536951368417805330804706497844459817200055429411420082536448⟩]

theorem w150D5Packet0013_fast : w150D5Packet0013.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0013_checked : w150D5Packet0013.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0013_fast

theorem w150D5Packet0013_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0013) 96745881600000000 431972352 = true := by decide +kernel

def w150D5Packet0014 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5748, 7476, 7752, 7992, 14232], 12⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 3300⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨900, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨1, 0⟩], ⟨0, 2724⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 5124⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 7968⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 0, 0], [0, 0], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨22, by decide⟩],
    14134775254479536951368417805330804706497844459817200645724658828834766848⟩,
  ⟨⟨⟨![4972, 5500, 5764, 5976, 10188], 9⟩, [⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![600, 600, 600, 660, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![604, 604, 604, 660, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 7, 1, 3, 4], ![0, 7, 1, 6, 3], ![0, 7, 8, 1, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨3960, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨25200, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩], ⟨37080, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨8400, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨28, by decide⟩],
    14134775254479536951368417805330804706495248301484261211604654343134904320⟩]

theorem w150D5Packet0014_fast : w150D5Packet0014.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0014_checked : w150D5Packet0014.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0014_fast

theorem w150D5Packet0014_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0014) 96745881600000000 214078464 = true := by decide +kernel

def w150D5Packet0015 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7690, 8374, 8716, 9336, 16284], 14⟩, [⟨![580, 580, 580, 660, 1200], 1⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![600, 600, 600, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 9, 1, 2, 5], ![0, 9, 7, 8, 10], ![0, 9, 7, 11, 10], ![0, 9, 7, 2, 5], ![0, 9, 7, 8, 5], ![0, 7, 8, 12, 4], ![0, 7, 8, 12, 10], ![0, 7, 13, 3, 4], ![0, 7, 13, 12, 4], ![0, 7, 13, 12, 10], ![0, 7, 13, 11, 10]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨4680, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩, ⟨0, 15⟩], ⟨0, 4680⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 5220⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨1560, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 7200⟩⟩, [0, 1, 2, 6], [7, 8, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 1⟩, ⟨60, 0⟩], ⟨34380, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 20880⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨20, 0⟩], ⟨11460, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 7860⟩⟩, [3, 4, 5], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 12000⟩⟩, [6], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 8760⟩⟩, [6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 11⟩, ⟨0, 16⟩, ⟨0, 16⟩], ⟨0, 38400⟩⟩, [7, 11, 12], [8, 15, 16]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨6, 0⟩, ⟨16, 0⟩], ⟨38400, 0⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 119⟩, ⟨0, 16⟩, ⟨0, 80⟩], ⟨0, 192000⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨4, 0⟩], ⟨900, 0⟩⟩, [11, 13, 14], [12, 15, 16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 16⟩], ⟨0, 10560⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨12, 0⟩], ⟨2700, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 8⟩, ⟨12, 0⟩], ⟨2700, 0⟩⟩, [15], [16]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8], [4, 4, 9, 9, 10, 10, 10, 10, 10, 10], [11, 12, 12, 10, 10, 10, 10, 10, 10], [12, 12, 10, 10, 10, 10, 10, 10], [13, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10], [14, 15, 15, 11, 11], [15, 15, 11, 11], [16, 14, 14], [14, 14], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0008 w150MassD5Chunk0008_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨6, by decide⟩],
    14134775254479536951368417805330804706495248311387781525887696542294343680⟩]

theorem w150D5Packet0015_fast : w150D5Packet0015.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0015_checked : w150D5Packet0015.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0015_fast

theorem w150D5Packet0015_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0015) 96745881600000000 707595264 = true := by decide +kernel

def w150D5Packet0016 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8496, 9504, 10152, 10656, 18792], 16⟩, [⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 11, 3], ![0, 9, 12, 2, 3], ![0, 9, 12, 11, 3], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 10, 3, 4], ![0, 13, 10, 11, 3], ![0, 13, 14, 6, 3], ![0, 13, 14, 11, 3], ![0, 15, 1, 2, 3], ![0, 15, 1, 6, 3], ![0, 15, 12, 2, 3], ![0, 15, 12, 11, 3], ![0, 15, 14, 6, 3], ![0, 15, 14, 11, 3]], [
      ⟨⟨![⟨85, 0⟩, ⟨65, 0⟩, ⟨32, 0⟩, ⟨85, 0⟩], ⟨160920, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩], ⟨0, 3960⟩⟩, [0, 1, 4, 18], [2, 3, 5, 19]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨6840, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 16, 18, 19, 22], [6, 7, 8, 9, 10, 11, 14, 15, 17, 20, 21, 23]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 10200⟩⟩, [0, 1, 2, 3, 4, 5, 18, 19], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩], ⟨22680, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨6, 0⟩, ⟨15, 0⟩], ⟨30600, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨85, 0⟩, ⟨75, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨99840, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 6240⟩⟩, [6, 7, 10, 20], [8, 9, 11, 21]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 19176⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 4416⟩⟩, [6, 7, 8, 9, 10, 11, 20, 21], [12, 13, 14, 15, 16, 17, 22, 23]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 6696⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨16896, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨2280, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 10200⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨13, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨20400, 0⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 3504⟩⟩, [14, 15], [16, 17]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [9, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [15, 3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [3, 3, 16, 16, 17, 17, 17, 17, 17, 17], [13, 18, 18, 17, 17, 17, 17, 17, 17], [18, 18, 17, 17, 17, 17, 17, 17], [3, 17, 17, 17, 17, 17, 17], [17, 17, 17, 17, 17, 17], [1, 3, 3, 4, 4], [3, 3, 4, 4], [9, 11, 11], [11, 11], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0009 w150MassD5Chunk0009_checked ⟨30, by decide⟩],
    14134775254479536951368417805330804706495248311387932641615146171917926400⟩]

theorem w150D5Packet0016_fast : w150D5Packet0016.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0016_checked : w150D5Packet0016.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0016_fast

theorem w150D5Packet0016_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0016) 96745881600000000 395394048 = true := by decide +kernel


end Goldbach.DS7.Finite
