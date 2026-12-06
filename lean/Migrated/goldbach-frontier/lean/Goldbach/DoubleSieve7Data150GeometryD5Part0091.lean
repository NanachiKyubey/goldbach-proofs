import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0091 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6084, 7020, 7968, 8016, 14112], 12⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 6, 5, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 1, 3, 4], ![0, 10, 1, 6, 4], ![0, 10, 11, 3, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 6, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨2400, 0⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨28, 0⟩, ⟨3, 0⟩], ⟨27480, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨10980, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨15, 0⟩], ⟨11220, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨900, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨0, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨6, 0⟩], ⟨1200, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩, ⟨12, 0⟩], ⟨20400, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨11, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨36000, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0062 w150MassD5Chunk0062_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨4, by decide⟩],
    14134775254479530674266682418650040870708421252150783953073966956048023552⟩,
  ⟨⟨⟨![4632, 6300, 6624, 6672, 11772], 10⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 7⟩, ⟨3, 0⟩], ⟨0, 3432⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨0, 2400⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 1⟩], ⟨2724, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 900⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 576⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨12, by decide⟩],
    14134775254479530674266682418650040870708421252150784543369214364800253952⟩,
  ⟨⟨⟨![4200, 4920, 5304, 5328, 9048], 8⟩, [⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨25200, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨16, by decide⟩],
    14134775254479530674266682418650040870705825093817845109249209879100391424⟩]

theorem w150D5Packet0091_fast : w150D5Packet0091.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0091_checked : w150D5Packet0091.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0091_fast

theorem w150D5Packet0091_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0091) 96745881600000000 193840128 = true := by decide +kernel

def w150D5Packet0092 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4164, 4908, 5304, 5352, 9072], 8⟩, [⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 3, 6, 7], ![0, 5, 3, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨28800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 16⟩, ⟨15, 0⟩], ⟨0, 1800⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨20, by decide⟩],
    14134775254479530674266682418650040870705825103721365423532252078259830784⟩,
  ⟨⟨⟨![6192, 7296, 7968, 8016, 13728], 12⟩, [⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![564, 564, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![558, 558, 672, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 2, 3, 4], ![0, 8, 1, 2, 4], ![0, 8, 1, 4, 6], ![0, 8, 7, 9, 4], ![0, 8, 10, 4, 6], ![0, 8, 10, 9, 4], ![0, 8, 7, 2, 4], ![0, 7, 11, 3, 4], ![0, 7, 11, 9, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 32⟩, ⟨17, 0⟩], ⟨6840, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 27960⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 17⟩], ⟨0, 30600⟩⟩, [0, 1, 2], [10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨0, 6840⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨10104, 0⟩⟩, [3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 39180⟩⟩, [3], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 16⟩, ⟨16, 0⟩], ⟨0, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 20088⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [4, 5, 10], [7, 8, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [4, 5, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩], ⟨0, 12336⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨1116, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [6], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨1116, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3], [5, 5, 5, 5, 5, 5, 6, 6], [7, 8, 9, 9, 10, 11, 11], [8, 9, 9, 10, 11, 11], [12, 12, 13, 11, 11], [10, 14, 11, 11], [14, 11, 11], [11, 11], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨32, by decide⟩],
    14134775254479530674266682418650040870705825103721516539259701707883413504⟩,
  ⟨⟨⟨![3264, 4584, 4632, 4668, 8052], 7⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨35, by decide⟩],
    14134775254479530674266682418650040870705825103721517129554949116635643904⟩]

theorem w150D5Packet0092_fast : w150D5Packet0092.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0092_checked : w150D5Packet0092.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0092_fast

theorem w150D5Packet0092_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0092) 96745881600000000 80372736 = true := by decide +kernel


end Goldbach.DS7.Finite
