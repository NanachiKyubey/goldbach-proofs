import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0006 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6732, 6900, 7905, 8211, 17052], 13⟩, [⟨![465, 465, 660, 660, 1350], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![558, 558, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![474, 474, 642, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 4, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 3, 4], ![0, 7, 8, 4, 5], ![0, 7, 8, 9, 5], ![0, 7, 8, 9, 10], ![0, 11, 6, 4, 5], ![0, 11, 8, 4, 5], ![0, 11, 8, 9, 5], ![0, 11, 8, 9, 10], ![0, 11, 8, 10, 12]], [
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩], ⟨13860, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 57⟩, ⟨0, 62⟩, ⟨0, 62⟩], ⟨0, 106020⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 57⟩, ⟨0, 62⟩, ⟨10, 0⟩], ⟨0, 58500⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 3⟩, ⟨0, 26⟩, ⟨0, 2⟩], ⟨0, 31500⟩⟩, [3, 4], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 3⟩, ⟨0, 62⟩, ⟨0, 0⟩], ⟨0, 72540⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 3⟩, ⟨0, 62⟩, ⟨0, 6⟩], ⟨0, 76500⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 425⟩, ⟨0, 51⟩, ⟨0, 434⟩, ⟨0, 42⟩], ⟨0, 535500⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 25⟩, ⟨0, 186⟩, ⟨0, 18⟩], ⟨0, 229500⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 3⟩], ⟨0, 38250⟩⟩, [7, 11], [8, 12]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 62⟩, ⟨0, 31⟩], ⟨0, 89280⟩⟩, [9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 10980⟩⟩, [9], [13]⟩,
      ⟨⟨![⟨0, 170⟩, ⟨0, 170⟩, ⟨0, 310⟩, ⟨0, 217⟩], ⟨0, 505920⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 272⟩, ⟨0, 272⟩, ⟨0, 496⟩, ⟨0, 279⟩], ⟨0, 764460⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 0⟩], ⟨0, 36270⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3], [0, 4, 5, 5, 5, 6, 6, 6, 6, 6], [4, 5, 5, 5, 6, 6, 6, 6, 6], [7, 7, 7, 6, 6, 6, 6, 6], [8, 9, 6, 6, 6, 6, 6], [10, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6], [11, 11, 11, 12], [13, 14, 15], [10, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0003 w150MassD5Chunk0003_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨6, by decide⟩],
    14134775254479536951368604877540372173035633061444957538848217919781863424⟩,
  ⟨⟨⟨![2860, 2920, 2950, 3240, 6030], 5⟩, [⟨![580, 580, 580, 660, 1200], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨7, by decide⟩],
    14134775254479536951368604877540372173033036913015538382126774685077078016⟩,
  ⟨⟨⟨![5544, 5772, 6105, 6465, 12114], 10⟩, [⟨![558, 558, 642, 642, 1200], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 3], ![0, 5, 6, 7, 1], ![0, 5, 7, 1, 3], ![0, 5, 7, 8, 3], ![0, 9, 2, 3, 4], ![0, 9, 5, 2, 3], ![0, 9, 5, 8, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 780⟩⟩, [0], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 30⟩], ⟨0, 46800⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 10⟩], ⟨0, 15600⟩⟩, [1], [3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨10, 0⟩], ⟨10020, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨6, 0⟩, ⟨20, 0⟩], ⟨31200, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨12, 0⟩, ⟨40, 0⟩], ⟨23340, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 5580⟩⟩, [6], [7]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1], [2, 3, 3, 4, 4, 4], [5, 5, 4, 4, 4], [6, 4, 4, 4], [4, 4, 4], [7, 7], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨15, by decide⟩],
    14134775254479536951368604877540372173033036913015689497854224314700660736⟩]

theorem w150D5Packet0006_fast : w150D5Packet0006.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0006_checked : w150D5Packet0006.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0006_fast

theorem w150D5Packet0006_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0006) 96745881600000000 2287211904 = true := by decide +kernel

def w150D5Packet0007 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5886, 6522, 6675, 7065, 13452], 11⟩, [⟨![474, 642, 642, 642, 1200], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 4], ![0, 1, 3, 7, 6], ![0, 8, 1, 2, 3], ![0, 8, 1, 3, 7], ![0, 8, 9, 1, 7], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 2, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨9, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩], ⟨14400, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨3, 0⟩, ⟨0, 4⟩], ⟨0, 4800⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 7200⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨4, 0⟩], ⟨0, 780⟩⟩, [0, 1, 2, 3], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 6⟩, ⟨0, 20⟩], ⟨0, 31200⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 8⟩], ⟨0, 12000⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 5⟩, ⟨0, 16⟩, ⟨0, 24⟩], ⟨0, 36000⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩], ⟨6420, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨15180, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 3, 3, 3], [4, 2, 2, 2, 3, 3, 3], [2, 2, 2, 3, 3, 3], [5, 6, 7, 7, 7], [6, 7, 7, 7], [7, 7, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨25, by decide⟩],
    14134775254479536951368604877540372173033036913015690088149471723452891136⟩,
  ⟨⟨⟨![6696, 6822, 6918, 7296, 15468], 12⟩, [⟨![1125, 1125, 1125, 1125, 2700], 2⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![570, 570, 570, 660, 1230], 1⟩, ⟨![558, 558, 582, 660, 1242], 1⟩, ⟨![546, 570, 570, 660, 1254], 1⟩, ⟨![516, 600, 600, 600, 1284], 1⟩, ⟨![558, 558, 621, 621, 1242], 1⟩, ⟨![558, 558, 558, 660, 1266], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩, ⟨![558, 558, 567, 567, 1350], 1⟩, ⟨![558, 558, 558, 576, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 5], ![0, 7, 2, 3, 4], ![0, 7, 3, 5, 6], ![0, 7, 3, 4, 5], ![0, 7, 8, 5, 6], ![0, 7, 8, 9, 6], ![0, 7, 8, 9, 10]], [
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨17, 0⟩, ⟨0, 4⟩], ⟨0, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 13500⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 27⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 31500⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 17⟩, ⟨4, 0⟩], ⟨0, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 0⟩, ⟨0, 6⟩], ⟨0, 76500⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨425, 0⟩, ⟨485, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨535500, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 425⟩, ⟨0, 459⟩, ⟨0, 26⟩, ⟨0, 42⟩], ⟨0, 535500⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 193⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 229500⟩⟩, [4, 5], [8]⟩,
      ⟨⟨![⟨0, 119⟩, ⟨0, 323⟩, ⟨0, 13⟩, ⟨0, 21⟩], ⟨0, 267750⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 31⟩, ⟨0, 3⟩], ⟨0, 38250⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2], [4, 4, 4, 4, 4], [5, 6, 6, 7], [6, 6, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0004 w150MassD5Chunk0004_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨1, by decide⟩],
    14134775254479536951368604877540372173033036913015690125033952671617253376⟩,
  ⟨⟨⟨![3843, 4370, 4760, 4955, 10872], 8⟩, [⟨![456, 598, 598, 598, 1350], 1⟩, ⟨![456, 592, 592, 592, 1368], 1⟩, ⟨![456, 558, 558, 660, 1368], 1⟩, ⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![558, 558, 558, 558, 1368], 1⟩, ⟨![456, 567, 567, 660, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![549, 567, 567, 567, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 4, 7]], [
      ⟨⟨![⟨40, 0⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨40, 0⟩], ⟨79236, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨40, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨34, 0⟩], ⟨79236, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨20, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨39618, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0005 w150MassD5Chunk0005_checked ⟨5, by decide⟩],
    14134775254479536951368604877540366728517772467789086455600383519478513664⟩]

theorem w150D5Packet0007_fast : w150D5Packet0007.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0007_checked : w150D5Packet0007.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0007_fast

theorem w150D5Packet0007_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0007) 96745881600000000 2727638064 = true := by decide +kernel


end Goldbach.DS7.Finite
