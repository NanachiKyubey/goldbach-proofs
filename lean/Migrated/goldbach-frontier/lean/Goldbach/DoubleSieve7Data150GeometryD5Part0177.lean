import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part021
import Goldbach.DoubleSieve7Data150MassD5Part022
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0177 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7732, 8604, 11116, 11660, 18488], 16⟩, [⟨![456, 456, 780, 780, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 456, 744, 744, 1200], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![456, 554, 676, 786, 1128], 1⟩, ⟨![505, 505, 676, 786, 1128], 1⟩, ⟨![456, 456, 774, 786, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 7, 9, 12, 10], ![0, 13, 1, 3, 4], ![0, 13, 1, 5, 3], ![0, 13, 7, 11, 10], ![0, 13, 7, 12, 10], ![0, 13, 14, 3, 4], ![0, 13, 14, 11, 4], ![0, 13, 14, 11, 10], ![0, 13, 7, 1, 4], ![0, 13, 7, 11, 4], ![0, 15, 9, 12, 10], ![0, 15, 13, 14, 10], ![0, 15, 13, 12, 10]], [
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 47496⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 63492⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨25608, 0⟩⟩, [0, 1, 2], [15, 16, 17]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63036, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩], ⟨50160, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 148⟩, ⟨182, 0⟩, ⟨17, 0⟩, ⟨221, 0⟩], ⟨201144, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨25116, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩], ⟨11832, 0⟩⟩, [3, 4, 5], [15, 16, 17]⟩,
      ⟨⟨![⟨70174, 0⟩, ⟨72930, 0⟩, ⟨72777, 0⟩, ⟨70278, 0⟩], ⟨176838324, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1157⟩, ⟨0, 1157⟩, ⟨0, 1130⟩, ⟨0, 689⟩], ⟨0, 2474004⟩⟩, [6, 7, 10], [8, 9, 12]⟩,
      ⟨⟨![⟨104, 0⟩, ⟨0, 2652⟩, ⟨0, 2499⟩, ⟨0, 0⟩], ⟨0, 3111108⟩⟩, [6, 7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1430⟩, ⟨0, 1430⟩, ⟨0, 1427⟩, ⟨0, 1378⟩], ⟨0, 3492060⟩⟩, [6, 7, 10], [11, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 4675⟩, ⟨0, 715⟩, ⟨0, 688⟩, ⟨0, 247⟩], ⟨0, 3187140⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1105, 0⟩, ⟨169, 0⟩, ⟨196, 0⟩, ⟨637, 0⟩], ⟨1230684, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨715, 0⟩, ⟨715, 0⟩, ⟨688, 0⟩, ⟨247, 0⟩], ⟨1381380, 0⟩⟩, [8, 9], [13, 14]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨0, 49⟩], ⟨0, 0⟩⟩, [10, 11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨0, 715⟩, ⟨0, 688⟩, ⟨0, 247⟩], ⟨0, 1381380⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 715⟩, ⟨0, 2145⟩, ⟨0, 2064⟩, ⟨0, 741⟩], ⟨0, 3492060⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨64968, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨0, 85⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 64968⟩⟩, [16], [17]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8], [9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13], [10, 10, 11, 11, 11, 12, 12, 13, 13, 13], [14, 15, 15, 15, 16, 16, 13, 13, 13], [15, 15, 15, 16, 16, 13, 13, 13], [12, 10, 17, 17, 13, 13, 13], [18, 17, 17, 13, 13, 13], [17, 17, 13, 13, 13], [19, 13, 13, 13], [13, 13, 13], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨17, by decide⟩],
    14134775254479525966440240574482284227186206292657031113137496638498013184⟩,
  ⟨⟨⟨![4062, 4874, 5412, 5420, 9032], 8⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![558, 558, 678, 678, 1128], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![456, 660, 678, 678, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨28560, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨26, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨63036, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0125 w150MassD5Chunk0125_checked ⟨21, by decide⟩],
    14134775254479525966440240574482284227183610144227763699323231390333403136⟩]

theorem w150D5Packet0177_fast : w150D5Packet0177.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0177_checked : w150D5Packet0177.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0177_fast

theorem w150D5Packet0177_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0177) 96745881600000000 8076668928 = true := by decide +kernel

def w150D5Packet0178 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3729, 3891, 5502, 5916, 9762], 8⟩, [⟨![456, 456, 676, 676, 1336], 1⟩, ⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 456, 702, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 456, 744, 744, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 13⟩], ⟨78552, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 13⟩], ⟨78552, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 13⟩], ⟨50160, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨3, by decide⟩],
    14134775254479525966440240574482273338150464822626200285150058821915246592⟩,
  ⟨⟨⟨![4005, 4719, 6084, 6894, 7098], 8⟩, [⟨![456, 558, 786, 900, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨558, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4842⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨7, by decide⟩],
    14134775254479525966440217190456762052955486165707528355354872854188392448⟩,
  ⟨⟨⟨![5424, 5768, 6336, 7310, 7562], 9⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨0, 94⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 140400⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨39, 0⟩, ⟨0, 0⟩], ⟨98964, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 20718⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨94, 0⟩, ⟨39, 0⟩, ⟨78, 0⟩], ⟨140400, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 67800⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨13, by decide⟩],
    14134775254479525966440217190456762052952890017278204273142799976141684736⟩]

theorem w150D5Packet0178_fast : w150D5Packet0178.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0178_checked : w150D5Packet0178.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0178_fast

theorem w150D5Packet0178_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0178) 96745881600000000 11582898912 = true := by decide +kernel

def w150D5Packet0179 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6705, 7515, 8552, 9872, 10556], 12⟩, [⟨![619, 619, 676, 786, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 10, 1, 2, 3], ![0, 10, 1, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 9, 3], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 3]], [
      ⟨⟨![⟨2255, 0⟩, ⟨2035, 0⟩, ⟨0, 78⟩, ⟨2255, 0⟩], ⟨4375212, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 41⟩], ⟨0, 80508⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 53⟩], ⟨0, 108396⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2035, 0⟩, ⟨0, 78⟩, ⟨2067, 0⟩], ⟨4227444, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 8148⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩], ⟨0, 146928⟩⟩, [4, 6, 7, 10], [5, 8, 9, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 0⟩, ⟨94, 0⟩], ⟨73884, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 45⟩], ⟨0, 60252⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 46⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 126900⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨55, 0⟩, ⟨0, 41⟩], ⟨73044, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [2, 2, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [6, 5, 5, 7, 7], [5, 5, 7, 7], [8, 9, 9], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0126 w150MassD5Chunk0126_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨3, by decide⟩],
    14134775254479525966440217190456762052952890017278279831006521492418592768⟩,
  ⟨⟨⟨![8373, 9831, 11712, 13622, 14062], 16⟩, [⟨![562, 562, 676, 900, 900], 1⟩, ⟨![621, 621, 786, 786, 786], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![564, 564, 786, 786, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 684, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 5, 4], ![0, 1, 8, 7, 4], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 10, 6, 7], ![0, 9, 10, 11, 6], ![0, 9, 12, 1, 6], ![0, 9, 12, 11, 6], ![0, 9, 12, 13, 11], ![0, 9, 14, 13, 11], ![0, 9, 14, 10, 11], ![0, 15, 8, 5, 4], ![0, 15, 8, 7, 4], ![0, 15, 9, 8, 7], ![0, 15, 9, 10, 7], ![0, 15, 9, 14, 10]], [
      ⟨⟨![⟨47, 0⟩, ⟨49, 0⟩, ⟨48, 0⟩, ⟨96, 0⟩], ⟨172800, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 55⟩], ⟨0, 109968⟩⟩, [0, 1, 4, 15], [2, 3, 5, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨110, 0⟩, ⟨2734, 0⟩, ⟨2695, 0⟩], ⟨4335504, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨57, 0⟩, ⟨55, 0⟩], ⟨88032, 0⟩⟩, [0, 1, 2, 3, 4, 5, 15, 16], [6, 7, 8, 9, 10, 11, 17, 18]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0, 1, 2, 3, 4, 5, 15, 16], [12, 13, 14, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩], ⟨78348, 0⟩⟩, [0, 1, 2, 3, 4, 5], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨2736, 0⟩, ⟨2640, 0⟩], ⟨4225536, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨51, 0⟩, ⟨944, 0⟩, ⟨944, 0⟩], ⟨1523712, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨15015, 0⟩, ⟨58905, 0⟩, ⟨0, 36684⟩, ⟨2860, 0⟩], ⟨19318656, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 1155⟩, ⟨0, 186⟩, ⟨0, 220⟩], ⟨0, 1621956⟩⟩, [6, 7, 10, 17], [8, 9, 11, 18]⟩,
      ⟨⟨![⟨1155, 0⟩, ⟨0, 1155⟩, ⟨3876, 0⟩, ⟨3740, 0⟩], ⟨5986176, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨0, 64524⟩⟩, [6, 7, 8, 9, 10, 11, 17, 18], [12, 13, 14, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 2214⟩⟩, [6, 7, 8, 9, 10, 11], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 440⟩, ⟨0, 495⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨0, 513978⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨10800, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 10800⟩⟩, [12], [13, 14]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨57324, 0⟩⟩, [12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨49, 0⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨42924, 0⟩⟩, [13], [14]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [1, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12], [9, 9, 10, 10, 11, 11, 11, 12, 12, 12, 12, 12], [13, 14, 14, 11, 11, 11, 12, 12, 12, 12, 12], [14, 14, 11, 11, 11, 12, 12, 12, 12, 12], [9, 11, 11, 11, 12, 12, 12, 12, 12], [11, 11, 11, 12, 12, 12, 12, 12], [15, 15, 16, 16, 16, 16, 16], [17, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16], [1, 3, 3, 4], [3, 3, 4], [9, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0127 w150MassD5Chunk0127_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0128 w150MassD5Chunk0128_checked ⟨7, by decide⟩],
    14134775254479525966440217190456762052952890017278260941540607606023782400⟩]

theorem w150D5Packet0179_fast : w150D5Packet0179.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0179_checked : w150D5Packet0179.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0179_fast

theorem w150D5Packet0179_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0179) 96745881600000000 17373962016 = true := by decide +kernel


end Goldbach.DS7.Finite
