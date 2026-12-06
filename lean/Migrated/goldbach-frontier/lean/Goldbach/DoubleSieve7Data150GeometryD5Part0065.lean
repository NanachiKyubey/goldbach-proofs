import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part008
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0065 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5457, 6144, 6594, 9354, 12051], 11⟩, [⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![468, 558, 558, 900, 1116], 1⟩, ⟨![456, 564, 564, 900, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 621, 621, 786, 1116], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 3], ![0, 5, 6, 7, 1], ![0, 8, 9, 7, 10], ![0, 8, 9, 6, 7], ![0, 8, 5, 6, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨8, 0⟩], ⟨28404, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩], ⟨30732, 0⟩⟩, [0], [4, 5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨152, 0⟩, ⟨171, 0⟩, ⟨64, 0⟩], ⟨248436, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩], ⟨26832, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨323, 0⟩, ⟨323, 0⟩, ⟨128, 0⟩], ⟨496872, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 3⟩], ⟨0, 34620⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 19⟩, ⟨0, 57⟩, ⟨0, 6⟩], ⟨0, 69240⟩⟩, [4, 5], [6]⟩]⟩,
    [[0, 0, 0, 1, 1, 1], [2, 2, 3, 3, 3], [4, 3, 3, 3], [3, 3, 3], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0044 w150MassD5Chunk0044_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨0, by decide⟩],
    14134775254479536951368254117147488979585464608505571510340059951439806464⟩,
  ⟨⟨⟨![2565, 2655, 3210, 4410, 5160], 5⟩, [⟨![513, 513, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨1, by decide⟩],
    14134775254479536951368254117147488979585454467300769370929339023168110592⟩,
  ⟨⟨⟨![6459, 7419, 8265, 11064, 13593], 13⟩, [⟨![456, 570, 660, 900, 1014], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![468, 558, 660, 900, 1014], 1⟩, ⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![546, 570, 570, 900, 1014], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 2], ![0, 5, 8, 1, 2], ![0, 5, 8, 6, 2], ![0, 5, 9, 1, 2], ![0, 5, 9, 7, 10], ![0, 5, 9, 7, 2], ![0, 11, 1, 2, 3], ![0, 11, 12, 2, 3], ![0, 11, 12, 7, 2], ![0, 11, 9, 1, 2], ![0, 11, 9, 7, 10], ![0, 11, 9, 7, 2], ![0, 5, 11, 9, 10]], [
      ⟨⟨![⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 28188⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 38532⟩⟩, [0], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 40104⟩⟩, [0], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨15, 0⟩], ⟨45534, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 608⟩, ⟨0, 285⟩, ⟨0, 480⟩], ⟨0, 1113948⟩⟩, [1], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 49392⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 32994⟩⟩, [1, 2, 3, 4, 5, 6], [13]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18060⟩⟩, [2, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 263⟩, ⟨0, 323⟩, ⟨0, 255⟩, ⟨0, 255⟩], ⟨0, 701838⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 323⟩, ⟨0, 315⟩, ⟨0, 255⟩], ⟨0, 768798⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 15⟩], ⟨0, 45534⟩⟩, [4], [6]⟩,
      ⟨⟨![⟨304, 0⟩, ⟨304, 0⟩, ⟨285, 0⟩, ⟨240, 0⟩], ⟨716004, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 323⟩, ⟨0, 38⟩, ⟨0, 361⟩, ⟨0, 4⟩], ⟨0, 410808⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨15774, 0⟩⟩, [7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨25170, 0⟩⟩, [7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨323, 0⟩, ⟨608, 0⟩, ⟨285, 0⟩, ⟨64, 0⟩], ⟨739548, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨11310, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨285, 0⟩, ⟨0, 38⟩, ⟨30, 0⟩], ⟨164370, 0⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 304⟩, ⟨19, 0⟩, ⟨0, 32⟩], ⟨0, 189540⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2], [3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6], [7, 8, 8, 8, 5, 5, 5, 5, 5, 5, 6], [8, 8, 8, 5, 5, 5, 5, 5, 5, 6], [9, 10, 5, 5, 5, 5, 5, 5, 6], [11, 5, 5, 5, 5, 5, 5, 6], [5, 5, 5, 5, 5, 5, 6], [12, 12, 13, 13, 13, 14], [7, 15, 15, 15, 14], [15, 15, 15, 14], [16, 17, 14], [18, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨15, by decide⟩],
    14134775254479536951368254117147488979585454467300769666076118302614093824⟩]

theorem w150D5Packet0065_fast : w150D5Packet0065.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0065_checked : w150D5Packet0065.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0065_fast

theorem w150D5Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0065) 96745881600000000 12719941920 = true := by decide +kernel

def w150D5Packet0066 : List (ChamberPacket 4) := [
  ⟨⟨⟨![8292, 8664, 9963, 13422, 17259], 16⟩, [⟨![519, 519, 660, 786, 1116], 1⟩, ⟨![558, 558, 660, 810, 1014], 1⟩, ⟨![456, 582, 660, 786, 1116], 1⟩, ⟨![534, 582, 660, 786, 1038], 1⟩, ⟨![495, 621, 621, 786, 1077], 1⟩, ⟨![552, 564, 564, 900, 1020], 1⟩, ⟨![456, 468, 660, 900, 1116], 1⟩, ⟨![558, 558, 570, 900, 1014], 1⟩, ⟨![468, 468, 660, 900, 1104], 1⟩, ⟨![558, 558, 558, 900, 1026], 1⟩, ⟨![534, 582, 582, 786, 1116], 1⟩, ⟨![468, 468, 648, 900, 1116], 1⟩, ⟨![558, 558, 558, 810, 1116], 1⟩, ⟨![462, 462, 660, 900, 1116], 1⟩, ⟨![558, 558, 660, 786, 1038], 1⟩, ⟨![558, 558, 582, 786, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 8], ![0, 1, 7, 6, 5], ![0, 9, 2, 5, 4], ![0, 9, 2, 6, 5], ![0, 9, 10, 2, 4], ![0, 9, 10, 2, 6], ![0, 9, 10, 11, 6], ![0, 9, 10, 12, 11], ![0, 13, 7, 6, 8], ![0, 13, 7, 6, 5], ![0, 13, 9, 7, 5], ![0, 13, 9, 6, 5], ![0, 13, 9, 11, 6], ![0, 14, 1, 3, 4], ![0, 14, 1, 5, 4], ![0, 14, 1, 7, 5], ![0, 14, 9, 7, 5], ![0, 14, 15, 10, 12], ![0, 14, 9, 5, 4], ![0, 14, 9, 10, 4], ![0, 14, 9, 10, 12]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩, ⟨13, 0⟩], ⟨786, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩], ⟨786, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3144⟩⟩, [0, 1, 2, 3, 4, 11, 12], [5, 6, 7, 8, 9, 10, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 17⟩], ⟨0, 58164⟩⟩, [0, 1, 2, 3, 4], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [0, 1, 2, 3, 4], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 64⟩, ⟨0, 64⟩, ⟨195, 0⟩, ⟨208, 0⟩], ⟨225756, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨315, 0⟩, ⟨0, 331⟩, ⟨0, 16⟩, ⟨26, 0⟩], ⟨1572, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 315⟩, ⟨331, 0⟩, ⟨0, 26⟩, ⟨0, 26⟩], ⟨0, 29292⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨13, 0⟩], ⟨0, 9504⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 21⟩], ⟨0, 61308⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [5, 6, 14], [8, 9, 10, 15]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨21, 0⟩], ⟨61308, 0⟩⟩, [5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨21, 0⟩, ⟨26, 0⟩, ⟨0, 0⟩], ⟨52452, 0⟩⟩, [5, 6, 7, 8, 9, 10], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 35406⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨209, 0⟩, ⟨0, 2261⟩, ⟨0, 1786⟩, ⟨0, 896⟩], ⟨0, 2948004⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨59, 0⟩, ⟨0, 331⟩, ⟨0, 256⟩, ⟨0, 136⟩], ⟨0, 417024⟩⟩, [8], [10]⟩,
      ⟨⟨![⟨95, 0⟩, ⟨0, 399⟩, ⟨0, 304⟩, ⟨0, 168⟩], ⟨0, 490464⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 32⟩, ⟨0, 15⟩], ⟨0, 48480⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 31⟩, ⟨0, 32⟩, ⟨0, 15⟩], ⟨0, 48480⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨9504, 0⟩⟩, [11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 1⟩, ⟨0, 32⟩, ⟨0, 17⟩], ⟨0, 52128⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 42⟩, ⟨0, 0⟩], ⟨0, 27720⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [16], [18]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨0, 38⟩, ⟨0, 30⟩], ⟨0, 48660⟩⟩, [16, 17, 18], [19]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 49164⟩⟩, [16, 17, 18], [20]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 42⟩, ⟨0, 34⟩], ⟨0, 54444⟩⟩, [16, 17, 18], [21, 22, 23]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 32⟩], ⟨0, 37692⟩⟩, [19], [20]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 38⟩, ⟨0, 34⟩], ⟨0, 51804⟩⟩, [19], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨13, 0⟩, ⟨8, 0⟩, ⟨34, 0⟩], ⟨32004, 0⟩⟩, [20], [21, 22, 23]⟩,
      ⟨⟨![⟨247, 0⟩, ⟨0, 247⟩, ⟨0, 798⟩, ⟨0, 714⟩], ⟨0, 1087884⟩⟩, [21], [22]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 38⟩, ⟨0, 34⟩], ⟨0, 51804⟩⟩, [21], [23]⟩,
      ⟨⟨![⟨247, 0⟩, ⟨0, 247⟩, ⟨0, 152⟩, ⟨0, 136⟩], ⟨0, 207216⟩⟩, [22], [23]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 6, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [8, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [13, 13, 13, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [14, 15, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [16, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12], [17, 18, 2, 2, 19, 19, 19, 19, 19, 19, 19, 19], [18, 2, 2, 19, 19, 19, 19, 19, 19, 19, 19], [20, 20, 19, 19, 19, 19, 19, 19, 19, 19], [10, 19, 19, 19, 19, 19, 19, 19, 19], [19, 19, 19, 19, 19, 19, 19, 19], [21, 22, 23, 24, 25, 25, 25], [26, 23, 24, 25, 25, 25], [23, 24, 25, 25, 25], [27, 28, 28, 28], [29, 29, 29], [30, 31], [32], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0045 w150MassD5Chunk0045_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0046 w150MassD5Chunk0046_checked ⟨12, by decide⟩],
    14134775254479536951368254117147488979585454467300769684504847977814163456⟩]

theorem w150D5Packet0066_fast : w150D5Packet0066.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0066_checked : w150D5Packet0066.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0066_fast

theorem w150D5Packet0066_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0066) 96745881600000000 7505332992 = true := by decide +kernel


end Goldbach.DS7.Finite
