import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0001 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3834, 3888, 3915, 3933, 6030], 6⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![1293, 1293, 1293, 1293, 2028], 2⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![642, 642, 642, 660, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨0, by decide⟩],
    14134775254479536951368604877540535508569158953574480488231760486962561024⟩,
  ⟨⟨⟨![5489, 5699, 5804, 5874, 9534], 9⟩, [⟨![1293, 1293, 1293, 1293, 2028], 2⟩, ⟨![621, 621, 621, 621, 1116], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![608, 608, 608, 660, 1116], 1⟩, ⟨![606, 660, 660, 660, 1014], 1⟩, ⟨![633, 633, 660, 660, 1014], 1⟩, ⟨![642, 642, 642, 660, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨77, 0⟩], ⟨67236, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨0, 8⟩, ⟨9, 0⟩, ⟨77, 0⟩], ⟨67236, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨0, 25⟩, ⟨77, 0⟩], ⟨67236, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨4, by decide⟩],
    14134775254479536951368604877540448396283227193327833864332257954300428288⟩,
  ⟨⟨⟨![4605, 4929, 5091, 5199, 8976], 8⟩, [⟨![621, 621, 621, 621, 1116], 1⟩, ⟨![618, 618, 618, 618, 1128], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![604, 604, 604, 660, 1128], 1⟩, ⟨![504, 660, 660, 660, 1116], 1⟩, ⟨![582, 582, 660, 660, 1116], 1⟩, ⟨![608, 608, 608, 660, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨34776, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨34776, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨11, 0⟩, ⟨17, 0⟩], ⟨34776, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨8, by decide⟩],
    14134775254479536951368604877540404840140261313204510551806045935665938432⟩,
  ⟨⟨⟨![2298, 3216, 3252, 3270, 5964], 5⟩, [⟨![456, 648, 648, 648, 1200], 1⟩, ⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨9, by decide⟩],
    14134775254479536951368604877540383062071384672835332660697059296188301312⟩,
  ⟨⟨⟨![2334, 3192, 3228, 3282, 5964], 5⟩, [⟨![492, 624, 624, 660, 1200], 1⟩, ⟨![456, 642, 642, 660, 1200], 1⟩, ⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨10, by decide⟩],
    14134775254479536951368604877540383062071384672680590155786386761825910784⟩]

theorem w150D5Packet0001_fast : w150D5Packet0001.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0001_checked : w150D5Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0001_fast

theorem w150D5Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0001) 96745881600000000 810031104 = true := by decide +kernel

def w150D5Packet0002 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4206, 4650, 5172, 5244, 9528], 8⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![558, 558, 660, 660, 1164], 1⟩, ⟨![558, 558, 642, 642, 1200], 1⟩, ⟨![558, 558, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨10980, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9240⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨14, by decide⟩],
    14134775254479536951368604877540383062071374531475787739655927379448037376⟩,
  ⟨⟨⟨![3870, 4986, 5172, 5244, 9528], 8⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![480, 636, 660, 660, 1164], 1⟩, ⟨![516, 600, 642, 642, 1200], 1⟩, ⟨![516, 600, 624, 660, 1200], 1⟩, ⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![474, 642, 642, 642, 1200], 1⟩, ⟨![492, 624, 624, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 3168⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 7968⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨0, 3348⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨18, by decide⟩],
    14134775254479536951368604877540383062071374531475788329951174788200267776⟩,
  ⟨⟨⟨![4540, 4888, 5062, 5178, 9132], 8⟩, [⟨![618, 618, 618, 618, 1128], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![600, 600, 600, 660, 1140], 1⟩, ⟨![492, 660, 660, 660, 1128], 1⟩, ⟨![576, 576, 660, 660, 1128], 1⟩, ⟨![604, 604, 604, 660, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨9, 0⟩], ⟨18540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨14, 0⟩, ⟨18, 0⟩], ⟨37080, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩], ⟨12360, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨22, by decide⟩],
    14134775254479536951368604877540383062068778373142848895831170302500405248⟩,
  ⟨⟨⟨![3940, 4180, 4300, 4560, 8220], 7⟩, [⟨![580, 580, 580, 660, 1200], 1⟩, ⟨![600, 600, 600, 600, 1200], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![570, 570, 660, 660, 1140], 1⟩, ⟨![600, 600, 600, 660, 1140], 1⟩, ⟨![540, 600, 600, 660, 1200], 1⟩, ⟨![570, 570, 600, 660, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 3], ![0, 5, 6, 1, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 7200⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 7200⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0001 w150MassD5Chunk0001_checked ⟨25, by decide⟩],
    14134775254479536951368604877540383062068778383046369210114212501659844608⟩]

theorem w150D5Packet0002_fast : w150D5Packet0002.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0002_checked : w150D5Packet0002.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0002_fast

theorem w150D5Packet0002_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0002) 96745881600000000 1465122816 = true := by decide +kernel


end Goldbach.DS7.Finite
