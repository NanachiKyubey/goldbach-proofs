import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0236 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5798, 8008, 8438, 10056, 10900], 12⟩, [⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4], ![0, 5, 8, 7, 4], ![0, 5, 8, 2, 4], ![0, 5, 8, 9, 7], ![0, 10, 1, 2, 4], ![0, 10, 11, 9, 7], ![0, 10, 8, 7, 4], ![0, 10, 8, 2, 4], ![0, 10, 8, 9, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨53724, 0⟩⟩, [0], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨20112, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨44412, 0⟩⟩, [1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 49⟩], ⟨0, 103428⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨64524, 0⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [4, 9], [5, 10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨39696, 0⟩⟩, [4, 9], [6, 11]⟩,
      ⟨⟨![⟨57, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨62952, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨52152, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5400, 0⟩⟩, [7], [9, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩], ⟨108144, 0⟩⟩, [8], [9, 10, 11]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4, 5, 5, 5, 5, 5], [3, 4, 4, 4, 5, 5, 5, 5, 5], [6, 6, 6, 5, 5, 5, 5, 5], [7, 8, 5, 5, 5, 5, 5], [9, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5], [10, 11, 11, 11], [12, 12, 12], [7, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨7, by decide⟩],
    14134775043854942629325843794620358236468298338501502829457068132594089984⟩,
  ⟨⟨⟨![2288, 3316, 3388, 4456, 4552], 5⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨8, by decide⟩],
    14134775043854942629325843794620358236468298348405023143740110331753529344⟩,
  ⟨⟨⟨![5696, 7984, 8336, 9836, 11348], 12⟩, [⟨![456, 672, 676, 786, 1010], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 774, 786, 912], 1⟩, ⟨![456, 672, 676, 884, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 7, 5, 4, 6], ![0, 7, 8, 9, 10], ![0, 7, 11, 4, 6], ![0, 7, 11, 9, 6], ![0, 7, 11, 9, 10], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 11, 3, 4]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨0, 20112⟩⟩, [0, 8], [1, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 54588⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨93576, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [8, 9, 10]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨935, 0⟩, ⟨102, 0⟩, ⟨4, 0⟩], ⟨746928, 0⟩⟩, [3, 5], [4, 7]⟩,
      ⟨⟨![⟨2805, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩, ⟨110, 0⟩], ⟨3457356, 0⟩⟩, [3], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 48468⟩⟩, [3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 41016⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨306, 0⟩, ⟨2805, 0⟩, ⟨306, 0⟩, ⟨110, 0⟩], ⟨2317812, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨43752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨157272, 0⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 5, 6, 6, 6], [7, 7, 7, 6, 6, 6], [8, 4, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [0, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨19, by decide⟩],
    14134775043854942629325843794620184011896434818008209581658063067269824512⟩]

theorem w150D5Packet0236_fast : w150D5Packet0236.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0236_checked : w150D5Packet0236.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0236_fast

theorem w150D5Packet0236_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0236) 96745881600000000 1528200192 = true := by decide +kernel

def w150D5Packet0237 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5296, 5424, 6712, 7704], 8⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 3], ![0, 1, 5, 6, 3], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 44412⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 102144⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 78888⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨23, by decide⟩],
    14134775043854942629325843794620184011896434827911729895941105266429263872⟩,
  ⟨⟨⟨![2288, 3308, 3388, 3938, 5078], 5⟩, [⟨![456, 660, 676, 786, 1022], 1⟩, ⟨![456, 668, 676, 786, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨24, by decide⟩],
    14134775043854942629325843794620096899610503067665083272041602733767131136⟩,
  ⟨⟨⟨![2288, 3308, 3388, 4504, 4512], 5⟩, [⟨![456, 660, 676, 904, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨25, by decide⟩],
    14134775043854942629325832102607259589244952718926342228863259918452391936⟩,
  ⟨⟨⟨![4812, 6648, 7946, 8078, 8516], 10⟩, [⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 672, 824, 824, 824], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 1], ![0, 8, 1, 3, 4], ![0, 8, 9, 1, 4], ![0, 8, 9, 7, 1], ![0, 8, 6, 7, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨6732, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 5⟩, ⟨7, 0⟩], ⟨9468, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 6276⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨0, 15⟩, ⟨21, 0⟩], ⟨19740, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨19740, 0⟩⟩, [2], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨19740, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨21, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨19740, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 4], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨31, by decide⟩],
    14134775043854941844688126871285611206138347478529768127647954539397513216⟩,
  ⟨⟨⟨![2292, 3312, 3936, 3948, 4512], 5⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨32, by decide⟩],
    14134775043854941844688126871285262756994620437543181632049944408748982272⟩]

theorem w150D5Packet0237_fast : w150D5Packet0237.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0237_checked : w150D5Packet0237.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0237_fast

theorem w150D5Packet0237_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0237) 96745881600000000 337766400 = true := by decide +kernel


end Goldbach.DS7.Finite
