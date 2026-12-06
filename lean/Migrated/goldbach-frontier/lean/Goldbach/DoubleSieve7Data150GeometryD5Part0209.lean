import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0209 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2304, 3312, 3336, 4512, 4536], 5⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨39, by decide⟩],
    14134775043854947337152133642617832466087020124676173195095757152873086976⟩,
  ⟨⟨⟨![2292, 3312, 3348, 4518, 4530], 5⟩, [⟨![456, 660, 672, 906, 906], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨40, by decide⟩],
    14134775043854947337152133642617832466087020124676154305629843266478276608⟩,
  ⟨⟨⟨![2292, 3318, 3330, 4512, 4548], 5⟩, [⟨![456, 666, 666, 900, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨41, by decide⟩],
    14134775043854947337152133642617832466087020124676173490242536432319070208⟩,
  ⟨⟨⟨![2292, 3306, 3318, 4512, 4572], 5⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 666, 666, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨42, by decide⟩],
    14134775043854947337152133642617658241515156604182880242443531366994804736⟩,
  ⟨⟨⟨![7392, 7992, 8080, 8096, 11640], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨49, 0⟩, ⟨6, 0⟩, ⟨141, 0⟩], ⟨135672, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 41⟩, ⟨47, 0⟩], ⟨6696, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨0, 123⟩, ⟨0, 0⟩], ⟨0, 106248⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨30216, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩], ⟨1320, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨54, by decide⟩],
    14134775043854944198601347793368966854183864396796784007260597343240585216⟩]

theorem w150D5Packet0209_fast : w150D5Packet0209.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0209_checked : w150D5Packet0209.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0209_fast

theorem w150D5Packet0209_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0209) 96745881600000000 6110208 = true := by decide +kernel

def w150D5Packet0210 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6252, 7992, 8080, 8096, 12780], 12⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![574, 660, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 40524⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 7, 7, 6, 6, 6], [7, 7, 6, 6, 6], [8, 6, 6, 6], [6, 6, 6], [1, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨10, by decide⟩],
    14134775043854944198601347793368879741897932636550137383361094810578452480⟩,
  ⟨⟨⟨![6044, 8660, 8756, 8772, 14568], 13⟩, [⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![472, 660, 676, 676, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 7, 1, 2, 3], ![0, 7, 1, 3, 6], ![0, 7, 8, 3, 6], ![0, 7, 8, 9, 6], ![0, 7, 10, 1, 6], ![0, 7, 10, 9, 6], ![0, 8, 3, 4, 6], ![0, 8, 11, 4, 6], ![0, 8, 11, 9, 6], ![0, 7, 11, 10, 9], ![0, 7, 11, 12, 10], ![0, 7, 8, 11, 9]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4284, 0⟩⟩, [0, 1, 2], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3156, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1356, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3156, 0⟩⟩, [3, 4, 5, 6, 7, 8], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨672, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨8124, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨9, 0⟩], ⟨10824, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8112, 0⟩⟩, [9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨9, 0⟩], ⟨8112, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩], ⟨10140, 0⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 10140⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 9, 9, 9], [7, 10, 10, 8, 8, 8, 9, 9, 9], [10, 10, 8, 8, 8, 9, 9, 9], [11, 8, 8, 8, 9, 9, 9], [8, 8, 8, 9, 9, 9], [12, 12, 13, 13, 13], [14, 13, 13, 13], [13, 13, 13], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨25, by decide⟩],
    14134775043854944198601347793368836185754966756426814070834882791943962624⟩]

theorem w150D5Packet0210_fast : w150D5Packet0210.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0210_checked : w150D5Packet0210.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0210_fast

theorem w150D5Packet0210_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0210) 96745881600000000 6150144 = true := by decide +kernel

def w150D5Packet0211 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3688, 5320, 5384, 5400, 9008], 8⟩, [⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 3], ![0, 5, 6, 2, 3], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨4260, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 888⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨1140, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨29, by decide⟩],
    14134775043854944198601347793368836185754966766330334385117924991103401984⟩,
  ⟨⟨⟨![3680, 5312, 5392, 5400, 9016], 8⟩, [⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 676, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 668, 676, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2460, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4488⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨33, by decide⟩],
    14134775043854944198601347793368836185754966766330485500845374620726984704⟩,
  ⟨⟨⟨![4128, 5964, 6060, 6072, 10176], 9⟩, [⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 664, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 216⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 444⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 1116⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0150 w150MassD5Chunk0150_checked ⟨39, by decide⟩],
    14134775043854944198601347793368814407683483826268823844870498987561451520⟩]

theorem w150D5Packet0211_fast : w150D5Packet0211.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0211_checked : w150D5Packet0211.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0211_fast

theorem w150D5Packet0211_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0211) 96745881600000000 264192 = true := by decide +kernel


end Goldbach.DS7.Finite
