import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0252 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5548, 6210, 6352, 6784, 7506], 9⟩, [⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 2, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨0, 0⟩], ⟨36300, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 105252⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩, ⟨8, 0⟩], ⟨42588, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨8, by decide⟩],
    14134774885886505126490087131769862454553068160102693831749225080973950976⟩,
  ⟨⟨⟨![4684, 5526, 5770, 5896, 6924], 8⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 2, 7]], [
      ⟨⟨![⟨47, 0⟩, ⟨102, 0⟩, ⟨0, 0⟩, ⟨102, 0⟩], ⟨170556, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨102, 0⟩, ⟨0, 47⟩, ⟨55, 0⟩], ⟨75240, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨55, 0⟩], ⟨6288, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨12, by decide⟩],
    14134774885886505126490087131769862454553068160102769389612946597250859008⟩,
  ⟨⟨⟨![7824, 9711, 10049, 10358, 12458], 14⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 748, 748, 748, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 2, 3, 7, 4], ![0, 2, 3, 7, 8], ![0, 2, 7, 8, 9], ![0, 10, 7, 8, 9], ![0, 10, 11, 8, 9], ![0, 10, 11, 12, 9], ![0, 13, 5, 3, 4], ![0, 13, 5, 6, 3], ![0, 13, 3, 7, 4], ![0, 13, 3, 7, 8], ![0, 13, 10, 5, 4], ![0, 13, 10, 7, 4], ![0, 13, 10, 7, 8], ![0, 13, 10, 11, 8]], [
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 9, 10], [3, 4, 5, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 79512⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 54⟩], ⟨0, 42444⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨2, 0⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 109968⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨1824, 0⟩⟩, [3, 11], [4, 12]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 102⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 67128⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 102768⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 27⟩, ⟨1, 0⟩, ⟨0, 28⟩, ⟨0, 27⟩], ⟨0, 54756⟩⟩, [3, 4, 5], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 51384⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 51⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 85860⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩], ⟨0, 25080⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 108⟩], ⟨0, 123420⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 34⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 67632⟩⟩, [9, 10], [15, 16]⟩,
      ⟨⟨![⟨0, 54⟩, ⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 54⟩], ⟨0, 148044⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨0, 34⟩, ⟨0, 17⟩, ⟨0, 51⟩], ⟨0, 90888⟩⟩, [11, 12], [15, 16]⟩,
      ⟨⟨![⟨441, 0⟩, ⟨440, 0⟩, ⟨457, 0⟩, ⟨423, 0⟩], ⟨1188456, 0⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [13, 14], [15, 16]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 45444⟩⟩, [15], [16]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8], [9, 9, 10, 10, 10, 10, 10, 10, 10, 10], [11, 10, 10, 10, 10, 10, 10, 10, 10], [10, 10, 10, 10, 10, 10, 10, 10], [12, 1, 1, 13, 13, 14, 14], [1, 1, 13, 13, 14, 14], [5, 15, 15, 16, 16], [15, 15, 16, 16], [17, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0181 w150MassD5Chunk0181_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨11, by decide⟩],
    14134774885886505126490087131769862454553068160102769684759725876696842240⟩]

theorem w150D5Packet0252_fast : w150D5Packet0252.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0252_checked : w150D5Packet0252.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0252_fast

theorem w150D5Packet0252_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0252) 96745881600000000 10356678720 = true := by decide +kernel

def w150D5Packet0253 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7400, 9708, 10124, 10496, 12672], 14⟩, [⟨![456, 676, 784, 784, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 744, 744, 744, 912], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩, ⟨![456, 748, 748, 748, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 2, 4], ![0, 7, 8, 9, 4], ![0, 10, 11, 12, 7], ![0, 13, 5, 3, 4], ![0, 13, 5, 6, 4], ![0, 13, 7, 3, 4], ![0, 13, 7, 9, 4], ![0, 13, 10, 5, 3], ![0, 13, 10, 7, 3], ![0, 13, 10, 11, 7]], [
      ⟨⟨![⟨53, 0⟩, ⟨59, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨137748, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 7⟩], ⟨0, 7404⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 79512⟩⟩, [0, 1, 2], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 54⟩], ⟨0, 42444⟩⟩, [0, 1, 2], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨59, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨135012, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 119⟩], ⟨0, 150948⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨46356, 0⟩⟩, [3, 4, 5, 9, 10], [6, 13]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨10, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩], ⟨24192, 0⟩⟩, [3, 4, 5], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨63, 0⟩, ⟨47, 0⟩, ⟨0, 47⟩], ⟨42588, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [6], [7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨893, 0⟩, ⟨1113, 0⟩, ⟨901, 0⟩, ⟨1325, 0⟩], ⟨2904780, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 21⟩, ⟨0, 17⟩, ⟨0, 25⟩], ⟨0, 55788⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩, ⟨0, 108⟩], ⟨0, 123420⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 34⟩, ⟨34, 0⟩, ⟨0, 102⟩], ⟨0, 67632⟩⟩, [7, 8], [13]⟩,
      ⟨⟨![⟨0, 378⟩, ⟨0, 357⟩, ⟨0, 289⟩, ⟨0, 425⟩], ⟨0, 973476⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨16, 0⟩, ⟨18, 0⟩], ⟨46356, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 148⟩, ⟨0, 131⟩, ⟨0, 165⟩], ⟨0, 399144⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨17, 0⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨46356, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3], [5, 5, 6, 7, 7, 7, 7, 7, 7, 7], [8, 6, 7, 7, 7, 7, 7, 7, 7], [6, 7, 7, 7, 7, 7, 7, 7], [9, 9, 9, 9, 9, 9, 9], [10, 11, 11, 12, 12, 13], [11, 11, 12, 12, 13], [14, 15, 15, 6], [15, 15, 6], [16, 17], [17], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0182 w150MassD5Chunk0182_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨8, by decide⟩],
    14134774885886505126490087131769514005409341119116183189161715746048311296⟩,
  ⟨⟨⟨![5416, 7585, 7832, 8233, 10534], 11⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 710, 710, 710, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 778, 778, 912], 1⟩, ⟨![456, 744, 744, 744, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 5, 9, 10, 8], ![0, 5, 9, 6, 8], ![0, 5, 2, 3, 4], ![0, 5, 9, 3, 4], ![0, 5, 9, 10, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2594, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨51, 0⟩], ⟨142230, 0⟩⟩, [0], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 105252⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 8⟩, ⟨0, 102⟩], ⟨0, 147840⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨105252, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨110, 0⟩, ⟨118, 0⟩, ⟨102, 0⟩], ⟨259380, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨220, 0⟩, ⟨8, 0⟩, ⟨102, 0⟩], ⟨259380, 0⟩⟩, [5], [6]⟩]⟩,
    [[0, 0, 0, 1, 1, 1], [2, 2, 3, 3, 3], [4, 3, 3, 3], [3, 3, 3], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0183 w150MassD5Chunk0183_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨0, by decide⟩],
    14134774885886505126490087131769339780837477598622889941362710680724045824⟩,
  ⟨⟨⟨![2382, 3414, 3465, 3567, 5172], 5⟩, [⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![456, 676, 676, 778, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![456, 676, 727, 727, 1014], 1⟩, ⟨![456, 710, 710, 710, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨1, by decide⟩],
    14134774885886505126490087131769252668551545838376243317463208148061913088⟩]

theorem w150D5Packet0253_fast : w150D5Packet0253.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0253_checked : w150D5Packet0253.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0253_fast

theorem w150D5Packet0253_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0253) 96745881600000000 7192074048 = true := by decide +kernel


end Goldbach.DS7.Finite
