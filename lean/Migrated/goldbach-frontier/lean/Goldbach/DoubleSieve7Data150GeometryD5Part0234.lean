import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part028
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0234 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7132, 9980, 10918, 12816, 13154], 15⟩, [⟨![456, 672, 676, 898, 898], 1⟩, ⟨![582, 660, 786, 786, 786], 1⟩, ⟨![570, 672, 786, 786, 786], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![460, 672, 676, 896, 896], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![456, 672, 786, 843, 843], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 4, 8, 7], ![0, 1, 4, 5, 8], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6], ![0, 9, 10, 3, 6], ![0, 9, 11, 2, 3], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 12, 8, 7], ![0, 9, 12, 6, 7], ![0, 9, 12, 10, 6], ![0, 9, 12, 13, 10], ![0, 12, 3, 6, 7], ![0, 12, 3, 4, 7], ![0, 12, 10, 3, 6], ![0, 12, 14, 3, 4], ![0, 12, 14, 10, 3], ![0, 12, 14, 13, 10]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 57⟩, ⟨0, 0⟩], ⟨23508, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 15024⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 41016⟩⟩, [0, 1, 6, 7, 8, 9], [4, 5, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨56, 0⟩, ⟨55, 0⟩], ⟨87246, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨8772, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1128⟩⟩, [0, 1, 2, 3, 4, 5], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨1155, 0⟩, ⟨0, 6384⟩, ⟨0, 6270⟩], ⟨0, 9119724⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 1155⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 1175304⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1155⟩, ⟨0, 1155⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 1651824⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1155, 0⟩, ⟨224, 0⟩, ⟨220, 0⟩], ⟨1125144, 0⟩⟩, [6, 7], [9]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 56⟩, ⟨0, 55⟩], ⟨0, 149286⟩⟩, [6, 7, 8, 9], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1155, 0⟩, ⟨224, 0⟩, ⟨220, 0⟩], ⟨1225464, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨159, 0⟩, ⟨330, 0⟩], ⟨552984, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨141, 0⟩, ⟨330, 0⟩], ⟨354696, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨0, 61⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 88608⟩⟩, [10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 15540⟩⟩, [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 275⟩, ⟨0, 177⟩, ⟨0, 330⟩], ⟨0, 751272⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 3465⟩, ⟨0, 2420⟩, ⟨0, 558⟩, ⟨0, 660⟩], ⟨0, 4176168⟩⟩, [13], [14]⟩,
      ⟨⟨![⟨0, 177⟩, ⟨0, 122⟩, ⟨0, 24⟩, ⟨0, 24⟩], ⟨0, 200472⟩⟩, [13], [15]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 110⟩, ⟨0, 12⟩, ⟨0, 0⟩], ⟨0, 157272⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 330⟩, ⟨0, 275⟩, ⟨0, 336⟩, ⟨0, 330⟩], ⟨0, 858756⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨110, 0⟩], ⟨236532, 0⟩⟩, [16, 17, 19], [18, 20]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [16, 17], [19, 20, 21]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 220⟩, ⟨0, 224⟩, ⟨0, 220⟩], ⟨0, 622224⟩⟩, [18], [19, 20, 21]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4276, 0⟩⟩, [19], [21]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩, ⟨110, 0⟩], ⟨232476, 0⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 10, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [9, 10, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [12, 2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [2, 2, 2, 2, 2, 2, 11, 11, 11, 11, 11, 11], [13, 14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [14, 15, 15, 15, 16, 16, 16, 16, 16, 16], [17, 17, 17, 16, 16, 16, 16, 16, 16], [18, 19, 16, 16, 16, 16, 16, 16], [20, 16, 16, 16, 16, 16, 16], [16, 16, 16, 16, 16, 16], [21, 22, 23, 23, 23], [22, 23, 23, 23], [24, 24, 24], [22, 25], [26], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0166 w150MassD5Chunk0166_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨12, by decide⟩],
    14134775043854942629325843794620706685612025379488070140442385097401827328⟩,
  ⟨⟨⟨![5854, 7964, 8450, 10076, 10856], 12⟩, [⟨![578, 660, 676, 786, 900], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 3], ![0, 5, 6, 1, 3], ![0, 5, 6, 7, 3], ![0, 5, 8, 2, 3], ![0, 5, 8, 9, 2], ![0, 5, 8, 7, 3], ![0, 10, 2, 3, 4], ![0, 10, 8, 2, 3], ![0, 10, 8, 9, 2], ![0, 10, 8, 7, 3], ![0, 10, 9, 2, 4], ![0, 10, 9, 11, 4]], [
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 34932⟩⟩, [0, 7], [1, 2, 3, 4, 5, 6, 8, 9, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨112, 0⟩, ⟨57, 0⟩], ⟨188604, 0⟩⟩, [0, 1], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 19⟩], ⟨0, 47472⟩⟩, [1, 4, 8], [2, 3, 6, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨120972, 0⟩⟩, [1, 2, 3, 4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 4⟩], ⟨31332, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩, ⟨61, 0⟩], ⟨157272, 0⟩⟩, [2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨150072, 0⟩⟩, [4, 7, 8], [5, 9, 11, 12]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 61⟩], ⟨0, 153216⟩⟩, [5, 9], [6, 10]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨116916, 0⟩⟩, [8, 9, 10], [11, 12]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨165, 0⟩, ⟨171, 0⟩], ⟨413916, 0⟩⟩, [11], [12]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 3, 3, 3, 3, 3, 3], [4, 5, 5, 5, 3, 3, 3, 3, 3, 3], [5, 5, 5, 3, 3, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3, 3, 3], [7, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 0, 0, 6, 6], [6, 2, 8, 8], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨25, by decide⟩],
    14134775043854942629325843794620358236468298338501502534310288853148106752⟩]

theorem w150D5Packet0234_fast : w150D5Packet0234.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0234_checked : w150D5Packet0234.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0234_fast

theorem w150D5Packet0234_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0234) 96745881600000000 1229641728 = true := by decide +kernel

def w150D5Packet0235 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2296, 3308, 3388, 4464, 4544], 5⟩, [⟨![456, 660, 676, 896, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨26, by decide⟩],
    14134775043854942629325843794620358236468298348405022848593331052307546112⟩,
  ⟨⟨⟨![5512, 7960, 8568, 10328, 10832], 12⟩, [⟨![456, 660, 786, 798, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![456, 672, 676, 896, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![468, 660, 786, 786, 900], 1⟩, ⟨![456, 672, 786, 786, 900], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 5, 4, 6], ![0, 7, 1, 2, 5], ![0, 7, 1, 5, 6], ![0, 7, 8, 1, 6], ![0, 9, 5, 4, 6], ![0, 9, 7, 5, 6], ![0, 9, 7, 8, 6], ![0, 9, 10, 5, 4], ![0, 9, 10, 7, 5], ![0, 9, 10, 11, 4]], [
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 27276⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨4, 0⟩, ⟨0, 30⟩, ⟨0, 34⟩], ⟨0, 38496⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨64524, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 23124⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨0, 98⟩, ⟨0, 110⟩], ⟨0, 139728⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨157272, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 82404⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨55, 0⟩], ⟨146928, 0⟩⟩, [6, 9], [7, 8, 10]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 31788⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨110, 0⟩, ⟨159, 0⟩, ⟨165, 0⟩], ⟨404484, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 107484⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 17⟩], ⟨0, 44328⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 49⟩, ⟨0, 55⟩], ⟨0, 143784⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8], [9, 10, 10, 10], [10, 10, 10], [7, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨38, by decide⟩],
    14134775043854942629325843794620358236468298338501483644844374966753296384⟩,
  ⟨⟨⟨![3664, 5296, 5424, 7176, 7240], 8⟩, [⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![456, 668, 676, 896, 904], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 896, 904], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 668, 676, 900, 900], 1⟩, ⟨![456, 660, 684, 900, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4488, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3828, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0167 w150MassD5Chunk0167_checked ⟨42, by decide⟩],
    14134775043854942629325843794620358236468298348405003959127417165912735744⟩]

theorem w150D5Packet0235_fast : w150D5Packet0235.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0235_checked : w150D5Packet0235.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0235_fast

theorem w150D5Packet0235_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0235) 96745881600000000 18247680 = true := by decide +kernel


end Goldbach.DS7.Finite
