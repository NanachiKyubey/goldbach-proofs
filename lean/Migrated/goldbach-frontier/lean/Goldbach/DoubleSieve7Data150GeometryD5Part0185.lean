import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part023
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0185 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2382, 3096, 3624, 4032, 4866], 5⟩, [⟨![456, 660, 786, 786, 912], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨6, by decide⟩],
    14134775254479525966440217190456239379239895604227667796570550824056389632⟩,
  ⟨⟨⟨![3852, 4872, 5542, 6626, 7908], 8⟩, [⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 558, 786, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 558, 676, 896, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 83688⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 94032⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 95856⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨10, by decide⟩],
    14134775254479525966440217190456239379239895614131188110853593023215828992⟩,
  ⟨⟨⟨![5919, 6617, 7680, 9058, 10326], 11⟩, [⟨![613, 613, 676, 786, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![558, 558, 786, 786, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 660, 676, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 5, 6], ![0, 7, 1, 3, 4], ![0, 7, 8, 1, 4], ![0, 9, 1, 5, 4], ![0, 9, 1, 5, 6], ![0, 9, 8, 1, 4], ![0, 9, 10, 1, 6]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0, 1, 5], [2, 6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42084, 0⟩⟩, [0, 1, 2, 5, 6], [3, 4, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 122256⟩⟩, [0, 1, 2], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨47, 0⟩, ⟨0, 110⟩, ⟨0, 110⟩], ⟨0, 170628⟩⟩, [3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 102⟩], ⟨0, 122256⟩⟩, [5, 6], [8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 85314⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 3, 3, 3, 3], [1, 2, 2, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3], [4, 5, 5, 5, 5], [5, 5, 5, 5], [1, 2, 6], [2, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0135 w150MassD5Chunk0135_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨2, by decide⟩],
    14134775254479525966440217190456239379237299455798400087609506296445796352⟩,
  ⟨⟨⟨![4732, 5336, 6108, 7714, 8510], 9⟩, [⟨![558, 558, 676, 896, 912], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![558, 558, 684, 888, 912], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 2, 3, 6], ![0, 7, 1, 3, 4], ![0, 7, 1, 3, 6], ![0, 7, 8, 1, 6]], [
      ⟨⟨![⟨6, 0⟩, ⟨2, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨45228, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 45228⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [1, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨8, by decide⟩],
    14134775254479525966440217190456239379237299465701920401892548495605235712⟩]

theorem w150D5Packet0185_fast : w150D5Packet0185.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0185_checked : w150D5Packet0185.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0185_fast

theorem w150D5Packet0185_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0185) 96745881600000000 13773270720 = true := by decide +kernel

def w150D5Packet0186 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5106, 6212, 6894, 8068, 9720], 10⟩, [⟨![566, 660, 676, 786, 912], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![456, 660, 786, 786, 912], 1⟩, ⟨![566, 566, 676, 786, 1006], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 4], ![0, 8, 5, 3, 6], ![0, 9, 2, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨40260, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨51, 0⟩, ⟨98, 0⟩], ⟨114144, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨55, 0⟩, ⟨0, 0⟩], ⟨42084, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 18828⟩⟩, [0, 1, 2, 3], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨4, 0⟩], ⟨0, 33972⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 37116⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 8⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 59088⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 3], [4, 4, 2, 3], [5, 2, 3], [2, 3], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨14, by decide⟩],
    14134775254479525966440217190456239379237299455798400382756285575891779584⟩,
  ⟨⟨⟨![4988, 6204, 6784, 8194, 9830], 10⟩, [⟨![456, 660, 676, 794, 1014], 1⟩, ⟨![464, 660, 676, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩, ⟨![456, 660, 684, 786, 1014], 1⟩, ⟨![456, 660, 684, 888, 912], 1⟩, ⟨![464, 660, 676, 888, 912], 1⟩, ⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 6], ![0, 1, 3, 7, 6], ![0, 1, 3, 7, 4], ![0, 8, 2, 3, 4], ![0, 9, 3, 7, 6], ![0, 9, 3, 7, 4], ![0, 9, 8, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨8, 0⟩, ⟨55, 0⟩, ⟨4, 0⟩], ⟨47460, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨102, 0⟩, ⟨149, 0⟩, ⟨98, 0⟩], ⟨290544, 0⟩⟩, [0], [2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 99912⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 51⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 83688⟩⟩, [0, 1, 2, 3], [5, 6, 7]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨4, 0⟩], ⟨0, 26772⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 37116⟩⟩, [2, 5], [3, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 91800⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 1, 1, 2, 3, 3, 3], [4, 4, 2, 3, 3, 3], [5, 2, 3, 3, 3], [2, 3, 3, 3], [6, 6, 6], [5, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨22, by decide⟩],
    14134775254479525966440217190456239379237299465701920697039327775051218944⟩,
  ⟨⟨⟨![2806, 2814, 3388, 3934, 5058], 5⟩, [⟨![566, 566, 676, 786, 1006], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨23, by decide⟩],
    14134775254479525966440217190456239379237299455798400401185015251091849216⟩,
  ⟨⟨⟨![2798, 2806, 3388, 3942, 5066], 5⟩, [⟨![558, 558, 676, 794, 1014], 1⟩, ⟨![562, 562, 676, 786, 1014], 1⟩, ⟨![558, 558, 684, 786, 1014], 1⟩, ⟨![558, 566, 676, 786, 1014], 1⟩, ⟨![562, 562, 676, 790, 1010], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0136 w150MassD5Chunk0136_checked ⟨24, by decide⟩],
    14134775254479525966440217190456239379237299465701920715468057450251288576⟩]

theorem w150D5Packet0186_fast : w150D5Packet0186.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0186_checked : w150D5Packet0186.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0186_fast

theorem w150D5Packet0186_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0186) 96745881600000000 3508679040 = true := by decide +kernel


end Goldbach.DS7.Finite
