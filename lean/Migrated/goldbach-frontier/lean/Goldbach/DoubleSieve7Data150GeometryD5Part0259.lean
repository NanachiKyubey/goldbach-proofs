import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0259 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6012, 6072, 6252, 8088], 9⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 2], ![0, 7, 1, 3, 4], ![0, 7, 1, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8100⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6072⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨14, by decide⟩],
    7067386784741406880268111022345420875696136852859540683539049789555474432⟩,
  ⟨⟨⟨![5304, 5328, 5392, 5552, 7224], 8⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 12⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨18, by decide⟩],
    7067386784741406880268111022345072426552409811872954187941039658906943488⟩,
  ⟨⟨⟨![5304, 5352, 5392, 5504, 7248], 8⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨4044, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2016, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨22, by decide⟩],
    7067386784741406880268111022345072426552409811872954483087818938352926720⟩]

theorem w150D5Packet0259_fast : w150D5Packet0259.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0259_checked : w150D5Packet0259.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0259_fast

theorem w150D5Packet0259_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0259) 96745881600000000 1658880 = true := by decide +kernel

def w150D5Packet0260 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7998, 8034, 8088, 8172, 10908], 12⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 11, 5, 3], ![0, 10, 11, 8, 3], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2028, 0⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5388⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1344⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5388⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨34, by decide⟩],
    7067386784741406880268111022345072426552409811872954501516548613552996352⟩,
  ⟨⟨⟨![7950, 8010, 8088, 8160, 10992], 12⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 7, 6], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 5376⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 15468⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 3⟩], ⟨0, 16128⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [7, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [8, 9, 10, 10, 10], [9, 10, 10, 10], [10, 10, 10], [0, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨46, by decide⟩],
    7067386784741406880268111022344898201980546291379661253717543548228730880⟩]

theorem w150D5Packet0260_fast : w150D5Packet0260.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0260_checked : w150D5Packet0260.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0260_fast

theorem w150D5Packet0260_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0260) 96745881600000000 1658880 = true := by decide +kernel

def w150D5Packet0261 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7968, 8016, 8088, 9498, 9630], 12⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 660, 676, 802, 802], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩], ⟨16176, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨18, 0⟩, ⟨6, 0⟩], ⟨24240, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩], ⟨8976, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨58, by decide⟩],
    7067386784741406880268087638319223581249445593902141665147013778357878784⟩,
  ⟨⟨⟨![5976, 6012, 6579, 6849, 6984], 9⟩, [⟨![660, 660, 760, 760, 760], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 747, 747, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 752, 752, 752], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨25620, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨25620, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨19, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨14400, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨64, by decide⟩],
    7067386784741405310992677175675926815036235127964273934140966319037612032⟩,
  ⟨⟨⟨![5976, 6012, 6399, 6669, 7344], 9⟩, [⟨![660, 660, 747, 747, 786], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨16848, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨16848, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨17, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨5628, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨70, by decide⟩],
    7067386784741405310992677175675229916748781045991100942944946057740550144⟩]

theorem w150D5Packet0261_fast : w150D5Packet0261.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0261_checked : w150D5Packet0261.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0261_fast

theorem w150D5Packet0261_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0261) 96745881600000000 114130944 = true := by decide +kernel


end Goldbach.DS7.Finite
