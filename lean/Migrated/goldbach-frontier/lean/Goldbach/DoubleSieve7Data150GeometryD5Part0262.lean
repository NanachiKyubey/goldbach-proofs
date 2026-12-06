import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0262 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7968, 8016, 8232, 8892, 10092], 12⟩, [⟨![660, 660, 676, 786, 818], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 6, 4], ![0, 7, 10, 9, 4], ![0, 11, 2, 3, 4], ![0, 11, 8, 3, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 39⟩, ⟨0, 16⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1, 3, 5, 6], [2, 4, 7, 8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨0, 51⟩, ⟨0, 4⟩], ⟨0, 37620⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 7656⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 3, 3, 6, 6, 6], [3, 3, 6, 6, 6], [7, 6, 6, 6], [6, 6, 6], [1, 1], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨82, by decide⟩],
    7067386784741405310992677175675229916748781050942861100086467157269938176⟩,
  ⟨⟨⟨![7968, 8016, 8196, 8304, 10716], 12⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 660, 708, 708, 864], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![660, 672, 696, 696, 876], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 708⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨1, 0⟩, ⟨0, 8⟩], ⟨0, 14196⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5412⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2040⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨4704, 0⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 6072⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨7, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩], ⟨4044, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 5⟩], ⟨0, 9444⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [6, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨94, by decide⟩],
    7067386784741405310992677175675229916748781050942936657950188673546846208⟩]

theorem w150D5Packet0262_fast : w150D5Packet0262.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0262_checked : w150D5Packet0262.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0262_fast

theorem w150D5Packet0262_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0262) 96745881600000000 79543296 = true := by decide +kernel

def w150D5Packet0263 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5304, 5328, 5440, 5504, 7224], 8⟩, [⟨![660, 660, 676, 704, 900], 1⟩, ⟨![660, 660, 690, 690, 900], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 10⟩, ⟨0, 4⟩], ⟨0, 14196⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 10⟩, ⟨0, 4⟩], ⟨0, 14196⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7428, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨98, by decide⟩],
    7067386784741405310992677175674881467605054009956350162352178542898315264⟩,
  ⟨⟨⟨![5304, 5352, 5428, 5468, 7248], 8⟩, [⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![660, 672, 684, 684, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩], ⟨2028, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 6084⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨102, by decide⟩],
    7067386784741405310992677175674881467605054009956350457498957822344298496⟩,
  ⟨⟨⟨![5988, 6020, 6096, 6120, 8176], 9⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 4056⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 4056⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨108, by decide⟩],
    7067386784741405310992677175674881467605054009956350475927687497544368128⟩,
  ⟨⟨⟨![5292, 5336, 5418, 5438, 7316], 8⟩, [⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 678, 678, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![660, 660, 676, 692, 912], 1⟩, ⟨![660, 660, 684, 684, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨5376, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4056, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩, ⟨0, 0⟩], ⟨4056, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨112, by decide⟩],
    7067386784741405310992677175674707243033190489463057228128682432220102656⟩]

theorem w150D5Packet0263_fast : w150D5Packet0263.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0263_checked : w150D5Packet0263.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0263_fast

theorem w150D5Packet0263_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0263) 96745881600000000 2903040 = true := by decide +kernel

def w150D5Packet0264 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6012, 6144, 7104, 7164], 9⟩, [⟨![660, 660, 676, 802, 802], 1⟩, ⟨![660, 660, 708, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨10800, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 12120⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨5046, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4386, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨118, by decide⟩],
    7067386784741405310992653791649032622302089791985537639558152662349250560⟩,
  ⟨⟨⟨![4680, 4712, 4720, 4728, 6360], 7⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨121, by decide⟩],
    7067386679429115211710971092479439331775360010892506022024066349083394048⟩,
  ⟨⟨⟨![4644, 4708, 4716, 4724, 6408], 7⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨124, by decide⟩],
    7067386679429115211710971092479265107203496490399212774225061283759128576⟩]

theorem w150D5Packet0264_fast : w150D5Packet0264.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0264_checked : w150D5Packet0264.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0264_fast

theorem w150D5Packet0264_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0264) 96745881600000000 4469760 = true := by decide +kernel


end Goldbach.DS7.Finite
