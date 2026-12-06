import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part114
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0388 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5053, 5359, 5410, 5682, 7163, 7333], 10⟩, [⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨4, by decide⟩],
    161390602950985728260060282036102158317286351912078851750041024318391289789439776653141635930599854679413494184335638528⟩,
  ⟨⟨⟨![5121, 5325, 5376, 5716, 7197, 7265], 10⟩, [⟨![524, 524, 524, 592, 718, 718], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![2484, 2688, 2688, 2892, 3624, 3624], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨5, by decide⟩],
    161390602950985728260060282036102158317286351912078851750041024318391289788726152806788656148527036723217421803232165888⟩,
  ⟨⟨⟨![3076, 3178, 3280, 3348, 4223, 4495], 6⟩, [⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![507, 507, 558, 558, 735, 735], 1⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078851750041024318391289789484378143538694641581725659499987913941188608⟩]

theorem w150D6Packet0388_fast : w150D6Packet0388.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0388_checked : w150D6Packet0388.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0388_fast

theorem w150D6Packet0388_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0388) 32651735040000000000000 570441748320 = true := by decide +kernel

def w150D6Packet0389 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7726, 8000, 8137, 8347, 10290, 11500], 15⟩, [⟨![1069, 1069, 1069, 1069, 1352, 1572], 2⟩, ⟨![558, 558, 558, 558, 684, 684], 1⟩, ⟨![456, 558, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 524, 752, 752], 1⟩, ⟨![507, 507, 558, 558, 684, 786], 1⟩, ⟨![524, 524, 524, 592, 684, 752], 1⟩, ⟨![524, 524, 524, 524, 718, 786], 1⟩, ⟨![524, 524, 524, 592, 676, 760], 1⟩, ⟨![472, 550, 550, 566, 676, 786], 1⟩, ⟨![511, 511, 550, 566, 676, 786], 1⟩, ⟨![524, 524, 524, 566, 676, 786], 1⟩, ⟨![558, 558, 558, 558, 676, 692], 1⟩, ⟨![464, 558, 558, 558, 676, 786], 1⟩, ⟨![511, 511, 558, 558, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4], ![0, 6, 10, 7, 8, 9], ![0, 11, 1, 2, 4, 5], ![0, 11, 12, 8, 2, 4], ![0, 11, 12, 8, 9, 4], ![0, 11, 12, 13, 9, 4], ![0, 11, 7, 2, 4, 5], ![0, 11, 7, 8, 2, 4], ![0, 11, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 173⟩, ⟨0, 63⟩, ⟨0, 63⟩], ⟨0, 286320⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 47⟩], ⟨0, 23220⟩⟩, [0], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5628⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨0, 173⟩, ⟨0, 63⟩, ⟨0, 114⟩], ⟨0, 320796⟩⟩, [1], [5]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨157, 0⟩, ⟨63, 0⟩, ⟨0, 0⟩], ⟨218076, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 47⟩, ⟨0, 21⟩, ⟨0, 34⟩], ⟨0, 95676⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 94⟩, ⟨0, 157⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 287028⟩⟩, [2, 3, 4], [5]⟩,
      ⟨⟨![⟨0, 94⟩, ⟨0, 110⟩, ⟨0, 141⟩, ⟨0, 63⟩, ⟨0, 102⟩], ⟨0, 287028⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [6], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [7, 11], [8, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨55, 0⟩, ⟨0, 39⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 55⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨68952, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨8, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 34476⟩⟩, [10], [11, 12]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 4, 4, 4, 4, 4, 4, 4], [5, 5, 6, 4, 4, 4, 4, 4, 4, 4], [7, 6, 4, 4, 4, 4, 4, 4, 4], [6, 4, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4, 4], [8, 8, 8, 9, 9, 9], [10, 11, 12, 12, 12], [11, 12, 12, 12], [12, 12, 12], [13, 13], [10], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0680 w150MassD6Chunk0680_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0681 w150MassD6Chunk0681_checked ⟨6, by decide⟩],
    161390602950985728260060282036102158317286351912078851750041024318391289789484552368109909124967702053845426667224301568⟩]

theorem w150D6Packet0389_fast : w150D6Packet0389.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0389_checked : w150D6Packet0389.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0389_fast

theorem w150D6Packet0389_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0389) 32651735040000000000000 519276216600 = true := by decide +kernel


end Goldbach.DS7.Finite
