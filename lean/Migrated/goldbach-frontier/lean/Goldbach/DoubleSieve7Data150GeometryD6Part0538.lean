import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part156
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0538 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6408, 7128, 8520, 9416, 9440, 9488], 14⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![464, 558, 558, 672, 672, 676], 1⟩, ⟨![456, 558, 558, 672, 672, 684], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 562, 562, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 7, 2, 4, 6], ![0, 8, 2, 3, 4, 5], ![0, 8, 2, 4, 5, 6], ![0, 8, 2, 9, 10, 11], ![0, 8, 2, 9, 12, 11], ![0, 8, 2, 5, 9, 10], ![0, 8, 2, 5, 6, 10], ![0, 8, 2, 3, 9, 12], ![0, 8, 2, 3, 5, 9], ![0, 13, 7, 2, 4, 6], ![0, 13, 8, 2, 4, 6], ![0, 13, 8, 2, 10, 11], ![0, 13, 8, 2, 6, 10]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1572, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [2, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29016⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨25, 0⟩, ⟨0, 25⟩], ⟨0, 1116⟩⟩, [0, 1, 2], [11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 92304⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [5, 7, 8], [6, 9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨149124, 0⟩⟩, [5, 6, 13], [7, 8, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨34476, 0⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨147, 0⟩, ⟨151, 0⟩, ⟨149, 0⟩, ⟨0, 47⟩], ⟨258492, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 59148⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 127692⟩⟩, [12], [13, 14]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [4, 4, 4, 4, 4, 4, 1, 1, 1, 1], [5, 6, 6, 7, 7, 1, 1, 1, 1], [6, 6, 7, 7, 1, 1, 1, 1], [8, 5, 5, 1, 1, 1, 1], [5, 5, 1, 1, 1, 1], [9, 1, 1, 1, 1], [1, 1, 1, 1], [10, 10, 10], [11, 11], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0933 w150MassD6Chunk0933_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨6, by decide⟩],
    161390602950985728260057078055564191295727872552068353918276470870097534714802763310600982098810369486224961902701707264⟩]

theorem w150D6Packet0538_fast : w150D6Packet0538.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0538_checked : w150D6Packet0538.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0538_fast

theorem w150D6Packet0538_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0538) 32651735040000000000000 400896000 = true := by decide +kernel

def w150D6Packet0539 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4122, 4134, 5928, 6052, 6068, 6096], 9⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![464, 464, 652, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 7, 2, 3, 4], ![0, 8, 1, 2, 6, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨2232, 0⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨10, by decide⟩],
    161390602950985728260057078055564191295727872552064903045103075588203817336871624797874756544324284292947380640589807616⟩]

theorem w150D6Packet0539_fast : w150D6Packet0539.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0539_checked : w150D6Packet0539.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0539_fast

theorem w150D6Packet0539_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0539) 32651735040000000000000 3456000 = true := by decide +kernel

def w150D6Packet0540 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7522, 7669, 7963, 10776, 10800, 12870], 16⟩, [⟨![456, 456, 456, 672, 672, 888], 1⟩, ⟨![456, 456, 558, 672, 672, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![490, 490, 490, 672, 672, 786], 1⟩, ⟨![456, 507, 507, 672, 672, 786], 1⟩, ⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 676, 884], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 0⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 2736⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩], ⟨28848, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩], ⟨0, 31584⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨49, 0⟩], ⟨0, 2736⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0934 w150MassD6Chunk0934_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0935 w150MassD6Chunk0935_checked ⟨5, by decide⟩],
    161390602950985728260057078055564191295490730353310552769609001485578047882393734293958807730099046313899724917966897152⟩]

theorem w150D6Packet0540_fast : w150D6Packet0540.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0540_checked : w150D6Packet0540.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0540_fast

theorem w150D6Packet0540_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0540) 32651735040000000000000 11303712000 = true := by decide +kernel


end Goldbach.DS7.Finite
