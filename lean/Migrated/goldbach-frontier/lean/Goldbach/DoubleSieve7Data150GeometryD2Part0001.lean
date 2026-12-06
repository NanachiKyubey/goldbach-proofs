import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD2Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D2Packet0001 : List (ChamberPacket 1) := [
  ⟨⟨⟨![1116, 6084], 2⟩, [⟨![456, 3144], 1⟩, ⟨![660, 2940], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨0, by decide⟩],
    72057585447993584⟩,
  ⟨⟨⟨![1332, 5868], 2⟩, [⟨![660, 2940], 1⟩, ⟨![672, 2928], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨1, by decide⟩],
    36028788429029616⟩,
  ⟨⟨⟨![1348, 5852], 2⟩, [⟨![672, 2928], 1⟩, ⟨![676, 2924], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨2, by decide⟩],
    18014389919547632⟩,
  ⟨⟨⟨![1462, 5738], 2⟩, [⟨![676, 2924], 1⟩, ⟨![786, 2814], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨3, by decide⟩],
    9007190664806640⟩,
  ⟨⟨⟨![1686, 5514], 2⟩, [⟨![786, 2814], 1⟩, ⟨![900, 2700], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨4, by decide⟩],
    4503591037436144⟩,
  ⟨⟨⟨![1812, 5388], 2⟩, [⟨![900, 2700], 1⟩, ⟨![912, 2688], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨5, by decide⟩],
    2251791223750896⟩,
  ⟨⟨⟨![1926, 5274], 2⟩, [⟨![912, 2688], 1⟩, ⟨![1014, 2586], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨6, by decide⟩],
    1125891316908272⟩,
  ⟨⟨⟨![2130, 5070], 2⟩, [⟨![1014, 2586], 1⟩, ⟨![1116, 2484], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨7, by decide⟩],
    562941363486960⟩,
  ⟨⟨⟨![2244, 4956], 2⟩, [⟨![1116, 2484], 1⟩, ⟨![1128, 2472], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨8, by decide⟩],
    281466386776176⟩,
  ⟨⟨⟨![2328, 4872], 2⟩, [⟨![1128, 2472], 1⟩, ⟨![1200, 2400], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨9, by decide⟩],
    140728898420848⟩,
  ⟨⟨⟨![2550, 4650], 2⟩, [⟨![1200, 2400], 1⟩, ⟨![1350, 2250], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨10, by decide⟩],
    70360154243184⟩,
  ⟨⟨⟨![2718, 4482], 2⟩, [⟨![1350, 2250], 1⟩, ⟨![1368, 2232], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨11, by decide⟩],
    35175782154352⟩,
  ⟨⟨⟨![2940, 4260], 2⟩, [⟨![1368, 2232], 1⟩, ⟨![1572, 2028], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨12, by decide⟩],
    17583596109936⟩,
  ⟨⟨⟨![3201, 3999], 2⟩, [⟨![1572, 2028], 1⟩, ⟨![1629, 1971], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨13, by decide⟩],
    8787503087921⟩,
  ⟨⟨⟨![3315, 3885], 2⟩, [⟨![1629, 1971], 1⟩, ⟨![1686, 1914], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨14, by decide⟩],
    4389456577329⟩,
  ⟨⟨⟨![3429, 3771], 2⟩, [⟨![1686, 1914], 1⟩, ⟨![1743, 1857], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨15, by decide⟩],
    2190433322801⟩,
  ⟨⟨⟨![3519, 3681], 2⟩, [⟨![1743, 1857], 1⟩, ⟨![1776, 1824], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨16, by decide⟩],
    1090921697073⟩,
  ⟨⟨⟨![3576, 3624], 2⟩, [⟨![1800, 1800], 1⟩, ⟨![1776, 1824], 1⟩], [![0, 1]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD2Chunk0001 w150MassD2Chunk0001_checked ⟨17, by decide⟩],
    541165887281⟩]

theorem w150D2Packet0001_checked : w150D2Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4]) = true := by
  decide +kernel

theorem w150D2Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D2Packet0001) 3600 1344 = true := by decide +kernel


end Goldbach.DS7.Finite
