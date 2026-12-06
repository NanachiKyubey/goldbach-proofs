import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0013 : List (ChamberPacket 2) := [
  ⟨⟨⟨![4248, 4488, 5664], 4⟩, [⟨![1014, 1116, 1470], 1⟩, ⟨![1014, 1128, 1458], 1⟩, ⟨![1104, 1128, 1368], 1⟩, ⟨![1116, 1116, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 14712⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨326, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨327, by decide⟩],
    1237921168265629954433550080⟩,
  ⟨⟨⟨![3282, 3534, 3984], 3⟩, [⟨![1116, 1200, 1284], 1⟩, ⟨![1116, 1134, 1350], 1⟩, ⟨![1050, 1200, 1350], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨328, by decide⟩],
    1237921159042258020657989376⟩,
  ⟨⟨⟨![5418, 5790, 6792], 5⟩, [⟨![1116, 1128, 1356], 1⟩, ⟨![1104, 1128, 1368], 1⟩, ⟨![1032, 1200, 1368], 1⟩, ⟨![1050, 1200, 1350], 1⟩, ⟨![1116, 1134, 1350], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 4, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨7, 0⟩], ⟨14592, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨2244, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩], ⟨25800, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨329, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨330, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨331, by decide⟩],
    1237921159042257951938512640⟩,
  ⟨⟨⟨![4164, 4656, 5580], 4⟩, [⟨![1014, 1128, 1458], 1⟩, ⟨![1014, 1200, 1386], 1⟩, ⟨![1032, 1200, 1368], 1⟩, ⟨![1104, 1128, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 1⟩], ⟨2928, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨332, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨333, by decide⟩],
    1237921159042257917578774272⟩,
  ⟨⟨⟨![5310, 6171, 6519], 5⟩, [⟨![1014, 1293, 1293], 1⟩, ⟨![1014, 1236, 1350], 1⟩, ⟨![1050, 1200, 1350], 1⟩, ⟨![1116, 1200, 1284], 1⟩, ⟨![1116, 1242, 1242], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 4, 3]], [
      ⟨⟨![⟨31, 0⟩, ⟨12, 0⟩], ⟨46950, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨34, 0⟩], ⟨97704, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨31, 0⟩, ⟨34, 0⟩], ⟨75396, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨334, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨335, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨336, by decide⟩],
    1237921154430572002230601472⟩,
  ⟨⟨⟨![4110, 4854, 5436], 4⟩, [⟨![1014, 1236, 1350], 1⟩, ⟨![1050, 1200, 1350], 1⟩, ⟨![1032, 1200, 1368], 1⟩, ⟨![1014, 1218, 1368], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 3264⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨337, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨338, by decide⟩],
    1237921154430571933511124736⟩,
  ⟨⟨⟨![3060, 3618, 4122], 3⟩, [⟨![1014, 1200, 1386], 1⟩, ⟨![1014, 1218, 1368], 1⟩, ⟨![1032, 1200, 1368], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨339, by decide⟩],
    1237921154430571899151386368⟩,
  ⟨⟨⟨![3375, 3381, 4044], 3⟩, [⟨![1128, 1128, 1344], 1⟩, ⟨![1125, 1125, 1350], 1⟩, ⟨![1122, 1128, 1350], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨340, by decide⟩],
    618951148622939920054814464⟩,
  ⟨⟨⟨![4479, 4497, 5424], 4⟩, [⟨![1116, 1116, 1368], 1⟩, ⟨![1116, 1128, 1356], 1⟩, ⟨![1122, 1128, 1350], 1⟩, ⟨![1125, 1125, 1350], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨341, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨342, by decide⟩],
    618951148622939851335337728⟩,
  ⟨⟨⟨![5610, 5790, 6600], 5⟩, [⟨![1128, 1128, 1344], 1⟩, ⟨![1122, 1128, 1350], 1⟩, ⟨![1116, 1134, 1350], 1⟩, ⟨![1116, 1200, 1284], 1⟩, ⟨![1128, 1200, 1272], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩], ⟨3384, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨13, 0⟩], ⟨28200, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩], ⟨7896, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨343, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨344, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨345, by decide⟩],
    618951139399567883200038656⟩,
  ⟨⟨⟨![3354, 3390, 4056], 3⟩, [⟨![1116, 1128, 1356], 1⟩, ⟨![1122, 1128, 1350], 1⟩, ⟨![1116, 1134, 1350], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨346, by decide⟩],
    618951139399567814480561920⟩,
  ⟨⟨⟨![4488, 4878, 5034], 4⟩, [⟨![1116, 1242, 1242], 1⟩, ⟨![1128, 1236, 1236], 1⟩, ⟨![1128, 1200, 1272], 1⟩, ⟨![1116, 1200, 1284], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 2⟩], ⟨0, 10296⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨347, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨348, by decide⟩],
    618951134787881864772650752⟩,
  ⟨⟨⟨![3456, 3528, 3816], 3⟩, [⟨![1128, 1128, 1344], 1⟩, ⟨![1200, 1200, 1200], 1⟩, ⟨![1128, 1200, 1272], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨349, by decide⟩],
    309466129578222814475257600⟩,
  ⟨⟨⟨![3456, 3636, 3708], 3⟩, [⟨![1128, 1236, 1236], 1⟩, ⟨![1200, 1200, 1200], 1⟩, ⟨![1128, 1200, 1272], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨350, by decide⟩],
    309466124966536796047869696⟩]

theorem w150D3Packet0013_checked : w150D3Packet0013.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0013_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0013) 51840000 82692 = true := by decide +kernel


end Goldbach.DS7.Finite
