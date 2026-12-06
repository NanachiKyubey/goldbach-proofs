import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0065 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4908, 5262, 5619, 5811], 6⟩, [⟨![786, 900, 957, 957], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩, ⟨![876, 900, 912, 912], 1⟩, ⟨![786, 900, 912, 1002], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨9672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 4⟩], ⟨8100, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨127, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨128, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨129, by decide⟩],
    1427245012982239565939713238843640682283860224⟩,
  ⟨⟨⟨![3297, 3399, 3750, 3954], 4⟩, [⟨![837, 837, 912, 1014], 1⟩, ⟨![888, 888, 912, 912], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨130, by decide⟩],
    1427245012982239565939713238843640690871697664⟩,
  ⟨⟨⟨![3195, 3297, 3750, 4158], 4⟩, [⟨![786, 786, 912, 1116], 1⟩, ⟨![786, 786, 1014, 1014], 1⟩, ⟨![837, 837, 912, 1014], 1⟩, ⟨![786, 888, 912, 1014], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨131, by decide⟩],
    1427245012982239565939708516477157821226483968⟩,
  ⟨⟨⟨![3528, 3612, 3624, 3636], 4⟩, [⟨![900, 900, 900, 900], 1⟩, ⟨![864, 912, 912, 912], 1⟩, ⟨![876, 900, 912, 912], 1⟩, ⟨![888, 900, 900, 912], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨132, by decide⟩],
    1427244991714591950293718774173043831264575744⟩,
  ⟨⟨⟨![4986, 5424, 5448, 5742], 6⟩, [⟨![786, 900, 900, 1014], 1⟩, ⟨![864, 912, 912, 912], 1⟩, ⟨![876, 900, 912, 912], 1⟩, ⟨![888, 900, 900, 912], 1⟩, ⟨![786, 912, 912, 990], 1⟩, ⟨![786, 900, 912, 1002], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 2], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨10128, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨15, 0⟩], ⟨0, 1572⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨133, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨135, by decide⟩],
    1427244991714591950293709329440078091974148352⟩,
  ⟨⟨⟨![4884, 5436, 5556, 5724], 6⟩, [⟨![786, 900, 957, 957], 1⟩, ⟨![864, 912, 912, 912], 1⟩, ⟨![786, 912, 912, 990], 1⟩, ⟨![786, 900, 912, 1002], 1⟩, ⟨![876, 900, 912, 912], 1⟩, ⟨![786, 912, 951, 951], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 10128⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨17328, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨138, by decide⟩],
    1427244991714591633381059272382727717798347008⟩,
  ⟨⟨⟨![3222, 3674, 3713, 3791], 4⟩, [⟨![786, 938, 938, 938], 1⟩, ⟨![864, 912, 912, 912], 1⟩, ⟨![786, 912, 951, 951], 1⟩, ⟨![786, 912, 912, 990], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0016 w150MassD4Chunk0016_checked ⟨139, by decide⟩],
    1427244981080767667101732289152271235555590400⟩]

theorem w150D4Packet0065_checked : w150D4Packet0065.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0065_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0065) 1679616000000 12029040 = true := by decide +kernel


end Goldbach.DS7.Finite
