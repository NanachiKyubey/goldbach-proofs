import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0009 : List (ChamberPacket 2) := [
  ⟨⟨⟨![3602, 6788, 7610], 5⟩, [⟨![786, 1350, 1464], 1⟩, ⟨![678, 1350, 1572], 1⟩, ⟨![676, 1352, 1572], 1⟩, ⟨![676, 1368, 1556], 1⟩, ⟨![786, 1368, 1446], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨55, 0⟩], ⟨75036, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨7, 0⟩], ⟨10236, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨55, 0⟩], ⟨81324, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨222, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨223, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨224, by decide⟩],
    19807021741405433013424555776⟩,
  ⟨⟨⟨![2030, 4052, 4718], 3⟩, [⟨![676, 1350, 1574], 1⟩, ⟨![678, 1350, 1572], 1⟩, ⟨![676, 1352, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨225, by decide⟩],
    19807021741405432996244689664⟩,
  ⟨⟨⟨![2924, 5605, 5871], 4⟩, [⟨![676, 1462, 1462], 1⟩, ⟨![786, 1407, 1407], 1⟩, ⟨![786, 1368, 1446], 1⟩, ⟨![676, 1368, 1556], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 112182⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨226, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨227, by decide⟩],
    19807021740252511508817708800⟩,
  ⟨⟨⟨![2664, 2688, 5448], 3⟩, [⟨![900, 900, 1800], 1⟩, ⟨![888, 888, 1824], 1⟩, ⟨![876, 900, 1824], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨228, by decide⟩],
    9903501719964452950548361472⟩,
  ⟨⟨⟨![4350, 4431, 9219], 5⟩, [⟨![888, 888, 1824], 1⟩, ⟨![876, 900, 1824], 1⟩, ⟨![843, 900, 1857], 1⟩, ⟨![1743, 1743, 3714], 2⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 16872⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨229, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨230, by decide⟩],
    9903501719964452950279926016⟩,
  ⟨⟨⟨![4215, 4386, 9399], 5⟩, [⟨![1743, 1743, 3714], 2⟩, ⟨![786, 900, 1914], 1⟩, ⟨![843, 843, 1914], 1⟩, ⟨![843, 900, 1857], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩], ⟨3486, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨231, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨232, by decide⟩],
    9903501719964452950145708288⟩,
  ⟨⟨⟨![4044, 4215, 9741], 5⟩, [⟨![786, 900, 1914], 1⟩, ⟨![843, 843, 1914], 1⟩, ⟨![1629, 1629, 3942], 2⟩, ⟨![786, 843, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3258⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨233, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨234, by decide⟩],
    9903501719964452950078599424⟩,
  ⟨⟨⟨![3201, 3258, 7941], 4⟩, [⟨![786, 786, 2028], 1⟩, ⟨![786, 843, 1971], 1⟩, ⟨![1629, 1629, 3942], 2⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨235, by decide⟩],
    9903501719964452950045044992⟩,
  ⟨⟨⟨![2688, 2724, 5388], 3⟩, [⟨![900, 912, 1788], 1⟩, ⟨![900, 900, 1800], 1⟩, ⟨![888, 912, 1800], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨236, by decide⟩],
    9903501572390500361408811776⟩,
  ⟨⟨⟨![3528, 3624, 7248], 4⟩, [⟨![900, 900, 1800], 1⟩, ⟨![888, 912, 1800], 1⟩, ⟨![864, 912, 1824], 1⟩, ⟨![876, 900, 1824], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 3600⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨237, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨238, by decide⟩],
    9903501572390500360871948544⟩,
  ⟨⟨⟨![3414, 3624, 7362], 4⟩, [⟨![876, 900, 1824], 1⟩, ⟨![864, 912, 1824], 1⟩, ⟨![831, 912, 1857], 1⟩, ⟨![843, 900, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 17004⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨239, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨240, by decide⟩],
    9903501572390500360603513088⟩,
  ⟨⟨⟨![3246, 3624, 7530], 4⟩, [⟨![786, 900, 1914], 1⟩, ⟨![786, 912, 1902], 1⟩, ⟨![831, 912, 1857], 1⟩, ⟨![843, 900, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 10356⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨241, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨242, by decide⟩],
    9903501572390500360469295360⟩,
  ⟨⟨⟨![2643, 2985, 5172], 3⟩, [⟨![900, 1014, 1686], 1⟩, ⟨![900, 957, 1743], 1⟩, ⟨![843, 1014, 1743], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨243, by decide⟩],
    9903501498603524069791830784⟩,
  ⟨⟨⟨![3453, 3909, 7038], 4⟩, [⟨![900, 957, 1743], 1⟩, ⟨![843, 1014, 1743], 1⟩, ⟨![810, 1014, 1776], 1⟩, ⟨![900, 924, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 30⟩], ⟨0, 45810⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨244, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨245, by decide⟩],
    9903501498603524067644347136⟩,
  ⟨⟨⟨![4284, 4776, 8940], 5⟩, [⟨![900, 912, 1788], 1⟩, ⟨![786, 1014, 1800], 1⟩, ⟨![888, 912, 1800], 1⟩, ⟨![810, 1014, 1776], 1⟩, ⟨![900, 924, 1776], 1⟩], [![0, 1, 2], ![0, 3, 1], ![0, 4, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩], ⟨32628, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩], ⟨28980, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨246, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨247, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨248, by decide⟩],
    9903501498603524066570605312⟩]

theorem w150D3Packet0009_checked : w150D3Packet0009.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0009_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0009) 51840000 94348 = true := by decide +kernel


end Goldbach.DS7.Finite
