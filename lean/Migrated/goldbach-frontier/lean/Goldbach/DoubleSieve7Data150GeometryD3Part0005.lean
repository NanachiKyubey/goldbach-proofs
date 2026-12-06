import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0005 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2664, 4584, 7152], 4⟩, [⟨![660, 1164, 1776], 1⟩, ⟨![672, 1128, 1800], 1⟩, ⟨![660, 1140, 1800], 1⟩, ⟨![672, 1152, 1776], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩], ⟨3144, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨112, by decide⟩],
    79228143634021215202937606912⟩,
  ⟨⟨⟨![1992, 3396, 5412], 3⟩, [⟨![660, 1128, 1812], 1⟩, ⟨![672, 1128, 1800], 1⟩, ⟨![660, 1140, 1800], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨113, by decide⟩],
    79228143634021215202400743680⟩,
  ⟨⟨⟨![2664, 5310, 6426], 4⟩, [⟨![660, 1350, 1590], 1⟩, ⟨![672, 1350, 1578], 1⟩, ⟨![672, 1299, 1629], 1⟩, ⟨![660, 1311, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 16620⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨115, by decide⟩],
    79228143629409529200616346368⟩,
  ⟨⟨⟨![2664, 5106, 6630], 4⟩, [⟨![660, 1311, 1629], 1⟩, ⟨![672, 1299, 1629], 1⟩, ⟨![672, 1242, 1686], 1⟩, ⟨![660, 1254, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 4⟩], ⟨0, 20424⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨117, by decide⟩],
    79228143629409529192026411776⟩,
  ⟨⟨⟨![2664, 4896, 6840], 4⟩, [⟨![660, 1200, 1740], 1⟩, ⟨![672, 1200, 1728], 1⟩, ⟨![672, 1242, 1686], 1⟩, ⟨![660, 1254, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 7⟩, ⟨2, 0⟩], ⟨0, 2220⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨119, by decide⟩],
    79228143629409529187731444480⟩,
  ⟨⟨⟨![2004, 4092, 4704], 3⟩, [⟨![672, 1368, 1560], 1⟩, ⟨![660, 1368, 1572], 1⟩, ⟨![672, 1356, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨120, by decide⟩],
    79228143627103686208582518528⟩,
  ⟨⟨⟨![2664, 5424, 6312], 4⟩, [⟨![660, 1350, 1590], 1⟩, ⟨![672, 1350, 1578], 1⟩, ⟨![672, 1356, 1572], 1⟩, ⟨![660, 1368, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩], ⟨2040, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨121, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨122, by decide⟩],
    79228143627103686191402652416⟩,
  ⟨⟨⟨![2664, 5670, 6066], 4⟩, [⟨![660, 1470, 1470], 1⟩, ⟨![672, 1464, 1464], 1⟩, ⟨![672, 1368, 1560], 1⟩, ⟨![660, 1368, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 14160⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨123, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨124, by decide⟩],
    79228143625950764703975671552⟩,
  ⟨⟨⟨![2020, 2024, 6756], 3⟩, [⟨![672, 672, 2256], 1⟩, ⟨![676, 676, 2248], 1⟩, ⟨![672, 676, 2252], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨125, by decide⟩],
    39614063548257295085665742848⟩,
  ⟨⟨⟨![2696, 2924, 8780], 4⟩, [⟨![676, 676, 2248], 1⟩, ⟨![672, 786, 2142], 1⟩, ⟨![676, 786, 2138], 1⟩, ⟨![672, 676, 2252], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨126, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨127, by decide⟩],
    39614062957961484726960091136⟩,
  ⟨⟨⟨![2024, 2696, 6080], 3⟩, [⟨![676, 900, 2024], 1⟩, ⟨![672, 900, 2028], 1⟩, ⟨![676, 896, 2028], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨128, by decide⟩],
    39614062662813579547624026368⟩,
  ⟨⟨⟨![2696, 3368, 8336], 4⟩, [⟨![672, 786, 2142], 1⟩, ⟨![676, 786, 2138], 1⟩, ⟨![676, 896, 2028], 1⟩, ⟨![672, 900, 2028], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨2, 0⟩], ⟨0, 35388⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨129, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨130, by decide⟩],
    39614062662813579547607265280⟩,
  ⟨⟨⟨![2696, 3624, 8080], 4⟩, [⟨![672, 900, 2028], 1⟩, ⟨![676, 900, 2024], 1⟩, ⟨![676, 912, 2012], 1⟩, ⟨![672, 912, 2016], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨132, by decide⟩],
    39614062515239626957947613440⟩,
  ⟨⟨⟨![2024, 3038, 5738], 3⟩, [⟨![676, 1014, 1910], 1⟩, ⟨![672, 1014, 1914], 1⟩, ⟨![676, 1010, 1914], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨133, by decide⟩],
    39614062441452650663210070272⟩,
  ⟨⟨⟨![2696, 3934, 7770], 4⟩, [⟨![672, 1014, 1914], 1⟩, ⟨![676, 1010, 1914], 1⟩, ⟨![676, 953, 1971], 1⟩, ⟨![672, 957, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 61⟩, ⟨0, 4⟩], ⟨0, 45048⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨135, by decide⟩],
    39614062441452650663142961408⟩,
  ⟨⟨⟨![2696, 3734, 7970], 4⟩, [⟨![672, 912, 2016], 1⟩, ⟨![676, 912, 2012], 1⟩, ⟨![676, 953, 1971], 1⟩, ⟨![672, 957, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 41⟩, ⟨4, 0⟩], ⟨0, 23904⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨137, by decide⟩],
    39614062441452650663109406976⟩]

theorem w150D3Packet0005_checked : w150D3Packet0005.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0005_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0005) 51840000 19696 = true := by decide +kernel


end Goldbach.DS7.Finite
