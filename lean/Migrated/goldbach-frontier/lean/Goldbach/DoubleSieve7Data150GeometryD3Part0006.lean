import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0006 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2696, 4436, 7268], 4⟩, [⟨![672, 1116, 1812], 1⟩, ⟨![676, 1116, 1808], 1⟩, ⟨![676, 1100, 1824], 1⟩, ⟨![672, 1104, 1824], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 3804⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨138, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨139, by decide⟩],
    39614062404559162516193620224⟩,
  ⟨⟨⟨![2696, 4342, 7362], 4⟩, [⟨![672, 1104, 1824], 1⟩, ⟨![676, 1100, 1824], 1⟩, ⟨![676, 1067, 1857], 1⟩, ⟨![672, 1071, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 4⟩], ⟨0, 29280⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨140, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨141, by decide⟩],
    39614062404559162515925184768⟩,
  ⟨⟨⟨![2696, 4166, 7538], 4⟩, [⟨![672, 1014, 1914], 1⟩, ⟨![676, 1014, 1910], 1⟩, ⟨![676, 1067, 1857], 1⟩, ⟨![672, 1071, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 53⟩, ⟨4, 0⟩], ⟨0, 31560⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨142, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨143, by decide⟩],
    39614062404559162515790967040⟩,
  ⟨⟨⟨![2024, 3380, 5396], 3⟩, [⟨![676, 1128, 1796], 1⟩, ⟨![672, 1128, 1800], 1⟩, ⟨![676, 1124, 1800], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨144, by decide⟩],
    39614062386112418443020407552⟩,
  ⟨⟨⟨![2696, 4484, 7220], 4⟩, [⟨![672, 1116, 1812], 1⟩, ⟨![676, 1116, 1808], 1⟩, ⟨![676, 1124, 1800], 1⟩, ⟨![672, 1128, 1800], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 228⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨145, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨146, by decide⟩],
    39614062386112418442483544320⟩,
  ⟨⟨⟨![2696, 4766, 6938], 4⟩, [⟨![672, 1200, 1728], 1⟩, ⟨![676, 1200, 1724], 1⟩, ⟨![676, 1181, 1743], 1⟩, ⟨![672, 1185, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 17568⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨147, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨148, by decide⟩],
    39614062376889046409386857216⟩,
  ⟨⟨⟨![2696, 4666, 7038], 4⟩, [⟨![672, 1185, 1743], 1⟩, ⟨![676, 1181, 1743], 1⟩, ⟨![676, 1148, 1776], 1⟩, ⟨![672, 1152, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 4⟩], ⟨0, 29604⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨149, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨150, by decide⟩],
    39614062376889046407239373568⟩,
  ⟨⟨⟨![2696, 4556, 7148], 4⟩, [⟨![672, 1128, 1800], 1⟩, ⟨![676, 1128, 1796], 1⟩, ⟨![676, 1148, 1776], 1⟩, ⟨![672, 1152, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩], ⟨0, 2232⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨151, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨152, by decide⟩],
    39614062376889046406165631744⟩,
  ⟨⟨⟨![2696, 5294, 6410], 4⟩, [⟨![672, 1350, 1578], 1⟩, ⟨![676, 1350, 1574], 1⟩, ⟨![676, 1295, 1629], 1⟩, ⟨![672, 1299, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 4⟩], ⟨0, 42360⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨153, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨154, by decide⟩],
    39614062372277360403844371200⟩,
  ⟨⟨⟨![2696, 5074, 6630], 4⟩, [⟨![672, 1299, 1629], 1⟩, ⟨![676, 1295, 1629], 1⟩, ⟨![676, 1238, 1686], 1⟩, ⟨![672, 1242, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 61⟩, ⟨0, 4⟩], ⟨0, 46188⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨155, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨156, by decide⟩],
    39614062372277360395254436608⟩,
  ⟨⟨⟨![2696, 4880, 6824], 4⟩, [⟨![672, 1200, 1728], 1⟩, ⟨![676, 1200, 1724], 1⟩, ⟨![676, 1238, 1686], 1⟩, ⟨![672, 1242, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨2, 0⟩], ⟨0, 10368⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨157, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨158, by decide⟩],
    39614062372277360390959469312⟩,
  ⟨⟨⟨![2696, 5444, 6260], 4⟩, [⟨![672, 1368, 1560], 1⟩, ⟨![676, 1368, 1556], 1⟩, ⟨![676, 1352, 1572], 1⟩, ⟨![672, 1356, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨159, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨160, by decide⟩],
    39614062369971517411810543360⟩,
  ⟨⟨⟨![2696, 5408, 6296], 4⟩, [⟨![672, 1350, 1578], 1⟩, ⟨![676, 1350, 1574], 1⟩, ⟨![676, 1352, 1572], 1⟩, ⟨![672, 1356, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨161, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨162, by decide⟩],
    39614062369971517394630677248⟩,
  ⟨⟨⟨![2696, 5662, 6042], 4⟩, [⟨![672, 1464, 1464], 1⟩, ⟨![676, 1462, 1462], 1⟩, ⟨![676, 1368, 1556], 1⟩, ⟨![672, 1368, 1560], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 1⟩], ⟨0, 17592⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨163, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨164, by decide⟩],
    39614062368818595907203696384⟩,
  ⟨⟨⟨![2138, 2248, 6414], 3⟩, [⟨![676, 676, 2248], 1⟩, ⟨![786, 786, 2028], 1⟩, ⟨![676, 786, 2138], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨165, by decide⟩],
    19807022329395400328574103552⟩]

theorem w150D3Packet0006_checked : w150D3Packet0006.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0006_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0006) 51840000 31384 = true := by decide +kernel


end Goldbach.DS7.Finite
