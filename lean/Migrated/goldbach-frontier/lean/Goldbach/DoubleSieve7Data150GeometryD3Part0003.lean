import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0003 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2262, 5100, 7038], 4⟩, [⟨![657, 1200, 1743], 1⟩, ⟨![507, 1350, 1743], 1⟩, ⟨![474, 1350, 1776], 1⟩, ⟨![624, 1200, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 50⟩, ⟨0, 61⟩], ⟨0, 106050⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨58, by decide⟩],
    158456306143673866779127911168⟩,
  ⟨⟨⟨![2610, 6444, 8946], 5⟩, [⟨![456, 1350, 1794], 1⟩, ⟨![456, 1344, 1800], 1⟩, ⟨![600, 1200, 1800], 1⟩, ⟨![624, 1200, 1776], 1⟩, ⟨![474, 1350, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨25, 0⟩, ⟨24, 0⟩], ⟨43800, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1806, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨28, 0⟩], ⟨49200, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨61, by decide⟩],
    158456306143673866778054169344⟩,
  ⟨⟨⟨![2088, 5064, 7248], 4⟩, [⟨![456, 1344, 1800], 1⟩, ⟨![600, 1200, 1800], 1⟩, ⟨![576, 1200, 1824], 1⟩, ⟨![456, 1320, 1824], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 5⟩], ⟨0, 9456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨63, by decide⟩],
    158456306143673866777517306112⟩,
  ⟨⟨⟨![2031, 5007, 7362], 4⟩, [⟨![456, 1320, 1824], 1⟩, ⟨![576, 1200, 1824], 1⟩, ⟨![543, 1200, 1857], 1⟩, ⟨![456, 1287, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 40⟩, ⟨0, 29⟩], ⟨0, 56520⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨65, by decide⟩],
    158456306143673866777248870656⟩,
  ⟨⟨⟨![1941, 4917, 7542], 4⟩, [⟨![456, 1287, 1857], 1⟩, ⟨![543, 1200, 1857], 1⟩, ⟨![486, 1200, 1914], 1⟩, ⟨![456, 1230, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 29⟩, ⟨0, 10⟩], ⟨0, 26094⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨67, by decide⟩],
    158456306143673866777114652928⟩,
  ⟨⟨⟨![1398, 3630, 5772], 3⟩, [⟨![456, 1200, 1944], 1⟩, ⟨![456, 1230, 1914], 1⟩, ⟨![486, 1200, 1914], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨68, by decide⟩],
    158456306143673866777047544064⟩,
  ⟨⟨⟨![2544, 5436, 6420], 4⟩, [⟨![660, 1350, 1590], 1⟩, ⟨![660, 1368, 1572], 1⟩, ⟨![603, 1368, 1629], 1⟩, ⟨![621, 1350, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 19⟩], ⟨0, 29610⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨70, by decide⟩],
    158456306141368023784946602752⟩,
  ⟨⟨⟨![2334, 5436, 6630], 4⟩, [⟨![621, 1350, 1629], 1⟩, ⟨![603, 1368, 1629], 1⟩, ⟨![546, 1368, 1686], 1⟩, ⟨![564, 1350, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 25⟩], ⟨0, 37476⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨72, by decide⟩],
    158456306141368023776356668160⟩,
  ⟨⟨⟨![2106, 5436, 6858], 4⟩, [⟨![564, 1350, 1686], 1⟩, ⟨![546, 1368, 1686], 1⟩, ⟨![489, 1368, 1743], 1⟩, ⟨![507, 1350, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 6⟩, ⟨0, 25⟩], ⟨0, 37134⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨74, by decide⟩],
    158456306141368023772061700864⟩,
  ⟨⟨⟨![1926, 5436, 7038], 4⟩, [⟨![507, 1350, 1743], 1⟩, ⟨![456, 1368, 1776], 1⟩, ⟨![474, 1350, 1776], 1⟩, ⟨![489, 1368, 1743], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨6, 0⟩, ⟨17, 0⟩], ⟨25992, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨76, by decide⟩],
    158456306141368023769914217216⟩,
  ⟨⟨⟨![1386, 4068, 5346], 3⟩, [⟨![456, 1350, 1794], 1⟩, ⟨![456, 1368, 1776], 1⟩, ⟨![474, 1350, 1776], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨77, by decide⟩],
    158456306141368023768840475392⟩,
  ⟨⟨⟨![1776, 4410, 4614], 3⟩, [⟨![660, 1470, 1470], 1⟩, ⟨![456, 1572, 1572], 1⟩, ⟨![660, 1368, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨78, by decide⟩],
    158456306140215102297519621888⟩,
  ⟨⟨⟨![2175, 5823, 6402], 4⟩, [⟨![456, 1572, 1572], 1⟩, ⟨![660, 1368, 1572], 1⟩, ⟨![603, 1368, 1629], 1⟩, ⟨![456, 1515, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 68⟩, ⟨0, 49⟩], ⟨0, 108036⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨80, by decide⟩],
    158456306140215102280339755776⟩,
  ⟨⟨⟨![2061, 5709, 6630], 4⟩, [⟨![456, 1515, 1629], 1⟩, ⟨![603, 1368, 1629], 1⟩, ⟨![546, 1368, 1686], 1⟩, ⟨![456, 1458, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 30⟩], ⟨0, 67794⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨82, by decide⟩],
    158456306140215102271749821184⟩,
  ⟨⟨⟨![1947, 5595, 6858], 4⟩, [⟨![456, 1458, 1686], 1⟩, ⟨![546, 1368, 1686], 1⟩, ⟨![489, 1368, 1743], 1⟩, ⟨![456, 1401, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 11⟩], ⟨0, 29718⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨84, by decide⟩],
    158456306140215102267454853888⟩]

theorem w150D3Packet0003_checked : w150D3Packet0003.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0003_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0003) 51840000 212958 = true := by decide +kernel


end Goldbach.DS7.Finite
