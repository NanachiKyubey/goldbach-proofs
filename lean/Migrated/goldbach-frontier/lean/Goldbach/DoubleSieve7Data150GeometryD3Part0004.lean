import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0004 : List (ChamberPacket 2) := [
  ⟨⟨⟨![1401, 4137, 5262], 3⟩, [⟨![456, 1368, 1776], 1⟩, ⟨![456, 1401, 1743], 1⟩, ⟨![489, 1368, 1743], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨85, by decide⟩],
    158456306140215102265307370240⟩,
  ⟨⟨⟨![1992, 2004, 6804], 3⟩, [⟨![660, 660, 2280], 1⟩, ⟨![672, 672, 2256], 1⟩, ⟨![660, 672, 2268], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨86, by decide⟩],
    79228145985981084599849021440⟩,
  ⟨⟨⟨![2664, 2696, 9040], 4⟩, [⟨![672, 672, 2256], 1⟩, ⟨![660, 676, 2264], 1⟩, ⟨![672, 676, 2252], 1⟩, ⟨![660, 672, 2268], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨88, by decide⟩],
    79228144805389463882437718016⟩,
  ⟨⟨⟨![2664, 2924, 8812], 4⟩, [⟨![660, 676, 2264], 1⟩, ⟨![672, 676, 2252], 1⟩, ⟨![672, 786, 2142], 1⟩, ⟨![660, 786, 2154], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨90, by decide⟩],
    79228144215093653523732066304⟩,
  ⟨⟨⟨![2664, 3372, 8364], 4⟩, [⟨![660, 786, 2154], 1⟩, ⟨![672, 786, 2142], 1⟩, ⟨![672, 900, 2028], 1⟩, ⟨![660, 900, 2040], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨2, 0⟩], ⟨0, 10968⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨92, by decide⟩],
    79228143919945748344379240448⟩,
  ⟨⟨⟨![2004, 2724, 6072], 3⟩, [⟨![672, 912, 2016], 1⟩, ⟨![672, 900, 2028], 1⟩, ⟨![660, 912, 2028], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨93, by decide⟩],
    79228143772371795754719588608⟩,
  ⟨⟨⟨![1992, 2712, 6096], 3⟩, [⟨![660, 900, 2040], 1⟩, ⟨![672, 900, 2028], 1⟩, ⟨![660, 912, 2028], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨94, by decide⟩],
    79228143772371795754702827520⟩,
  ⟨⟨⟨![2664, 3954, 7782], 4⟩, [⟨![660, 1014, 1926], 1⟩, ⟨![672, 1014, 1914], 1⟩, ⟨![672, 957, 1971], 1⟩, ⟨![660, 969, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 16596⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨96, by decide⟩],
    79228143698584819459914936576⟩,
  ⟨⟨⟨![2664, 3750, 7986], 4⟩, [⟨![660, 912, 2028], 1⟩, ⟨![672, 912, 2016], 1⟩, ⟨![672, 957, 1971], 1⟩, ⟨![660, 969, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 6252⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨98, by decide⟩],
    79228143698584819459881382144⟩,
  ⟨⟨⟨![2004, 3336, 5460], 3⟩, [⟨![672, 1116, 1812], 1⟩, ⟨![660, 1116, 1824], 1⟩, ⟨![672, 1104, 1824], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨99, by decide⟩],
    79228143661691331312965595392⟩,
  ⟨⟨⟨![2664, 4374, 7362], 4⟩, [⟨![660, 1116, 1824], 1⟩, ⟨![672, 1104, 1824], 1⟩, ⟨![672, 1071, 1857], 1⟩, ⟨![660, 1083, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 14364⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨101, by decide⟩],
    79228143661691331312697159936⟩,
  ⟨⟨⟨![2664, 4194, 7542], 4⟩, [⟨![660, 1083, 1857], 1⟩, ⟨![672, 1014, 1914], 1⟩, ⟨![660, 1026, 1914], 1⟩, ⟨![672, 1071, 1857], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨23, 0⟩, ⟨4, 0⟩], ⟨19512, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨103, by decide⟩],
    79228143661691331312562942208⟩,
  ⟨⟨⟨![1992, 3054, 5754], 3⟩, [⟨![660, 1014, 1926], 1⟩, ⟨![672, 1014, 1914], 1⟩, ⟨![660, 1026, 1914], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨104, by decide⟩],
    79228143661691331312495833344⟩,
  ⟨⟨⟨![2664, 4488, 7248], 4⟩, [⟨![660, 1116, 1824], 1⟩, ⟨![672, 1116, 1812], 1⟩, ⟨![672, 1128, 1800], 1⟩, ⟨![660, 1128, 1812], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨106, by decide⟩],
    79228143643244587239255519488⟩,
  ⟨⟨⟨![2664, 4782, 6954], 4⟩, [⟨![660, 1200, 1740], 1⟩, ⟨![672, 1200, 1728], 1⟩, ⟨![672, 1185, 1743], 1⟩, ⟨![660, 1197, 1743], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 4⟩], ⟨0, 8100⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨108, by decide⟩],
    79228143634021215206158832384⟩,
  ⟨⟨⟨![2664, 4698, 7038], 4⟩, [⟨![660, 1197, 1743], 1⟩, ⟨![672, 1185, 1743], 1⟩, ⟨![672, 1152, 1776], 1⟩, ⟨![660, 1164, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 14688⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨110, by decide⟩],
    79228143634021215204011348736⟩]

theorem w150D3Packet0004_checked : w150D3Packet0004.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0004_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0004) 51840000 26370 = true := by decide +kernel


end Goldbach.DS7.Finite
