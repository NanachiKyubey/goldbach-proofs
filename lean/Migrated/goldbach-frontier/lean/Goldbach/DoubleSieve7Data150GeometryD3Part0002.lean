import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0002 : List (ChamberPacket 2) := [
  ⟨⟨⟨![2550, 4488, 7362], 4⟩, [⟨![660, 1116, 1824], 1⟩, ⟨![648, 1128, 1824], 1⟩, ⟨![615, 1128, 1857], 1⟩, ⟨![627, 1116, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 19380⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨28, by decide⟩],
    158456306157508924832531034368⟩,
  ⟨⟨⟨![2370, 4488, 7542], 4⟩, [⟨![627, 1116, 1857], 1⟩, ⟨![615, 1128, 1857], 1⟩, ⟨![558, 1128, 1914], 1⟩, ⟨![570, 1116, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 28176⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨30, by decide⟩],
    158456306157508924832396816640⟩,
  ⟨⟨⟨![2142, 4488, 7770], 4⟩, [⟨![570, 1116, 1914], 1⟩, ⟨![558, 1128, 1914], 1⟩, ⟨![501, 1128, 1971], 1⟩, ⟨![513, 1116, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 27948⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨32, by decide⟩],
    158456306157508924832329707776⟩,
  ⟨⟨⟨![1926, 4488, 7986], 4⟩, [⟨![456, 1116, 2028], 1⟩, ⟨![456, 1128, 2016], 1⟩, ⟨![501, 1128, 1971], 1⟩, ⟨![513, 1116, 1971], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 14916⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨34, by decide⟩],
    158456306157508924832296153344⟩,
  ⟨⟨⟨![1977, 3597, 5226], 3⟩, [⟨![660, 1200, 1740], 1⟩, ⟨![660, 1197, 1743], 1⟩, ⟨![657, 1200, 1743], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨35, by decide⟩],
    158456306148285552799702782720⟩,
  ⟨⟨⟨![2601, 4761, 7038], 4⟩, [⟨![660, 1197, 1743], 1⟩, ⟨![657, 1200, 1743], 1⟩, ⟨![624, 1200, 1776], 1⟩, ⟨![660, 1164, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 12⟩], ⟨0, 15024⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨37, by decide⟩],
    158456306148285552797555299072⟩,
  ⟨⟨⟨![2544, 4704, 7152], 4⟩, [⟨![660, 1164, 1776], 1⟩, ⟨![624, 1200, 1776], 1⟩, ⟨![600, 1200, 1800], 1⟩, ⟨![660, 1140, 1800], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 7800⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨39, by decide⟩],
    158456306148285552796481557248⟩,
  ⟨⟨⟨![3144, 5796, 9060], 5⟩, [⟨![660, 1128, 1812], 1⟩, ⟨![648, 1128, 1824], 1⟩, ⟨![576, 1200, 1824], 1⟩, ⟨![600, 1200, 1800], 1⟩, ⟨![660, 1140, 1800], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 4, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨7, 0⟩], ⟨11856, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1788, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨5, 0⟩], ⟨9600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨42, by decide⟩],
    158456306148285552795944694016⟩,
  ⟨⟨⟨![2382, 4656, 7362], 4⟩, [⟨![648, 1128, 1824], 1⟩, ⟨![576, 1200, 1824], 1⟩, ⟨![543, 1200, 1857], 1⟩, ⟨![615, 1128, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 35⟩], ⟨0, 55032⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨44, by decide⟩],
    158456306148285552795676258560⟩,
  ⟨⟨⟨![2202, 4656, 7542], 4⟩, [⟨![615, 1128, 1857], 1⟩, ⟨![543, 1200, 1857], 1⟩, ⟨![486, 1200, 1914], 1⟩, ⟨![558, 1128, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 24⟩, ⟨0, 43⟩], ⟨0, 63264⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨46, by decide⟩],
    158456306148285552795542040832⟩,
  ⟨⟨⟨![2457, 5829, 9714], 5⟩, [⟨![456, 1200, 1944], 1⟩, ⟨![456, 1173, 1971], 1⟩, ⟨![501, 1128, 1971], 1⟩, ⟨![558, 1128, 1914], 1⟩, ⟨![486, 1200, 1914], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨8, 0⟩, ⟨5, 0⟩], ⟨9648, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1656, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨17, 0⟩], ⟨25872, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨49, by decide⟩],
    158456306148285552795474931968⟩,
  ⟨⟨⟨![1413, 3429, 5958], 3⟩, [⟨![456, 1128, 2016], 1⟩, ⟨![456, 1173, 1971], 1⟩, ⟨![501, 1128, 1971], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨50, by decide⟩],
    158456306148285552795441377536⟩,
  ⟨⟨⟨![1941, 4011, 4848], 3⟩, [⟨![660, 1350, 1590], 1⟩, ⟨![660, 1311, 1629], 1⟩, ⟨![621, 1350, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨51, by decide⟩],
    158456306143673866794160296704⟩,
  ⟨⟨⟨![2505, 5265, 6630], 4⟩, [⟨![660, 1311, 1629], 1⟩, ⟨![621, 1350, 1629], 1⟩, ⟨![564, 1350, 1686], 1⟩, ⟨![660, 1254, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 13⟩, ⟨0, 32⟩], ⟨0, 50532⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨53, by decide⟩],
    158456306143673866785570362112⟩,
  ⟨⟨⟨![3048, 6354, 8598], 5⟩, [⟨![660, 1200, 1740], 1⟩, ⟨![657, 1200, 1743], 1⟩, ⟨![507, 1350, 1743], 1⟩, ⟨![564, 1350, 1686], 1⟩, ⟨![660, 1254, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 4, 3]], [
      ⟨⟨![⟨50, 0⟩, ⟨51, 0⟩], ⟨94200, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1860, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨16, 0⟩], ⟨35700, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨56, by decide⟩],
    158456306143673866781275394816⟩]

theorem w150D3Packet0002_checked : w150D3Packet0002.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0002_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0002) 51840000 115056 = true := by decide +kernel


end Goldbach.DS7.Finite
