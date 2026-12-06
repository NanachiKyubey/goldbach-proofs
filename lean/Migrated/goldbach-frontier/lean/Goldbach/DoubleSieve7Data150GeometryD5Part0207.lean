import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0207 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4176, 5304, 5352, 6720, 7248], 8⟩, [⟨![570, 660, 672, 786, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨19, 0⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 456⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨12996, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨7, by decide⟩],
    14134775043854947337152145334630931113310365744251314611076872201173991424⟩,
  ⟨⟨⟨![2796, 3972, 4008, 5376, 5448], 6⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨228, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨9, by decide⟩],
    14134775043854947337152145334630931113310365754154834925359914400333430784⟩,
  ⟨⟨⟨![4140, 5328, 5352, 6708, 7272], 8⟩, [⟨![558, 672, 672, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![582, 660, 660, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨38076, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 12996⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨0, 1572⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨13, by decide⟩],
    14134775043854947337152145334630931113310365744251314906223651480619974656⟩,
  ⟨⟨⟨![3240, 4650, 4674, 6264, 6372], 7⟩, [⟨![456, 666, 666, 900, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 1, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨17, by decide⟩],
    14134775043854947337152145334630931113310365754154835220506693679779414016⟩]

theorem w150D5Packet0207_fast : w150D5Packet0207.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0207_checked : w150D5Packet0207.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0207_fast

theorem w150D5Packet0207_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0207) 96745881600000000 37573632 = true := by decide +kernel

def w150D5Packet0208 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4518, 5976, 6012, 7380, 8514], 9⟩, [⟨![582, 660, 660, 786, 912], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![570, 660, 672, 786, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 3], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 2⟩], ⟨9648, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨9648, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨15024, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 5376⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨3804, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨23, by decide⟩],
    14134775043854947337152145334630756888738502223758021658424646415295709184⟩,
  ⟨⟨⟨![5556, 7950, 7998, 10230, 11466], 12⟩, [⟨![456, 660, 660, 900, 924], 1⟩, ⟨![456, 672, 672, 888, 912], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![468, 660, 672, 888, 912], 1⟩, ⟨![480, 660, 660, 888, 912], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![456, 666, 666, 900, 912], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 5], ![0, 7, 8, 2, 4], ![0, 7, 1, 5, 6], ![0, 7, 9, 1, 6], ![0, 7, 9, 10, 6], ![0, 11, 2, 3, 4], ![0, 11, 8, 2, 4]], [
      ⟨⟨![⟨19, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨14904, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 9], [3, 4, 5, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3576, 0⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 4⟩], ⟨0, 37344⟩⟩, [0, 1, 2], [9, 10]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨14904, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨11784, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 23004⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2016, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 17⟩, ⟨0, 2⟩], ⟨0, 15252⟩⟩, [3, 4, 5], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨3576, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2676⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 3, 3], [4, 1, 1, 1, 2, 2, 2, 3, 3], [1, 1, 1, 2, 2, 2, 3, 3], [5, 6, 7, 7, 7, 8, 8], [6, 7, 7, 7, 8, 8], [7, 7, 7, 8, 8], [9, 9, 10, 10], [11, 10, 10], [10, 10], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨34, by decide⟩],
    14134775043854947337152145334630756888738502233661541972707688614455148544⟩,
  ⟨⟨⟨![3228, 4632, 4668, 5538, 7134], 7⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 660, 660, 810, 1014], 1⟩, ⟨![456, 660, 672, 798, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨456, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1242⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨37, by decide⟩],
    14134775043854947337152145334630669776452570473414895348808186081793015808⟩,
  ⟨⟨⟨![2328, 3312, 3324, 4512, 4524], 5⟩, [⟨![480, 660, 660, 900, 900], 1⟩, ⟨![468, 660, 660, 900, 912], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![456, 672, 672, 900, 900], 1⟩, ⟨![456, 660, 660, 912, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0149 w150MassD5Chunk0149_checked ⟨38, by decide⟩],
    14134775043854947337152133642617832466087020124676097637232035636596178944⟩]

theorem w150D5Packet0208_fast : w150D5Packet0208.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0208_checked : w150D5Packet0208.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0208_fast

theorem w150D5Packet0208_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0208) 96745881600000000 270231552 = true := by decide +kernel


end Goldbach.DS7.Finite
