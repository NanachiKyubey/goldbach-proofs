import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part013
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0062 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3114, 3144, 3159, 3527, 3950, 4706], 6⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558722242144119921664113612578974233740634016930011724241465077875416319354419229491200⟩,
  ⟨⟨⟨![5787, 5895, 5949, 6239, 7172, 8558], 11⟩, [⟨![1077, 1077, 1077, 1077, 1320, 1572], 2⟩, ⟨![524, 524, 524, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩, ⟨![558, 558, 558, 558, 660, 708], 1⟩, ⟨![558, 558, 558, 558, 582, 786], 1⟩, ⟨![480, 558, 558, 558, 660, 786], 1⟩, ⟨![519, 519, 558, 558, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨55, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨73236, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 34⟩], ⟨0, 22440⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 16⟩, ⟨21, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558722242144119921657373625912186573791967263158256816573055791769781176234143343706112⟩,
  ⟨⟨⟨![2801, 2879, 3635, 3713, 3934, 4638], 6⟩, [⟨![456, 456, 621, 621, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨12, by decide⟩],
    161390602950985728260060282036213558722242144119921664113702567504712244089447105664324132087433142389625750965211627520⟩]

theorem w150D6Packet0062_fast : w150D6Packet0062.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0062_checked : w150D6Packet0062.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0062_fast

theorem w150D6Packet0062_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0062) 32651735040000000000000 270672597000 = true := by decide +kernel

def w150D6Packet0063 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5357, 5489, 6341, 6695, 7168, 8550], 11⟩, [⟨![495, 495, 582, 621, 621, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![456, 456, 582, 660, 660, 786], 1⟩, ⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 534, 582, 582, 660, 786], 1⟩, ⟨![482, 482, 608, 608, 634, 786], 1⟩, ⟨![495, 495, 582, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 1, 2, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 10, 5]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 8⟩, ⟨13, 0⟩, ⟨5, 0⟩, ⟨13, 0⟩], ⟨10824, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨28680, 0⟩⟩, [0], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2232, 0⟩⟩, [1], [2, 3, 4, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨30, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨55404, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 9⟩], ⟨0, 29016⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 9⟩], ⟨0, 29016⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0077 w150MassD6Chunk0077_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723469879668711812420090414297680871721398023653323263967232⟩]

theorem w150D6Packet0063_fast : w150D6Packet0063.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0063_checked : w150D6Packet0063.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0063_fast

theorem w150D6Packet0063_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0063) 32651735040000000000000 424466811000 = true := by decide +kernel

def w150D6Packet0064 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5107, 5191, 5380, 5927, 6563, 7832], 10⟩, [⟨![519, 519, 519, 597, 660, 786], 1⟩, ⟨![507, 507, 531, 609, 660, 786], 1⟩, ⟨![516, 516, 540, 600, 660, 768], 1⟩, ⟨![507, 507, 558, 609, 633, 786], 1⟩, ⟨![480, 534, 558, 582, 660, 786], 1⟩, ⟨![507, 507, 558, 582, 660, 786], 1⟩, ⟨![524, 524, 524, 592, 660, 776], 1⟩, ⟨![524, 524, 524, 592, 650, 786], 1⟩, ⟨![504, 534, 534, 582, 660, 786], 1⟩, ⟨![519, 519, 534, 582, 660, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨8, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨3576, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 30192⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 18972⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0078 w150MassD6Chunk0078_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558722242144119921664113599723469879668711812594314985512164257697792369092076547080192⟩]

theorem w150D6Packet0064_fast : w150D6Packet0064.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0064_checked : w150D6Packet0064.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0064_fast

theorem w150D6Packet0064_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0064) 32651735040000000000000 8305594200 = true := by decide +kernel


end Goldbach.DS7.Finite
