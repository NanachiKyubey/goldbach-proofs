import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk231 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6627, 7285, 8112, 8633, 8757, 10986], 14⟩, [⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 11, 10], ![0, 6, 7, 12, 11, 10], ![0, 6, 13, 12, 11, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82448⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [0], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1036⟩, ⟨0, 1887⟩, ⟨0, 1680⟩, ⟨0, 851⟩, ⟨0, 851⟩], ⟨0, 3520752⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 32640⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1887⟩, ⟨0, 1680⟩, ⟨0, 851⟩, ⟨185, 0⟩], ⟨0, 2377008⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 629⟩, ⟨0, 560⟩, ⟨0, 111⟩, ⟨0, 111⟩], ⟨0, 792336⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 1728⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 51⟩], ⟨0, 1728⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨54576, 0⟩⟩, [5, 6, 7], [8]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨0, by decide⟩],
    95360024080275579828435878164170835065862905024725560373948488881334854768852329820061696⟩]

theorem geometryD6Chunk231_checked :
    geometryD6Chunk231.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk232 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5795, 6270, 6888, 7136, 7316, 9795], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 28⟩, ⟨0, 88⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 121176⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 44⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨0, 32436⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16218⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 90264⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 90264⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨10, by decide⟩],
    95360024080275579828435878164170835065862905024899784945162972267311249114291083103174656⟩,
  ⟨⟨⟨![2807, 3350, 3725, 3771, 3794, 4153], 6⟩, [⟨![464, 566, 640, 640, 640, 650], 1⟩, ⟨![464, 520, 640, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 617, 719], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 640, 696], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨11, by decide⟩],
    95360024080275579828220198590821075744031872494625579546817858080271539062256864243744768⟩,
  ⟨⟨⟨![2807, 3350, 3679, 3725, 3794, 4245], 6⟩, [⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![464, 520, 640, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 617, 719], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 640, 696], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨12, by decide⟩],
    95360024080275579828220198590833629947502645856153251125664273413103743764138593058029568⟩]

theorem geometryD6Chunk232_checked :
    geometryD6Chunk232.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk233 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6551, 7720, 8174, 8740, 8850, 10365], 14⟩, [⟨![464, 566, 566, 640, 640, 724], 1⟩, ⟨![464, 520, 640, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 617, 719], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 594, 640, 742], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![464, 566, 566, 617, 617, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![0, 11, 1, 2, 3, 4], ![0, 11, 7, 8, 9, 10], ![0, 11, 12, 1, 3, 4], ![0, 11, 12, 13, 1, 4], ![0, 11, 12, 13, 7, 10], ![0, 11, 12, 13, 7, 1], ![0, 11, 12, 7, 8, 10]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2904⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨192, 0⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 79⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [2, 4], [3, 8]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 10296⟩⟩, [2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨31104, 0⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨0, 33960⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1132⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 33960⟩⟩, [5], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 18112⟩⟩, [5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨18112, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2], [3, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5], [6, 6, 6, 3], [7, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk156 massD6Chunk156_checked ⟨21, by decide⟩],
    95360024080275579828220198590833629947505568859427912931500680744083550102509771332517888⟩]

theorem geometryD6Chunk233_checked :
    geometryD6Chunk233.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
