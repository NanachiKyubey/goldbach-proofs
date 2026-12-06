import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part26

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk289 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11916, 12975, 13223, 13590, 13669, 13827], 22⟩, [⟨![2830, 3034, 3034, 3034, 3034, 3034], 5⟩, ⟨![566, 600, 600, 600, 600, 634], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![538, 566, 617, 617, 631, 631], 1⟩, ⟨![2616, 2904, 2904, 3192, 3192, 3192], 5⟩, ⟨![504, 600, 600, 600, 648, 648], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![1132, 1183, 1183, 1234, 1234, 1234], 2⟩, ⟨![566, 600, 600, 600, 617, 617], 1⟩, ⟨![538, 566, 624, 624, 624, 624], 1⟩, ⟨![480, 624, 624, 624, 624, 624], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 9, 7, 10], ![0, 1, 8, 9, 6, 7], ![0, 11, 3, 8, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 7, 5], ![0, 12, 2, 6, 4, 5], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨102, 0⟩], ⟨0, 0⟩⟩, [0, 9], [1, 2, 10, 11]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨28866, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨0, 28⟩, ⟨0, 79⟩, ⟨0, 79⟩, ⟨186, 0⟩], ⟨81504, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3034, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨121, 0⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 0⟩], ⟨253296, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 0⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨566, 0⟩⟩, [3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 144⟩, ⟨0, 0⟩, ⟨107, 0⟩, ⟨181, 0⟩, ⟨0, 288⟩], ⟨0, 81504⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨0, 0⟩, ⟨0, 107⟩, ⟨0, 79⟩, ⟨186, 0⟩], ⟨81504, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨31, 0⟩, ⟨0, 31⟩], ⟨0, 13584⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨35, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 7628⟩⟩, [8], [9, 10, 11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨23, 0⟩, ⟨116, 0⟩, ⟨116, 0⟩, ⟨0, 0⟩], ⟨183600, 0⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [5, 1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 6, 6, 3, 4, 4, 4, 4], [7, 8, 8, 3, 4, 4, 4, 4], [8, 8, 3, 4, 4, 4, 4], [9, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [10, 10, 10, 10], [0, 0, 11], [5, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨20, by decide⟩],
    95049197057519462289998626466996019495045283211654757881457688520797472813771063501520896⟩]

theorem geometryD6Chunk289_checked :
    geometryD6Chunk289.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk290 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10248, 11015, 11205, 11600, 12073, 12259], 19⟩, [⟨![538, 566, 566, 566, 682, 682], 1⟩, ⟨![566, 600, 600, 600, 600, 634], 1⟩, ⟨![504, 600, 600, 600, 600, 696], 1⟩, ⟨![2616, 2904, 2904, 3192, 3192, 3192], 5⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![538, 566, 617, 617, 631, 631], 1⟩, ⟨![504, 600, 600, 600, 648, 648], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![1132, 1183, 1183, 1234, 1234, 1234], 2⟩, ⟨![566, 600, 600, 600, 617, 617], 1⟩, ⟨![566, 566, 566, 566, 668, 668], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 566, 594, 668, 668], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 3, 6], ![0, 1, 8, 9, 6, 10], ![0, 1, 7, 8, 4, 5], ![0, 11, 1, 8, 9, 10], ![0, 12, 1, 2, 3, 4], ![0, 12, 1, 2, 7, 4], ![0, 12, 1, 8, 3, 4], ![0, 12, 1, 8, 9, 3], ![0, 12, 1, 7, 8, 4], ![0, 12, 11, 1, 8, 9], ![0, 12, 11, 13, 3, 4], ![0, 12, 11, 8, 3, 4], ![0, 12, 11, 8, 9, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨72, 0⟩, ⟨44, 0⟩, ⟨7, 0⟩, ⟨51, 0⟩], ⟨104400, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 48⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 69600⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨48, 0⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨62, 0⟩], ⟨130368, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1222, 0⟩⟩, [0, 1, 2, 9, 10], [7, 13]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨3666, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [8, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 51⟩], ⟨0, 104400⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨288, 0⟩, ⟨181, 0⟩, ⟨107, 0⟩, ⟨288, 0⟩], ⟨599904, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨144, 0⟩, ⟨172, 0⟩, ⟨65, 0⟩, ⟨93, 0⟩, ⟨186, 0⟩], ⟨391104, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4166⟩⟩, [3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨86, 0⟩, ⟨86, 0⟩, ⟨0, 7⟩, ⟨93, 0⟩], ⟨195552, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4166⟩⟩, [8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨65, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2448, 0⟩, ⟨0, 1148⟩, ⟨0, 2015⟩, ⟨1147, 0⟩, ⟨0, 0⟩], ⟨175968, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [9, 10, 11, 12, 13], [15, 16, 17]⟩,
      ⟨⟨![⟨2448, 0⟩, ⟨0, 672⟩, ⟨0, 2491⟩, ⟨1147, 0⟩, ⟨0, 0⟩], ⟨175968, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨14, 0⟩, ⟨65, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 3666⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 566⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨116, 0⟩, ⟨65, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨81504, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨144, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨81504, 0⟩⟩, [16], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [1, 2, 2, 2, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [2, 2, 2, 2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 7, 7, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [7, 7, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [9, 8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [8, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 12, 12, 3, 4, 13, 13, 13], [12, 12, 3, 4, 13, 13, 13], [14, 15, 4, 13, 13, 13], [15, 4, 13, 13, 13], [4, 13, 13, 13], [16, 16, 16], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk205 massD6Chunk205_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk206 massD6Chunk206_checked ⟨9, by decide⟩],
    95049197057519462289998626467008573698516056573182429460304103853629677515652792315805696⟩]

theorem geometryD6Chunk290_checked :
    geometryD6Chunk290.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
