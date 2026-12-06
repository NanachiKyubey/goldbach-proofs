import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part25

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk270 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6982, 7156, 7494, 7647, 7953, 9568], 13⟩, [⟨![552, 552, 566, 566, 566, 798], 1⟩, ⟨![552, 552, 600, 600, 600, 696], 1⟩, ⟨![538, 566, 600, 600, 600, 696], 1⟩, ⟨![538, 566, 566, 617, 617, 696], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![552, 552, 566, 617, 617, 696], 1⟩, ⟨![552, 552, 566, 566, 668, 696], 1⟩, ⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 6], ![0, 1, 3, 6, 8, 7], ![0, 1, 9, 3, 4, 7], ![0, 1, 9, 3, 8, 7], ![0, 1, 9, 10, 4, 7], ![0, 11, 2, 3, 4, 5], ![0, 11, 3, 4, 6, 7], ![0, 11, 3, 4, 5, 6], ![0, 11, 3, 6, 8, 7], ![0, 11, 12, 6, 8, 7]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 72⟩, ⟨0, 14⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨0, 51336⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 14⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨0, 28152⟩⟩, [0], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨16266, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 58⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 68904⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩, ⟨28, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨7, 0⟩, ⟨7, 0⟩], ⟨28152, 0⟩⟩, [1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 56304⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨28152, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1670⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨45936, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 144⟩, ⟨14, 0⟩, ⟨0, 14⟩], ⟨0, 137808⟩⟩, [8, 9], [10]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 116⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 137808⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 5, 6, 6, 6, 2, 3, 3, 3, 3], [5, 6, 6, 6, 2, 3, 3, 3, 3], [6, 6, 6, 2, 3, 3, 3, 3], [7, 8, 2, 3, 3, 3, 3], [8, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [9, 9, 9, 9], [10, 11, 12], [11, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk194 massD6Chunk194_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨5, by decide⟩],
    95360024080275579824769272761292501515230515086940406471555943975824562032392387484975104⟩,
  ⟨⟨⟨![3270, 3382, 3702, 3730, 3744, 3772], 6⟩, [⟨![538, 566, 624, 624, 624, 624], 1⟩, ⟨![538, 566, 617, 617, 617, 645], 1⟩, ⟨![566, 566, 617, 617, 617, 617], 1⟩, ⟨![552, 552, 624, 624, 624, 624], 1⟩, ⟨![538, 566, 603, 631, 631, 631], 1⟩, ⟨![538, 566, 617, 617, 631, 631], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk195 massD6Chunk195_checked ⟨6, by decide⟩],
    95360024080275578941345740372087782520108068305903100204857978506355697499403896861229056⟩]

theorem geometryD6Chunk270_checked :
    geometryD6Chunk270.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
