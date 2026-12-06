import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk065 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11562, 12312, 12636, 13008, 16245, 20637], 24⟩, [⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 7, 5, 6], ![0, 9, 10, 5, 11, 6], ![0, 9, 10, 5, 11, 12], ![0, 9, 10, 7, 5, 6], ![0, 9, 8, 7, 5, 6], ![0, 13, 14, 3, 4, 5], ![0, 13, 14, 3, 5, 6], ![0, 13, 14, 5, 11, 6], ![0, 13, 14, 5, 11, 12], ![0, 13, 14, 15, 4, 5], ![0, 13, 14, 15, 5, 12], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 3, 5, 6], ![0, 13, 2, 7, 5, 6], ![0, 13, 10, 5, 11, 6], ![0, 13, 10, 5, 11, 12], ![0, 13, 10, 7, 5, 6]], [
      ⟨⟨![⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨0, 5872⟩⟩, [0, 8, 14], [1, 9, 15]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨0, 5872⟩⟩, [0, 1, 14, 15], [2, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨29, 0⟩, ⟨43, 0⟩, ⟨22, 0⟩], ⟨61552, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨1800, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨79968, 0⟩⟩, [4, 8, 9, 10, 17], [5, 11, 12, 13, 18]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 79968⟩⟩, [4, 5, 8, 9, 10, 11, 12, 13, 17, 18], [6, 14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 110504⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [8, 9, 12], [10, 11, 13]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩], ⟨0, 35320⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨35320, 0⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨172, 0⟩, ⟨65, 0⟩], ⟨138952, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [0, 9, 9, 5, 5, 6, 6, 6, 10, 10, 10], [9, 9, 5, 5, 6, 6, 6, 10, 10, 10], [5, 11, 11, 6, 6, 6, 10, 10, 10], [11, 11, 6, 6, 6, 10, 10, 10], [9, 6, 6, 6, 10, 10, 10], [6, 6, 6, 10, 10, 10], [0, 1, 12, 12, 12], [1, 12, 12, 12], [12, 12, 12], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk022 massD6Chunk022_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk023 massD6Chunk023_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨4, by decide⟩],
    95361242991177196069583310771107309461144733743618778764243457787583040654482359386636288⟩]

theorem geometryD6Chunk065_checked :
    geometryD6Chunk065.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
