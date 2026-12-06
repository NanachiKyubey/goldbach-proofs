import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03
import Goldbach.DoubleSieve6Data225MassD6Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk066 : List (ChamberPacket 5) := [
  ⟨⟨⟨![13654, 14080, 14404, 15184, 19153, 24325], 28⟩, [⟨![1466, 1466, 1466, 1698, 1920, 2784], 3⟩, ⟨![508, 508, 508, 508, 640, 928], 1⟩, ⟨![508, 508, 508, 508, 784, 784], 1⟩, ⟨![1392, 1568, 1568, 1568, 2264, 2440], 3⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 501, 501, 566, 733, 835], 1⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![1466, 1466, 1466, 1698, 2236, 2468], 3⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 2, 9, 4, 10, 5], ![0, 2, 9, 4, 10, 11], ![0, 2, 9, 3, 4, 5], ![0, 2, 12, 9, 10, 11], ![0, 13, 14, 15, 8, 4], ![0, 13, 14, 15, 4, 11], ![0, 13, 14, 7, 8, 4], ![0, 13, 14, 7, 4, 5], ![0, 13, 14, 4, 10, 5], ![0, 13, 14, 4, 10, 11], ![0, 13, 6, 7, 8, 4], ![0, 13, 6, 7, 4, 5], ![0, 13, 6, 3, 4, 5], ![0, 13, 9, 4, 10, 5], ![0, 13, 9, 4, 10, 11], ![0, 13, 9, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨72, 0⟩, ⟨57, 0⟩, ⟨43, 0⟩, ⟨0, 22⟩], ⟨73296, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 21⟩, ⟨137, 0⟩, ⟨58, 0⟩], ⟨104400, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨116, 0⟩, ⟨79, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨22, 0⟩], ⟨0, 73296⟩⟩, [1, 10, 14], [2, 11, 15]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 29⟩, ⟨0, 57⟩, ⟨0, 43⟩, ⟨22, 0⟩], ⟨0, 73296⟩⟩, [1, 2, 14, 15], [3, 16]⟩,
      ⟨⟨![⟨5135, 0⟩, ⟨0, 4029⟩, ⟨0, 1883⟩, ⟨5069, 0⟩, ⟨2146, 0⟩], ⟨3862800, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 5135⟩, ⟨5135, 0⟩, ⟨777, 0⟩, ⟨0, 5069⟩, ⟨0, 2146⟩], ⟨0, 3862800⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4582⟩, ⟨0, 3509⟩, ⟨0, 33⟩, ⟨1073, 0⟩], ⟨0, 3285760⟩⟩, [4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨158, 0⟩, ⟨121, 0⟩, ⟨121, 0⟩, ⟨0, 37⟩], ⟨181144, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨1, 0⟩], ⟨4936, 0⟩⟩, [8, 10, 11], [9, 12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 181888⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 121⟩, ⟨37, 0⟩], ⟨0, 181144⟩⟩, [8, 9], [12, 13]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 51⟩, ⟨0, 79⟩, ⟨0, 153⟩, ⟨0, 0⟩], ⟨0, 181888⟩⟩, [8, 9, 10, 11, 12, 13, 17, 18], [14, 15, 16, 19]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 65⟩, ⟨0, 121⟩, ⟨0, 121⟩, ⟨37, 0⟩], ⟨0, 181144⟩⟩, [8, 9, 10, 11, 12, 13], [17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨153, 0⟩, ⟨0, 0⟩], ⟨181888, 0⟩⟩, [12, 17], [13, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨172, 0⟩, ⟨65, 0⟩], ⟨138952, 0⟩⟩, [14, 15, 16], [17, 18, 19]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [4, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13], [10, 10, 11, 11, 12, 12, 12, 13, 13, 13], [3, 9, 9, 12, 12, 12, 13, 13, 13], [9, 9, 12, 12, 12, 13, 13, 13], [14, 12, 12, 12, 13, 13, 13], [12, 12, 12, 13, 13, 13], [3, 4, 15, 15, 15], [4, 15, 15, 15], [15, 15, 15], [14, 12], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk024 massD6Chunk024_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk025 massD6Chunk025_checked ⟨12, by decide⟩],
    95361242991177196069583310771132417868086280466674121921936288453247450071756615897317376⟩]

theorem geometryD6Chunk066_checked :
    geometryD6Chunk066.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk067 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9868, 10192, 10678, 10976, 13279, 17007], 20⟩, [⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 464, 538, 566, 696, 872], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 464, 552, 552, 696, 872], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 4], ![0, 1, 8, 3, 7, 4], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 10, 13, 2, 5], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 7, 4], ![0, 9, 14, 13, 12, 5], ![0, 9, 14, 13, 2, 5], ![0, 9, 14, 2, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 3, 7, 4], ![0, 15, 8, 3, 7, 4], ![0, 15, 9, 10, 11, 4], ![0, 15, 9, 10, 7, 4], ![0, 15, 9, 3, 7, 4]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [0, 4, 5, 6, 7, 8, 9, 13], [1, 10, 11, 12, 14]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0, 1, 13, 14], [2, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 11⟩], ⟨0, 59000⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨43, 0⟩, ⟨0, 7⟩], ⟨15700, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨25, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨11, 0⟩], ⟨59000, 0⟩⟩, [4, 6, 7, 10, 11, 12], [5, 8, 9, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 58⟩, ⟨0, 0⟩], ⟨0, 46856⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨617, 0⟩, ⟨0, 308⟩, ⟨0, 98⟩, ⟨0, 406⟩, ⟨407, 0⟩], ⟨121336, 0⟩⟩, [4, 5], [8, 9]⟩,
      ⟨⟨![⟨617, 0⟩, ⟨0, 308⟩, ⟨1332, 0⟩, ⟨1024, 0⟩, ⟨407, 0⟩], ⟨1700056, 0⟩⟩, [4, 5, 6, 7, 8, 9], [13, 14, 15]⟩,
      ⟨⟨![⟨18, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨12144, 0⟩⟩, [6, 10], [7, 11]⟩,
      ⟨⟨![⟨1233, 0⟩, ⟨0, 308⟩, ⟨518, 0⟩, ⟨2146, 0⟩, ⟨407, 0⟩], ⟨2183000, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨0, 14⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨22, 0⟩], ⟨96048, 0⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 130⟩, ⟨0, 158⟩, ⟨0, 37⟩], ⟨0, 228272⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨40848, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 28⟩, ⟨130, 0⟩, ⟨130, 0⟩, ⟨37, 0⟩], ⟨184368, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4], [5, 6, 6, 7, 7, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [6, 6, 7, 7, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [9, 5, 5, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [5, 5, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [10, 0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [0, 0, 0, 8, 8, 8, 2, 2, 2, 2], [9, 11, 5, 5, 5, 2, 2, 2, 2], [11, 5, 5, 5, 2, 2, 2, 2], [5, 5, 5, 2, 2, 2, 2], [0, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 2], [12, 12, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk026 massD6Chunk026_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨8, by decide⟩],
    95361242991177196069583310770705574950079986174733288241158167136952489906318136154521600⟩]

theorem geometryD6Chunk067_checked :
    geometryD6Chunk067.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk068 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8344, 9011, 9087, 9450, 12578, 12730], 17⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 538, 538, 566, 724, 770], 1⟩, ⟨![1438, 1568, 1568, 1698, 2264, 2264], 3⟩, ⟨![487, 515, 538, 566, 747, 747], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 538, 538, 566, 747, 747], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 1, 7, 6, 5], ![0, 10, 1, 8, 7, 6], ![0, 10, 1, 8, 9, 6], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 74⟩, ⟨28, 0⟩], ⟨0, 35472⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨56, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨19, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨36288, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨35696, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨21, 0⟩, ⟨0, 7⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨296, 0⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨51, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨72352, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [2, 2, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk027 massD6Chunk027_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk028 massD6Chunk028_checked ⟨1, by decide⟩],
    95361242991177196069583310667861540117501685491997337557214158876704317533916833043709952⟩]

theorem geometryD6Chunk068_checked :
    geometryD6Chunk068.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
