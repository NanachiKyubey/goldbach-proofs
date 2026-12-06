import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part07

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk118 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7878, 7970, 8470, 8786, 9148, 15348], 16⟩, [⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨37, 0⟩], ⟨0, 3056⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨51, 0⟩], ⟨18896, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨79, 0⟩], ⟨49808, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨18, by decide⟩],
    95361242991169959064005978508491614816667438719830957501396614215949890818415459131457536⟩]

theorem geometryD6Chunk118_checked :
    geometryD6Chunk118.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk119 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11803, 12256, 12562, 12998, 13842, 22939], 24⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 7, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 2, 7, 8, 6], ![0, 1, 9, 2, 7, 8], ![0, 1, 9, 7, 6, 5], ![0, 1, 9, 7, 8, 6], ![0, 1, 9, 10, 6, 5], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 4, 7, 5], ![0, 11, 2, 7, 6, 5], ![0, 11, 2, 7, 8, 6], ![0, 11, 4, 7, 5, 12], ![0, 11, 13, 3, 4, 5], ![0, 11, 13, 3, 6, 5], ![0, 11, 13, 4, 5, 12], ![0, 9, 11, 2, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [0, 9, 15], [1, 10, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨4058, 0⟩⟩, [0, 1, 9, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 585⟩, ⟨2405, 0⟩, ⟨3256, 0⟩, ⟨0, 644⟩], ⟨2366384, 0⟩⟩, [0, 1, 9, 10], [3, 4, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17], [5, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [0, 1, 2, 3, 4], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1002⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [2, 11], [3, 4, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 585⟩, ⟨3049, 0⟩, ⟨3256, 0⟩, ⟨0, 0⟩], ⟨3077360, 0⟩⟩, [3, 12], [4, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 566⟩⟩, [5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩], ⟨0, 18896⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 23⟩], ⟨0, 71034⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨0, 1495⟩, ⟨0, 910⟩, ⟨0, 2405⟩, ⟨0, 3256⟩, ⟨0, 851⟩], ⟨0, 4710544⟩⟩, [9, 10, 11, 12, 13], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 4058⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 66976⟩⟩, [15, 16], [17]⟩]⟩,
    [[0, 1, 2, 2, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [1, 2, 2, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [7, 7, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [8, 3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [3, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [9, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [10, 11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [11, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [5, 5, 5, 5, 5, 5, 5, 5, 5, 6], [0, 1, 2, 2, 12, 13, 13, 13, 3], [1, 2, 2, 12, 13, 13, 13, 3], [7, 7, 12, 13, 13, 13, 3], [8, 12, 13, 13, 13, 3], [12, 13, 13, 13, 3], [14, 14, 14, 3], [0, 15, 3], [15, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk056 massD6Chunk056_checked ⟨37, by decide⟩],
    95361242991169959064005978508893349303786943462686934612632732567361582939019753224667136⟩]

theorem geometryD6Chunk119_checked :
    geometryD6Chunk119.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
