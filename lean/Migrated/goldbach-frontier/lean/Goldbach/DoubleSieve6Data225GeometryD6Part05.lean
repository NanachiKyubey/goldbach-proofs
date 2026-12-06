import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk021 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8683, 8977, 9139, 9470, 9858, 18673], 18⟩, [⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 37⟩, ⟨79, 0⟩], ⟨48688, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨72, 0⟩], ⟨75304, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨7, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩], ⟨53352, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨11, by decide⟩],
    95361243009696693341976569776690207655021689146355089160630022501056516414994756996694016⟩,
  ⟨⟨⟨![5765, 5962, 6188, 6385, 6750, 12150], 12⟩, [⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 6, 4, 5], ![0, 1, 3, 6, 7, 5], ![0, 1, 3, 8, 6, 7], ![0, 3, 9, 6, 4, 5], ![0, 3, 9, 6, 7, 5], ![0, 3, 9, 10, 7, 5], ![0, 3, 8, 9, 10, 7], ![0, 3, 8, 9, 6, 7], ![0, 3, 8, 9, 10, 11]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨45024, 0⟩⟩, [1, 2, 4, 5, 6], [3, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨4784, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨45024, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 3, 3, 3], [4, 3, 3, 3], [3, 3, 3], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨21, by decide⟩],
    95361243009696693341976569776690207655015841712558072842997405950945009211592657223024640⟩]

theorem geometryD6Chunk021_checked :
    geometryD6Chunk021.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk022 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11756, 11846, 12026, 12814, 13342, 24616], 24⟩, [⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 2, 7, 9], ![0, 10, 11, 7, 6, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 12, 13, 1, 8, 9], ![0, 12, 11, 7, 6, 5], ![0, 12, 1, 8, 7, 6], ![0, 12, 1, 8, 7, 9], ![0, 12, 1, 7, 6, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0, 1, 3], [2, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨59136, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨46, 0⟩], ⟨59136, 0⟩⟩, [3, 4, 12], [5, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨58, 0⟩], ⟨53352, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨79, 0⟩, ⟨42, 0⟩], ⟨141040, 0⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 58⟩], ⟨0, 53352⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 79⟩, ⟨0, 130⟩], ⟨0, 190848⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨0, 46⟩], ⟨0, 59136⟩⟩, [10], [12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3136, 0⟩⟩, [11], [12, 13, 14]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 37⟩, ⟨0, 46⟩], ⟨0, 59136⟩⟩, [12, 13], [14]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 3, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4], [6, 6, 6, 7, 7, 7, 7, 7], [8, 9, 7, 7, 7, 7, 7], [9, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7], [10, 11, 11, 11], [12, 12, 12], [5, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨36, by decide⟩],
    95361243009696693341976569776690207655021687719107396454670220670933061229837214157897728⟩]

theorem geometryD6Chunk022_checked :
    geometryD6Chunk022.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk023 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10200, 10413, 10700, 10950, 11440, 21897], 21⟩, [⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨93, 0⟩, ⟨0, 37⟩, ⟨93, 0⟩, ⟨130, 0⟩], ⟨128656, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 29⟩], ⟨0, 26676⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 65⟩], ⟨0, 64328⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 93⟩, ⟨0, 130⟩], ⟨0, 128656⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨41, by decide⟩],
    95361243009696693341976569776690207655021689235558069954751247416599161276186706317410304⟩,
  ⟨⟨⟨![4860, 4916, 5216, 5272, 5632, 10104], 10⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩, ⟨![501, 501, 501, 501, 566, 1030], 1⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 3, 9]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 60⟩], ⟨0, 18896⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨30912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk006 massD6Chunk006_checked ⟨46, by decide⟩],
    95361243009696693341976569776690207654922305607768895056232370122860092917949306714980352⟩]

theorem geometryD6Chunk023_checked :
    geometryD6Chunk023.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
