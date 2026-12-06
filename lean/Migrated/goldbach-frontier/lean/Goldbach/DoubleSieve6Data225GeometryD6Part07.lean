import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk031 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3013, 3041, 3069, 3270, 3382, 5825], 6⟩, [⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨18, by decide⟩],
    95361243009696693341976569776689815312118555442265475316828053479339205797560110477737984⟩,
  ⟨⟨⟨![5962, 6188, 6385, 6582, 6750, 11333], 12⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨16800, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨60, 0⟩], ⟨33008, 0⟩⟩, [1, 2, 7, 8], [3, 9]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩], ⟨16800, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨60, 0⟩], ⟨33008, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨28, by decide⟩],
    95361243009696693341976569776262972394112261150324641636049932163044245632121630734942208⟩]

theorem geometryD6Chunk031_checked :
    geometryD6Chunk031.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk032 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9144, 9352, 9456, 9936, 10104, 16808], 18⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 3, 4], ![0, 10, 11, 2, 6, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨12452, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 15⟩], ⟨6252, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 56⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩], ⟨0, 25008⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩], ⟨25008, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 5⟩, ⟨37, 0⟩], ⟨0, 25008⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨51, 0⟩], ⟨74816, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨38, by decide⟩],
    95361243009696693341976569673418937561536883515639067726215525601623254030023988787281920⟩,
  ⟨⟨⟨![4696, 4902, 5202, 5464, 5632, 10104], 10⟩, [⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 5, 9]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩], ⟨0, 4784⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨4176, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨43, by decide⟩],
    95361243009696693341976569776690207655015796040631906252281212085793986827748292975132672⟩]

theorem geometryD6Chunk032_checked :
    geometryD6Chunk032.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk033 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8678, 8805, 9059, 9894, 10118, 18246], 18⟩, [⟨![1466, 1466, 1466, 1614, 1698, 3090], 3⟩, ⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 9, 5, 7], ![0, 10, 11, 3, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 5, 7]], [
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [0, 7], [1, 2, 8, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 79⟩], ⟨0, 31520⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨42, 0⟩], ⟨0, 9328⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨18288, 0⟩⟩, [1, 3, 8], [2, 4, 9]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨18288, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨23, 0⟩, ⟨0, 5⟩, ⟨37, 0⟩, ⟨0, 42⟩], ⟨9328, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 0], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨6, by decide⟩],
    95361243009696693341976569776690207655021642047181229863954026805782038845992849910005760⟩,
  ⟨⟨⟨![2826, 2854, 3214, 3270, 3382, 6054], 6⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 538, 566, 1030], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk010 massD6Chunk010_checked ⟨7, by decide⟩],
    95361243009696693341976569776690207654922259935842728465516176257709070534104942467088384⟩]

theorem geometryD6Chunk033_checked :
    geometryD6Chunk033.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
