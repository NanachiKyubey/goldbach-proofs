import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk051 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8971, 9493, 9611, 9974, 10601, 16150], 18⟩, [⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 9, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 2, 9, 5], ![0, 6, 7, 2, 9, 10], ![0, 6, 1, 2, 4, 5], ![0, 6, 11, 1, 2, 5], ![0, 6, 11, 2, 9, 5], ![0, 6, 11, 2, 9, 10], ![0, 12, 2, 3, 4, 5], ![0, 12, 7, 4, 8, 9], ![0, 12, 7, 4, 9, 5], ![0, 12, 7, 2, 4, 5], ![0, 12, 7, 2, 9, 5], ![0, 12, 7, 2, 9, 10], ![0, 12, 13, 3, 4, 5], ![0, 12, 13, 4, 8, 9], ![0, 12, 13, 4, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩], ⟨726, 0⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 154⟩, ⟨0, 259⟩, ⟨259, 0⟩, ⟨814, 0⟩, ⟨0, 154⟩], ⟨290708, 0⟩⟩, [1, 11], [2, 12]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 7⟩], ⟨13214, 0⟩⟩, [1, 2, 11, 12], [3, 13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨0, 7⟩], ⟨17176, 0⟩⟩, [1, 2, 11, 12], [4, 5, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨74, 0⟩, ⟨0, 14⟩], ⟨84444, 0⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨0, 14⟩], ⟨92368, 0⟩⟩, [1, 2, 3, 4, 5], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨566, 0⟩⟩, [3, 6, 13], [4, 5, 7, 8, 9, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨12452, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 60⟩, ⟨14, 0⟩], ⟨0, 76520⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 42560⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨65, 0⟩], ⟨58742, 0⟩⟩, [10], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 44⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [11, 12, 13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 48576⟩⟩, [17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [3, 4, 4, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [9, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [8, 8, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7], [10, 10, 7, 7, 7, 7, 7, 7, 7, 7, 7], [11, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 0, 0, 0, 0, 12, 12, 12], [2, 3, 4, 4, 13, 13, 13], [3, 4, 4, 13, 13, 13], [8, 8, 13, 13, 13], [9, 13, 13, 13], [13, 13, 13], [14, 14], [15], []],
    [VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨22, by decide⟩],
    95361242991177196069583310667861552377468935467158581198099977778004967254133471675678720⟩]

theorem geometryD6Chunk051_checked :
    geometryD6Chunk051.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk052 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9193, 9581, 9676, 9918, 10453, 15979], 18⟩, [⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 5, 7], ![0, 1, 6, 4, 8, 7], ![0, 1, 6, 9, 3, 4], ![0, 1, 6, 9, 4, 8], ![0, 1, 10, 6, 5, 7], ![0, 11, 2, 3, 4, 5], ![0, 12, 6, 3, 4, 5], ![0, 12, 6, 4, 5, 7], ![0, 12, 6, 4, 8, 7], ![0, 12, 6, 9, 3, 4], ![0, 12, 6, 9, 4, 8], ![0, 12, 11, 3, 4, 5], ![0, 12, 11, 4, 5, 7], ![0, 12, 11, 4, 8, 7], ![0, 12, 11, 13, 8, 7]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 71760⟩⟩, [0], [6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨47344, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 102⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 97152⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨0, 518⟩, ⟨1887, 0⟩, ⟨0, 851⟩, ⟨616, 0⟩], ⟨680064, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 97152⟩⟩, [1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨98, 0⟩, ⟨765, 0⟩, ⟨0, 345⟩, ⟨616, 0⟩], ⟨680064, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨51, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 11], [5, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 566⟩⟩, [8, 13], [9, 10, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [8], [11, 12]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨7532, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 74⟩], ⟨0, 34352⟩⟩, [8, 9, 10, 11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨15848, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 9252⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨30, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 17176⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [8, 8, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [10, 10, 10, 10, 10, 10, 10, 10, 10], [11, 11, 12, 12, 13, 14, 14, 14], [15, 16, 16, 13, 14, 14, 14], [16, 16, 13, 14, 14, 14], [9, 13, 14, 14, 14], [13, 14, 14, 14], [11, 11, 11], [17, 18], [18], []],
    [VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨5, by decide⟩],
    95361242991177196069576570681194764717520268713386826290431568491899332111013195789893632⟩]

theorem geometryD6Chunk052_checked :
    geometryD6Chunk052.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk053 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6628, 7234, 7728, 7840, 8472, 12498], 14⟩, [⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 7, 8], ![0, 6, 2, 3, 8, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 3, 4, 5], ![0, 6, 10, 3, 4, 5], ![0, 6, 10, 4, 8, 5], ![0, 6, 10, 4, 11, 8], ![0, 6, 10, 3, 7, 8], ![0, 6, 10, 3, 8, 5], ![0, 12, 1, 2, 4, 5], ![0, 12, 13, 4, 8, 5], ![0, 12, 13, 4, 11, 8], ![0, 12, 13, 1, 4, 5], ![0, 12, 6, 4, 8, 5], ![0, 12, 6, 4, 11, 8], ![0, 12, 6, 2, 8, 5], ![0, 12, 6, 2, 8, 9], ![0, 12, 6, 2, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [0, 10], [1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 32924⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 15700⟩⟩, [1, 8], [2, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 1030⟩⟩, [1, 2, 3, 16, 17], [4, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨15456, 0⟩⟩, [1, 2, 3], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨29876, 0⟩⟩, [4], [5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨7, 0⟩], ⟨0, 16462⟩⟩, [5, 10], [6, 7, 11, 12, 13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1030, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 814⟩, ⟨154, 0⟩], ⟨0, 410884⟩⟩, [6, 14], [7, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨0, 7⟩], ⟨23672, 0⟩⟩, [6, 7, 14, 15], [8, 9, 16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 62496⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ⟨31400, 0⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 7⟩], ⟨16462, 0⟩⟩, [14, 15], [18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩, ⟨0, 0⟩], ⟨15700, 0⟩⟩, [16], [17]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [3, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 9, 9, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 8, 0, 0, 0, 0, 0], [12, 13, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [10, 11, 11, 15], [11, 11, 15], [16, 4], [4], []],
    [VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨24, by decide⟩],
    95361242991177196069583310757850082855972390897508458369205083519248334905968770940928000⟩]

theorem geometryD6Chunk053_checked :
    geometryD6Chunk053.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk054 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6271, 6895, 7134, 7302, 7753, 11445], 13⟩, [⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 7, 8], ![0, 6, 2, 3, 8, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 1, 2, 3, 5], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 3, 7, 8], ![0, 10, 11, 3, 8, 5], ![0, 10, 11, 4, 12, 8], ![0, 10, 11, 4, 8, 5], ![0, 10, 2, 3, 7, 8], ![0, 10, 2, 3, 8, 5], ![0, 10, 2, 7, 8, 9], ![0, 10, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0, 5], [1, 2, 3, 4, 6, 7]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨0, 28140⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 14⟩], ⟨1712, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨14, 0⟩], ⟨0, 42560⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨35672, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨0, 20608⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩], ⟨0, 5486⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 37408⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 29876⟩⟩, [5, 6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 4724⟩⟩, [6, 10], [7, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨7, 0⟩], ⟨0, 1720⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 154⟩, ⟨0, 259⟩, ⟨0, 0⟩, ⟨555, 0⟩, ⟨0, 154⟩], ⟨4772, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [10, 11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 6, 6, 7, 7, 7, 8], [9, 10, 10, 7, 7, 7, 8], [10, 10, 7, 7, 7, 8], [11, 7, 7, 7, 8], [7, 7, 7, 8], [9, 12, 13], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk017 massD6Chunk017_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨7, by decide⟩],
    95361242991177196069583310655006048023397013262822884459370676957827343303871128993267712⟩]

theorem geometryD6Chunk054_checked :
    geometryD6Chunk054.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
