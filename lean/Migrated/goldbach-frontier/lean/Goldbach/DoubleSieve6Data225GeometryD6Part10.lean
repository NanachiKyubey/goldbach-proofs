import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk046 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6783, 7065, 7728, 7840, 8250, 12734], 14⟩, [⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 4, 8, 9], ![0, 1, 3, 4, 5, 9], ![0, 1, 3, 6, 5, 9], ![0, 10, 3, 4, 8, 9], ![0, 10, 3, 4, 5, 9], ![0, 10, 3, 6, 5, 9], ![0, 10, 11, 6, 5, 9], ![0, 12, 13, 2, 4, 5], ![0, 12, 10, 3, 4, 5], ![0, 12, 10, 3, 6, 5], ![0, 12, 10, 11, 6, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 3, 6]], [
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 20942⟩⟩, [0, 3, 4], [1, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 5486⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨10972, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨3056, 0⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 41884⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 55912⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 27956⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30060, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 25000⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 8960⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 52864⟩⟩, [10], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨46, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨85120, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨0, 85120⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 420⟩, ⟨0, 1652⟩, ⟨1369, 0⟩, ⟨0, 1887⟩, ⟨0, 1036⟩], ⟨0, 1955968⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 420⟩, ⟨0, 420⟩, ⟨1369, 0⟩, ⟨0, 1887⟩, ⟨196, 0⟩], ⟨0, 595840⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [5, 0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [0, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4], [6, 7, 8, 9, 9, 9, 9, 9, 9, 9], [7, 8, 9, 9, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9], [10, 10, 10, 11, 11, 11], [12, 13, 14, 14, 14], [13, 14, 14, 14], [14, 14, 14], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨21, by decide⟩],
    95361242991177196069583310757850083622220161330452887548378597094402926715338332032729088⟩]

theorem geometryD6Chunk046_checked :
    geometryD6Chunk046.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk047 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5948, 6202, 6582, 6750, 6919, 10799], 12⟩, [⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 7, 6], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 4, 5, 9], ![0, 10, 11, 8, 3, 6], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 3, 6]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩], ⟨0, 13744⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨17168, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨20216, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨28, 0⟩], ⟨0, 27104⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 20216⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 762⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 37800⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [6, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨31, by decide⟩],
    95361242991177196069583310655006048789644783695767313638544190532981935113240690085068800⟩]

theorem geometryD6Chunk047_checked :
    geometryD6Chunk047.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk048 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6096, 6276, 6624, 6736, 6882, 10586], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 2, 3], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 15848⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨7, 0⟩], ⟨0, 762⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨28, 0⟩], ⟨49808, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨0, 14⟩], ⟨1524, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩], ⟨0, 9448⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨41, by decide⟩],
    95361242991177196069576570668339261129696116941995558730875781246876299970120414199283712⟩]

theorem geometryD6Chunk048_checked :
    geometryD6Chunk048.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk049 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9057, 9964, 10140, 10354, 11429, 17456], 19⟩, [⟨![1392, 1642, 1642, 1642, 1698, 2784], 3⟩, ⟨![464, 501, 501, 566, 640, 928], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1392, 1568, 1568, 1568, 1920, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 2, 6, 5, 7, 8], ![0, 2, 3, 5, 7, 8], ![0, 2, 3, 9, 7, 8], ![0, 2, 3, 9, 8, 10], ![0, 2, 3, 4, 5, 8], ![0, 2, 3, 4, 8, 10], ![0, 2, 11, 6, 7, 8], ![0, 2, 11, 9, 7, 8], ![0, 2, 11, 9, 8, 10], ![0, 1, 12, 11, 9, 10], ![0, 1, 2, 3, 4, 10], ![0, 1, 2, 3, 9, 10], ![0, 1, 2, 11, 9, 10]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2570, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 111⟩, ⟨28, 0⟩], ⟨0, 31914⟩⟩, [0], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨566, 0⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [1], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 97⟩, ⟨0, 0⟩, ⟨0, 111⟩, ⟨0, 111⟩, ⟨14, 0⟩], ⟨0, 158592⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨65, 0⟩], ⟨36790, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 3, 4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨74, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨39136, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨14, 0⟩, ⟨0, 51⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 30160⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨31588, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨6305, 0⟩, ⟨0, 0⟩, ⟨3108, 0⟩, ⟨11322, 0⟩, ⟨0, 910⟩], ⟨10308480, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨455, 0⟩, ⟨0, 777⟩, ⟨0, 777⟩, ⟨0, 5661⟩, ⟨455, 0⟩], ⟨0, 3480360⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 6305⟩, ⟨0, 1554⟩, ⟨0, 1554⟩, ⟨0, 11322⟩, ⟨910, 0⟩], ⟨0, 10308480⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [2, 2, 2, 2, 2, 3, 3, 3, 4, 4, 4, 4], [5, 5, 6, 6, 7, 7, 7, 4, 4, 4, 4], [8, 9, 9, 7, 7, 7, 4, 4, 4, 4], [9, 9, 7, 7, 7, 4, 4, 4, 4], [10, 7, 7, 7, 4, 4, 4, 4], [7, 7, 7, 4, 4, 4, 4], [11, 11, 4, 4, 4, 4], [8, 4, 4, 4, 4], [4, 4, 4, 4], [12, 12, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk014 massD6Chunk014_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨11, by decide⟩],
    95361242991177196069583310771107321721109060670729645631019674990056509604395336855453696⟩]

theorem geometryD6Chunk049_checked :
    geometryD6Chunk049.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk050 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7296, 7800, 8071, 8248, 8936, 13649], 15⟩, [⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 3], ![0, 7, 8, 3, 4, 5], ![0, 7, 8, 10, 4, 5], ![0, 7, 8, 10, 5, 11], ![0, 7, 8, 9, 3, 5], ![0, 7, 8, 9, 5, 11], ![0, 7, 2, 3, 4, 5], ![0, 7, 12, 10, 4, 5], ![0, 7, 12, 10, 5, 11], ![0, 7, 12, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩], ⟨12452, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨22, 0⟩], ⟨0, 11068⟩⟩, [0], [2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 0⟩], ⟨0, 23428⟩⟩, [1], [2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨1122, 0⟩, ⟨0, 161⟩, ⟨0, 667⟩, ⟨1430, 0⟩], ⟨1039876, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨22, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨22, 0⟩], ⟨47716, 0⟩⟩, [2], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 22⟩, ⟨15, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 23428⟩⟩, [2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [2, 3, 4, 5, 6], [8, 9, 10]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨44, 0⟩], ⟨48576, 0⟩⟩, [3, 8], [4, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨0, 0⟩], ⟨46856, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨0, 259⟩, ⟨0, 1073⟩, ⟨154, 0⟩], ⟨0, 696820⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 105⟩, ⟨0, 0⟩, ⟨302, 0⟩, ⟨0, 512⟩, ⟨154, 0⟩], ⟨0, 77476⟩⟩, [7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 74⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 88⟩], ⟨0, 71760⟩⟩, [8, 9], [10]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 4, 4, 5, 6, 6, 6], [7, 8, 8, 5, 6, 6, 6], [8, 8, 5, 6, 6, 6], [9, 5, 6, 6, 6], [5, 6, 6, 6], [10, 10, 10], [7, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk015 massD6Chunk015_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk016 massD6Chunk016_checked ⟨3, by decide⟩],
    95361242991177196069583310770705587210044313101844155107934384339425958856231113623339008⟩]

theorem geometryD6Chunk050_checked :
    geometryD6Chunk050.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
