import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk041 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9362, 9454, 9500, 9890, 10280, 16314], 18⟩, [⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 4, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 2], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 3440⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨16, by decide⟩],
    95361242991177196069576570681194765486761194499584944646086228604456871544638106729709568⟩]

theorem geometryD6Chunk041_checked :
    geometryD6Chunk041.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk042 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7929, 8183, 8609, 8786, 9354, 14739], 16⟩, [⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 3, 6, 5], ![0, 9, 1, 8, 6, 5], ![0, 12, 10, 3, 4, 5], ![0, 12, 10, 3, 6, 5], ![0, 12, 10, 11, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 3, 6, 5], ![0, 12, 2, 7, 6, 5], ![0, 12, 2, 11, 4, 5], ![0, 12, 2, 7, 11, 5], ![0, 12, 2, 7, 11, 13]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 22⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 22⟩], ⟨0, 47808⟩⟩, [0, 4, 7, 10, 13], [1, 5, 8, 11, 14]⟩,
      ⟨⟨![⟨0, 60⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 165840⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 44⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 78958⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨7924, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2134, 0⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩, ⟨44, 0⟩], ⟨95616, 0⟩⟩, [4, 5, 10, 11], [6, 12]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 165840⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 65⟩], ⟨0, 116758⟩⟩, [10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨58, 0⟩, ⟨0, 0⟩], ⟨46856, 0⟩⟩, [10, 11, 12], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 14⟩, ⟨0, 65⟩], ⟨0, 116758⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨3238, 0⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨0, 0⟩], ⟨23428, 0⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨31156, 0⟩⟩, [17], [18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [0, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [5, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 1, 7, 7, 7, 7, 7, 7, 7, 7, 7], [1, 7, 7, 7, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7, 7, 7, 7], [0, 5, 8, 8, 8, 9, 9, 9], [5, 8, 8, 8, 9, 9, 9], [8, 8, 8, 9, 9, 9], [0, 10, 11, 11, 11], [10, 11, 11, 11], [11, 11, 11], [12, 12], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk012 massD6Chunk012_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨3, by decide⟩],
    95361242991177196069583310770705587976292083534788584287107897914580550665600674715140096⟩]

theorem geometryD6Chunk042_checked :
    geometryD6Chunk042.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk043 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9126, 9352, 9597, 9960, 10407, 16358], 18⟩, [⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 2, 11, 4, 5], ![0, 9, 2, 7, 11, 5], ![0, 9, 2, 7, 11, 12], ![0, 13, 1, 2, 3, 6], ![0, 13, 1, 2, 7, 6], ![0, 13, 1, 8, 7, 6], ![0, 13, 9, 10, 3, 6], ![0, 13, 9, 2, 3, 6], ![0, 13, 9, 2, 7, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩], ⟨0, 15798⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 37800⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨20216, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 20216⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 538⟩⟩, [0, 1, 2, 3], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨247, 0⟩, ⟨247, 0⟩, ⟨0, 420⟩, ⟨345, 0⟩, ⟨0, 616⟩], ⟨0, 139104⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨459, 0⟩, ⟨459, 0⟩, ⟨0, 1036⟩, ⟨1495, 0⟩, ⟨0, 1820⟩], ⟨0, 310408⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨13744, 0⟩⟩, [4, 5, 6], [10, 11, 12]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨5152, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨345, 0⟩, ⟨149, 0⟩, ⟨0, 420⟩, ⟨345, 0⟩, ⟨0, 616⟩], ⟨0, 139104⟩⟩, [5, 7], [6, 8]⟩,
      ⟨⟨![⟨851, 0⟩, ⟨67, 0⟩, ⟨0, 1036⟩, ⟨1495, 0⟩, ⟨0, 1820⟩], ⟨0, 310408⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨5, 0⟩, ⟨28, 0⟩], ⟨10696, 0⟩⟩, [7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨13744, 0⟩⟩, [10], [11, 12]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨65, 0⟩, ⟨28, 0⟩], ⟨44656, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 17894⟩⟩, [13, 17], [14, 18]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨40122, 0⟩⟩, [13, 14], [15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨0, 40122⟩⟩, [13, 14, 15], [16, 17, 18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 28⟩], ⟨0, 17894⟩⟩, [16], [17, 18]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8], [9, 10, 11, 11, 11, 8, 8, 8, 8, 8, 8], [10, 11, 11, 11, 8, 8, 8, 8, 8, 8], [11, 11, 11, 8, 8, 8, 8, 8, 8], [12, 12, 8, 8, 8, 8, 8, 8], [13, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8], [14, 15, 16, 16, 16], [15, 16, 16, 16], [16, 16, 16], [17, 17], [14], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨22, by decide⟩],
    95361242991177196069583310667861553143716705900103010377273491353159559063503032767479808⟩]

theorem geometryD6Chunk043_checked :
    geometryD6Chunk043.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk044 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8773, 8925, 9110, 9352, 9767, 15273], 17⟩, [⟨![538, 538, 552, 552, 566, 854], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 8, 4, 5], ![0, 1, 9, 6, 4, 5], ![0, 1, 9, 6, 7, 5], ![0, 1, 9, 10, 7, 5], ![0, 11, 3, 8, 4, 5], ![0, 12, 1, 8, 4, 5], ![0, 12, 1, 9, 4, 5], ![0, 12, 1, 9, 10, 5], ![0, 12, 11, 8, 4, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [0, 8], [1, 2, 9, 10]⟩,
      ⟨⟨![⟨308, 0⟩, ⟨308, 0⟩, ⟨0, 667⟩, ⟨345, 0⟩, ⟨0, 0⟩], ⟨153664, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 75200⟩⟩, [0, 1, 2], [4, 5, 6]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨30, 0⟩, ⟨0, 0⟩], ⟨27956, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 22144⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [1, 4, 9], [2, 5, 10]⟩,
      ⟨⟨![⟨0, 161⟩, ⟨0, 161⟩, ⟨0, 161⟩, ⟨0, 690⟩, ⟨0, 1950⟩], ⟨0, 1746688⟩⟩, [3], [4, 5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩], ⟨0, 75200⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [7], [8, 9, 10, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨23, 0⟩, ⟨0, 37⟩], ⟨0, 5878⟩⟩, [8, 9, 10], [11]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 4], [5, 1, 2, 2, 2, 3, 4, 4, 4, 4], [1, 2, 2, 2, 3, 4, 4, 4, 4], [6, 6, 6, 3, 4, 4, 4, 4], [5, 7, 3, 4, 4, 4, 4], [7, 3, 4, 4, 4, 4], [3, 4, 4, 4, 4], [8, 8, 8, 8], [0, 0, 9], [5, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk013 massD6Chunk013_checked ⟨34, by decide⟩],
    95361242991177196069576570681194765483768039146331255469605082067053923920382756881694720⟩]

theorem geometryD6Chunk044_checked :
    geometryD6Chunk044.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
