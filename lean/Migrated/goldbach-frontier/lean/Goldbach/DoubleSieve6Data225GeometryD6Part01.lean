import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk001 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9930, 10064, 10131, 10265, 10512, 17498], 19⟩, [⟨![2672, 2672, 2672, 2672, 2672, 4640], 5⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1053, 1053, 1053, 1053, 1132, 1856], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 1, 6, 2, 4, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨9, 0⟩], ⟨0, 37408⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 79⟩, ⟨9, 0⟩], ⟨0, 37408⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨37408, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨37408, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨4, by decide⟩],
    95361243009703930347547161948966123088151305428034308783304912715921107369748571719991296⟩,
  ⟨⟨⟨![10195, 10449, 10576, 11110, 11250, 18420], 20⟩, [⟨![1540, 1540, 1540, 1698, 1698, 2784], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 2, 3, 4, 9, 5], ![0, 2, 3, 4, 10, 9], ![0, 2, 3, 11, 10, 9], ![0, 2, 6, 3, 9, 5], ![0, 2, 6, 3, 11, 9], ![0, 2, 6, 9, 7, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨0, 65⟩], ⟨11648, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨5, 0⟩, ⟨0, 0⟩, ⟨42, 0⟩], ⟨0, 11648⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 5⟩, ⟨0, 0⟩, ⟨0, 42⟩], ⟨11648, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨61456, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩], ⟨49808, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨14, by decide⟩],
    95361243009703930347553901935632910748099926509879897100257128136875720129024483357884416⟩]

theorem geometryD6Chunk001_checked :
    geometryD6Chunk001.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk002 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9318, 9498, 9588, 9936, 10104, 16356], 18⟩, [⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1698, 1698, 2700], 3⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩, ⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 8, 4, 9, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 1, 8, 2, 7], ![0, 10, 11, 8, 2, 7]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 12452⟩⟩, [0, 1, 6], [2, 7]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 3440⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩], ⟨0, 49808⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 1720⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 1720⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [1, 5, 6], [5, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨24, by decide⟩],
    95361243009703930347547161948966123088151259756108142192588718850770084985904207472099328⟩,
  ⟨⟨⟨![4895, 5237, 5464, 5520, 5632, 9252], 10⟩, [⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨30, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨88, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨116032, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨22, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨35356, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨22, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨22, 0⟩], ⟨47808, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨29, by decide⟩],
    95361243009703930347553902038476945577682148791311781833610388160893764106866775457529856⟩]

theorem geometryD6Chunk002_checked :
    geometryD6Chunk002.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk003 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4937, 5251, 5436, 5548, 5632, 9196], 10⟩, [⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 37⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 36064⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨11836, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨24288, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨34, by decide⟩],
    95361243009703930347553901935632910745106771156626207923775981599472772504769133509869568⟩,
  ⟨⟨⟨![6138, 6378, 6540, 6624, 6750, 10770], 12⟩, [⟨![538, 538, 552, 552, 566, 854], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 552, 552, 566, 914], 1⟩, ⟨![515, 515, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![538, 538, 538, 538, 566, 882], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![552, 552, 552, 552, 552, 840], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 3, 8, 4, 5], ![0, 9, 10, 2, 7, 5], ![0, 9, 10, 2, 3, 5], ![0, 9, 10, 11, 2, 3], ![0, 9, 1, 2, 7, 5], ![0, 9, 1, 2, 3, 5], ![0, 9, 1, 3, 8, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨88, 0⟩], ⟨75200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 25392⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 22144⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩], ⟨0, 30912⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 24904⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 9448⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨60, 0⟩], ⟨18896, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨60, 0⟩], ⟨18896, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [3, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk001 massD6Chunk001_checked ⟨44, by decide⟩],
    95361243009703930347547161948966123085158104402854453016107572313367137361648857624084480⟩]

theorem geometryD6Chunk003_checked :
    geometryD6Chunk003.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
