import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01
import Goldbach.DoubleSieve6Data225MassD6Part02

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk026 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11165, 11378, 11503, 11915, 12528, 24311], 23⟩, [⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1466, 1466, 1466, 1466, 1698, 3238], 3⟩, ⟨![464, 464, 464, 538, 566, 1104], 1⟩, ⟨![464, 501, 501, 501, 566, 1067], 1⟩, ⟨![965, 965, 1002, 1002, 1132, 2134], 2⟩, ⟨![1466, 1466, 1466, 1540, 1698, 3164], 3⟩, ⟨![464, 464, 464, 552, 552, 1104], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨29, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩], ⟨33020, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨65, 0⟩, ⟨58, 0⟩, ⟨21, 0⟩], ⟨80264, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨0, 51⟩, ⟨130, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨79, 0⟩, ⟨0, 0⟩, ⟨116, 0⟩, ⟨42, 0⟩], ⟨160528, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk007 massD6Chunk007_checked ⟨24, by decide⟩],
    95361243009696693341976569776690207655021780579758852279586156341889235629722134542024704⟩,
  ⟨⟨⟨![5672, 6096, 6304, 6624, 6736, 11768], 12⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 6, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 4, 5, 11]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩], ⟨0, 15700⟩⟩, [0, 4, 7], [1, 5, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 44⟩], ⟨0, 31400⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 9448⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨51, 0⟩], ⟨21952, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [0, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [0, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨9, by decide⟩],
    95361243009696693341976569776664706929215787650028823357749430940978571301489133614006272⟩]

theorem geometryD6Chunk026_checked :
    geometryD6Chunk026.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk027 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5765, 5962, 6188, 6582, 6750, 11953], 12⟩, [⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![464, 515, 515, 538, 566, 1002], 1⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 4, 5, 9], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 10, 1, 8, 3, 6], ![0, 10, 1, 2, 3, 6], ![0, 10, 1, 2, 7, 6], ![0, 10, 11, 1, 2, 7]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 120816⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 88⟩], ⟨0, 120816⟩⟩, [0, 1, 7], [2, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨79968, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 71008⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 79968⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 71008⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [1, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨19, by decide⟩],
    95361243009696693341976569776689815336157334373084166515442261606642980718763390124687360⟩]

theorem geometryD6Chunk027_checked :
    geometryD6Chunk027.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk028 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7794, 7884, 8064, 8860, 8972, 16026], 16⟩, [⟨![1466, 1466, 1466, 1698, 1698, 3006], 3⟩, ⟨![464, 501, 501, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 508, 508, 552, 552, 1016], 1⟩, ⟨![492, 501, 501, 538, 566, 1002], 1⟩, ⟨![1480, 1480, 1480, 1656, 1656, 3048], 3⟩, ⟨![498, 498, 498, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 2, 3, 4, 7], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 4, 7], ![0, 1, 8, 2, 5, 9], ![0, 10, 11, 2, 5, 9], ![0, 10, 8, 2, 4, 5], ![0, 10, 8, 2, 4, 7], ![0, 10, 8, 2, 5, 9]], [
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨56896, 0⟩⟩, [0, 3, 7], [1, 2, 4, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 79⟩], ⟨0, 106704⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 14⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨9, 0⟩], ⟨0, 56896⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨56896, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨29, by decide⟩],
    95361243009696693341976569776689815336163180379633490127115076326631032737007947059560448⟩]

theorem geometryD6Chunk028_checked :
    geometryD6Chunk028.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk029 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5765, 6075, 6385, 6582, 6750, 11643], 12⟩, [⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 4, 5, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 6, 5], ![0, 10, 11, 4, 5, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 4, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [0, 1, 7, 8], [2, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 9⟩], ⟨43904, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 14⟩, ⟨0, 5⟩, ⟨0, 14⟩, ⟨9, 0⟩], ⟨0, 7840⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨1528, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩], ⟨0, 14112⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨39, by decide⟩],
    95361243009696693341976569776664706929122251545239645570984395112893655007845783105961984⟩,
  ⟨⟨⟨![5352, 5408, 5768, 6002, 6198, 10872], 11⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![501, 501, 501, 566, 566, 965], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![492, 492, 510, 538, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 1, 6, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 6, 7, 3, 4], ![0, 9, 6, 7, 8, 4], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 6, 7, 8]], [
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 16⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨7, 0⟩], ⟨0, 25088⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 3136⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 4724⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨23, 0⟩], ⟨0, 21952⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 7⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 30⟩], ⟨0, 47040⟩⟩, [4], [5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 37⟩, ⟨0, 97⟩], ⟨0, 134928⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩, ⟨60, 0⟩], ⟨94080, 0⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 85120⟩⟩, [5, 6, 7], [8]⟩]⟩,
    [[0, 0, 0, 1, 2, 2, 2, 2], [3, 4, 1, 2, 2, 2, 2], [4, 1, 2, 2, 2, 2], [1, 2, 2, 2, 2], [5, 5, 5, 5], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk008 massD6Chunk008_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk009 massD6Chunk009_checked ⟨2, by decide⟩],
    95361243009696693341976569776689815336063798268294988728677225778558064425120039616643072⟩]

theorem geometryD6Chunk029_checked :
    geometryD6Chunk029.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
