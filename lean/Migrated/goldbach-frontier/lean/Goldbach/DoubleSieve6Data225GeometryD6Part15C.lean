import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part04

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk073 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6553, 6942, 6995, 7172, 9516, 9622], 13⟩, [⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 21⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 24904⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 35880⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨6, by decide⟩],
    95361242991177196069576570681194752457553018738225582649545749590598682390796557157924864⟩,
  ⟨⟨⟨![8710, 9011, 9087, 9450, 12288, 12654], 17⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 9, 2, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 3, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 3, 4, 5, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 12452⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 38152⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨9, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 87960⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨33608, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 74⟩, ⟨0, 9⟩], ⟨0, 66008⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 6], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨16, by decide⟩],
    95361242991177196069576570681194752457555941741500244455382156921578488729167735432413184⟩]

theorem geometryD6Chunk073_checked :
    geometryD6Chunk073.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk074 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9883, 10004, 10103, 10596, 13814, 14000], 19⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 5, 6], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 1, 8, 9, 3, 6], ![0, 10, 11, 9, 3, 6], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 5, 6], ![0, 10, 1, 9, 3, 6]], [
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩], ⟨0, 12452⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨30424, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩], ⟨71760, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨7, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨5520, 0⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 7⟩, ⟨21, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 30424⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨46, 0⟩], ⟨11040, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 6, 6], [7, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨26, by decide⟩],
    95361242991177196069576570681194752457555941027876398102402374848760532533095354328940544⟩,
  ⟨⟨⟨![7228, 7362, 7496, 7738, 10033, 10543], 14⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![1568, 1568, 1568, 1568, 2264, 2264], 3⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 7, 8, 4], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 29⟩, ⟨0, 7⟩], ⟨0, 25052⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 58⟩, ⟨0, 14⟩], ⟨0, 61080⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 50400⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk031 massD6Chunk031_checked ⟨31, by decide⟩],
    95361242991177196069576570681194752457555941786101734852440867903449468815661465037963264⟩]

theorem geometryD6Chunk074_checked :
    geometryD6Chunk074.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
