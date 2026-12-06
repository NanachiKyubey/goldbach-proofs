import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part10
import Goldbach.DoubleSieve6Data225MassD6Part11

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk162 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7089, 7209, 7329, 8044, 9887, 10842], 14⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![501, 501, 538, 566, 733, 761], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨28, 0⟩], ⟨86464, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨158224, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨116, 0⟩, ⟨28, 0⟩], ⟨158224, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨108416, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk080 massD6Chunk080_checked ⟨29, by decide⟩],
    95361238248333220909111946118393994161647902869934917855471774133372462994659950871969792⟩]

theorem geometryD6Chunk162_checked :
    geometryD6Chunk162.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk163 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12146, 12386, 12506, 13824, 15610, 19928], 24⟩, [⟨![1568, 1568, 1568, 1698, 1744, 2654], 3⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![464, 464, 464, 640, 696, 872], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![501, 501, 501, 566, 733, 798], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![464, 464, 464, 640, 640, 928], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![1568, 1568, 1568, 1744, 1744, 2608], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 4], ![0, 1, 2, 6, 4, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 8, 3, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 13, 2, 3, 4, 5], ![0, 13, 2, 6, 7, 4], ![0, 13, 2, 6, 4, 5], ![0, 13, 10, 3, 4, 5], ![0, 13, 10, 11, 4, 5], ![0, 13, 10, 11, 12, 5], ![0, 13, 14, 6, 7, 4], ![0, 13, 14, 6, 4, 5], ![0, 13, 14, 15, 11, 4], ![0, 13, 14, 15, 7, 4], ![0, 13, 14, 11, 4, 5], ![0, 13, 14, 11, 12, 5]], [
      ⟨⟨![⟨37, 0⟩, ⟨9, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨107824, 0⟩⟩, [0, 8, 11, 12, 13], [1, 2, 9, 10, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 6504⟩⟩, [0, 1, 2, 3, 8, 9, 10], [4, 5, 6, 7, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [0, 1, 2, 3], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩, ⟨0, 0⟩], ⟨0, 107824⟩⟩, [1, 9, 14, 16, 17], [2, 10, 15, 18, 19]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨107824, 0⟩⟩, [4, 5, 6, 7], [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 93⟩, ⟨93, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩], ⟨0, 25000⟩⟩, [5, 11], [6, 7, 12, 13]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 93⟩, ⟨93, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 40848⟩⟩, [6, 12], [7, 13]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨0, 42⟩, ⟨172, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [8, 9, 10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨42, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨172, 0⟩, ⟨0, 23⟩], ⟨173880, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 121⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 200⟩, ⟨0, 28⟩], ⟨0, 289936⟩⟩, [14, 15], [18, 19]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩, ⟨22, 0⟩], ⟨35264, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 4477⟩, ⟨0, 3441⟩, ⟨0, 3441⟩, ⟨0, 8184⟩, ⟨0, 1036⟩], ⟨0, 11171376⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [0, 0, 2, 2, 2, 9, 9, 9, 9, 9, 9], [4, 2, 2, 2, 9, 9, 9, 9, 9, 9], [2, 2, 2, 9, 9, 9, 9, 9, 9], [7, 7, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [4, 10, 10, 11, 11], [10, 10, 11, 11], [12, 4, 4], [4, 4], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk081 massD6Chunk081_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨7, by decide⟩],
    95361238248333220909111946118393994161647902870109142426686257519348857340098704155082752⟩]

theorem geometryD6Chunk163_checked :
    geometryD6Chunk163.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk164 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5493, 5882, 5891, 6244, 8036, 8054], 11⟩, [⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨8, by decide⟩],
    95361238248333220909105206131727206501696313068287010744908246534416041426674767106146304⟩,
  ⟨⟨⟨![9682, 10071, 10103, 10818, 13636, 14090], 19⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 38152⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨79, 0⟩, ⟨0, 9⟩], ⟨33608, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩], ⟨0, 16200⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨13, by decide⟩],
    95361238248333220909105206131727206501699236071561672550744653865395847765045945380634624⟩]

theorem geometryD6Chunk164_checked :
    geometryD6Chunk164.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk165 : List (ChamberPacket 5) := [
  ⟨⟨⟨![12887, 13184, 13239, 14260, 18034, 18396], 25⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![2496, 2672, 2672, 2848, 3656, 3656], 5⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![1002, 1067, 1067, 1132, 1466, 1466], 2⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![1568, 1568, 1568, 1744, 2176, 2176], 3⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![1568, 1568, 1568, 1698, 2199, 2199], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 3, 4, 5], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 4], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 7, 4], ![0, 9, 10, 11, 2, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩], ⟨49808, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨21952, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨23, 0⟩], ⟨30424, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 46⟩], ⟨0, 11040⟩⟩, [4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨5520, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨7, 0⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨23, 0⟩], ⟨5520, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [4, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨23, by decide⟩],
    95361238248333220909105206131727206501699235357937826197764871792577891568973564277161984⟩,
  ⟨⟨⟨![5196, 5242, 5288, 5706, 7029, 7539], 10⟩, [⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![1568, 1568, 1568, 1698, 2134, 2264], 3⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![1568, 1568, 1568, 1744, 2088, 2264], 3⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk082 massD6Chunk082_checked ⟨24, by decide⟩],
    95361238248333220909105206131727206501699236116163162947803364847266827851539674986184704⟩]

theorem geometryD6Chunk165_checked :
    geometryD6Chunk165.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
