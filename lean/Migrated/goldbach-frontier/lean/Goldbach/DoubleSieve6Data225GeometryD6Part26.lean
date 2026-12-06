import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part08

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk126 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10514, 10995, 11703, 12010, 12775, 21203], 22⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 7, 3, 5, 9], ![0, 6, 7, 3, 10, 9], ![0, 6, 1, 3, 5, 9], ![0, 6, 1, 3, 10, 9], ![0, 6, 1, 11, 10, 9], ![0, 6, 1, 3, 4, 5], ![0, 12, 7, 3, 4, 5], ![0, 12, 7, 4, 8, 9], ![0, 12, 7, 4, 5, 9], ![0, 12, 7, 3, 5, 9], ![0, 12, 7, 3, 10, 9], ![0, 12, 2, 4, 8, 9], ![0, 12, 2, 4, 5, 9], ![0, 12, 2, 13, 8, 9], ![0, 12, 2, 3, 4, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 34970⟩⟩, [0], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨38084, 0⟩⟩, [1, 10], [2, 3, 11, 12]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 102⟩⟩, [1, 10], [4, 5, 13, 14]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 74⟩], ⟨0, 23680⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 16132⟩⟩, [1, 2, 3, 4, 5], [9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [1, 2, 3, 4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨0, 0⟩, ⟨0, 1628⟩, ⟨1628, 0⟩, ⟨0, 616⟩], ⟨0, 319424⟩⟩, [2, 11], [3, 12]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [2, 3, 11, 12], [4, 5, 13, 14]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 88⟩], ⟨0, 45632⟩⟩, [4, 6, 13], [5, 7, 14]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 74⟩], ⟨0, 23680⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨102, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 36064⟩⟩, [10, 11, 12, 13, 14], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1002⟩⟩, [10, 11, 12, 13, 14], [18]⟩,
      ⟨⟨![⟨585, 0⟩, ⟨0, 0⟩, ⟨1232, 0⟩, ⟨3256, 0⟩, ⟨0, 1232⟩], ⟨1988672, 0⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨0, 585⟩, ⟨0, 0⟩, ⟨0, 1554⟩, ⟨0, 3256⟩, ⟨910, 0⟩], ⟨0, 2344160⟩⟩, [15, 16], [17]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨13018, 0⟩⟩, [15, 16, 17], [18]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 8, 8, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [8, 8, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [4, 4, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [9, 10, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [10, 11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [11, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [2, 2, 3, 3, 12, 12, 12, 13], [7, 8, 8, 12, 12, 12, 13], [8, 8, 12, 12, 12, 13], [9, 12, 12, 12, 13], [12, 12, 12, 13], [14, 15, 16], [15, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk059 massD6Chunk059_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨12, by decide⟩],
    95361242991169959064005978508893349324739030935462758848000758329177493942324332515557376⟩]

theorem geometryD6Chunk126_checked :
    geometryD6Chunk126.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk127 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11553, 11794, 12645, 13054, 14027, 23327], 24⟩, [⟨![478, 478, 538, 538, 566, 1002], 1⟩, ⟨![965, 965, 1002, 1132, 1206, 1930], 2⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![1480, 1480, 1568, 1568, 1744, 2960], 3⟩, ⟨![464, 492, 538, 538, 566, 1002], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 1, 9, 8, 6, 7], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 4, 6, 7], ![0, 10, 11, 4, 5, 7], ![0, 10, 11, 3, 12, 7], ![0, 10, 11, 3, 5, 7], ![0, 10, 2, 4, 6, 7], ![0, 10, 2, 4, 5, 7], ![0, 10, 2, 8, 6, 7], ![0, 10, 2, 3, 4, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨8934, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2570, 0⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨585, 0⟩, ⟨585, 0⟩, ⟨1817, 0⟩, ⟨3841, 0⟩, ⟨0, 1232⟩], ⟨2905952, 0⟩⟩, [1, 10], [2, 11]⟩,
      ⟨⟨![⟨0, 585⟩, ⟨0, 585⟩, ⟨0, 2139⟩, ⟨0, 3841⟩, ⟨910, 0⟩], ⟨0, 3261440⟩⟩, [1, 2, 10, 11], [3, 12]⟩,
      ⟨⟨![⟨910, 0⟩, ⟨0, 2080⟩, ⟨0, 2139⟩, ⟨0, 3841⟩, ⟨910, 0⟩], ⟨0, 3261440⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨16, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 7⟩], ⟨25088, 0⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨102, 0⟩, ⟨28, 0⟩, ⟨14, 0⟩], ⟨140004, 0⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1466, 0⟩⟩, [5], [8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 46⟩, ⟨0, 46⟩, ⟨14, 0⟩], ⟨0, 50176⟩⟩, [5, 6, 7, 8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2570⟩⟩, [5, 6, 7, 8, 9], [13]⟩,
      ⟨⟨![⟨63, 0⟩, ⟨63, 0⟩, ⟨0, 1565⟩, ⟨1691, 0⟩, ⟨0, 616⟩], ⟨0, 220640⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨46, 0⟩, ⟨0, 88⟩], ⟨0, 31520⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨88, 0⟩], ⟨31520, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 8934⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 5, 5, 5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5, 5, 5], [6, 6, 7, 7, 8, 8, 8, 9], [10, 11, 11, 8, 8, 8, 9], [11, 11, 8, 8, 8, 9], [12, 8, 8, 8, 9], [8, 8, 8, 9], [2, 3, 13], [3, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨26, by decide⟩],
    95361242991169959064005978508918457731680577658518102005693588994841903359598589026238464⟩]

theorem geometryD6Chunk127_checked :
    geometryD6Chunk127.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk128 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9233, 9399, 10186, 10456, 10994, 18132], 19⟩, [⟨![501, 501, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 566, 1002], 1⟩, ⟨![464, 464, 538, 566, 566, 1002], 1⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![501, 501, 538, 566, 566, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 3, 8, 6], ![0, 1, 9, 3, 8, 6], ![0, 1, 9, 3, 4, 5], ![0, 1, 9, 3, 6, 5], ![0, 1, 9, 8, 10, 5], ![0, 1, 9, 8, 6, 5], ![0, 11, 2, 3, 8, 6], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 4, 5], ![0, 11, 12, 7, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨9, 0⟩, ⟨88, 0⟩], ⟨59744, 0⟩⟩, [0, 5, 10], [1, 6, 11]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 88⟩], ⟨0, 59744⟩⟩, [0, 1, 10, 11], [2, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨44, 0⟩], ⟨29872, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨42894, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨7, 0⟩], ⟨0, 31918⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [4, 9], [5, 6, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 51⟩, ⟨7, 0⟩], ⟨0, 31918⟩⟩, [4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨44, 0⟩], ⟨29872, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1691⟩, ⟨1565, 0⟩, ⟨0, 616⟩], ⟨0, 418208⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 74⟩], ⟨0, 37792⟩⟩, [10, 11, 12], [13]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5], [1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5], [2, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5], [6, 6, 6, 6, 6, 4, 5, 5, 5, 5], [7, 7, 8, 8, 4, 5, 5, 5, 5], [0, 9, 9, 4, 5, 5, 5, 5], [9, 9, 4, 5, 5, 5, 5], [10, 4, 5, 5, 5, 5], [4, 5, 5, 5, 5], [7, 7, 7, 7], [0, 1, 11], [1, 11], [11], []],
    [VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk060 massD6Chunk060_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨5, by decide⟩],
    95361242991169959064005978508491614813674283366577268324915467678546943194160109283442688⟩]

theorem geometryD6Chunk128_checked :
    geometryD6Chunk128.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk129 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11191, 11690, 12144, 12488, 13424, 21863], 23⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![464, 501, 501, 566, 603, 965], 1⟩, ⟨![501, 501, 501, 566, 603, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1744, 2784], 3⟩, ⟨![464, 464, 552, 552, 640, 928], 1⟩, ⟨![2496, 2496, 2672, 2672, 2848, 4816], 5⟩, ⟨![464, 464, 538, 566, 640, 928], 1⟩, ⟨![1466, 1466, 1540, 1698, 1772, 2858], 3⟩, ⟨![1392, 1568, 1568, 1568, 1744, 2960], 3⟩, ⟨![464, 538, 538, 566, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 538, 552, 552, 566, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 6, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 6, 4, 5], ![0, 10, 2, 6, 7, 5], ![0, 10, 9, 2, 6, 7], ![0, 10, 11, 6, 4, 5], ![0, 10, 11, 6, 7, 5], ![0, 10, 11, 9, 6, 7], ![0, 10, 11, 9, 7, 5], ![0, 10, 11, 9, 12, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 585⟩, ⟨1554, 0⟩, ⟨3256, 0⟩, ⟨0, 1495⟩], ⟨1426880, 0⟩⟩, [0, 5], [1, 2, 6, 7]⟩,
      ⟨⟨![⟨0, 1495⟩, ⟨0, 910⟩, ⟨0, 1554⟩, ⟨0, 3256⟩, ⟨0, 0⟩], ⟨0, 3771040⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨14, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨34970, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7], [4, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 585⟩, ⟨1232, 0⟩, ⟨3256, 0⟩, ⟨0, 1817⟩], ⟨1071392, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1002, 0⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [5, 6, 7], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 566⟩⟩, [8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 63⟩, ⟨0, 1628⟩, ⟨1628, 0⟩, ⟨0, 679⟩], ⟨0, 418208⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨51, 0⟩], ⟨63836, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 37⟩, ⟨37, 0⟩, ⟨0, 97⟩], ⟨0, 59744⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1670⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 97⟩], ⟨0, 59744⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5, 5, 5], [0, 0, 2, 6, 6, 6, 6, 6], [4, 2, 6, 6, 6, 6, 6], [2, 6, 6, 6, 6, 6], [7, 7, 7, 7, 7], [8, 9, 10, 10], [9, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk061 massD6Chunk061_checked ⟨19, by decide⟩],
    95361242991169959064005978508893349300793788109433245436151586029958635314764403376652288⟩]

theorem geometryD6Chunk129_checked :
    geometryD6Chunk129.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
