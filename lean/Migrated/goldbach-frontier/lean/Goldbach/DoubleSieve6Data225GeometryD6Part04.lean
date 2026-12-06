import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part01

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk016 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6500, 6606, 6942, 6995, 7172, 12585], 13⟩, [⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩, ⟨![492, 492, 538, 538, 566, 974], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![464, 464, 552, 552, 552, 1016], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 23428⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨7, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩], ⟨0, 35880⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk004 massD6Chunk004_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨0, by decide⟩],
    95361243009696693341976569776262972418057549648280321638615298327414126643525924121739264⟩,
  ⟨⟨⟨![7952, 8128, 8216, 8392, 8436, 16476], 16⟩, [⟨![508, 508, 508, 508, 508, 1060], 1⟩, ⟨![1392, 1568, 1568, 1568, 1568, 3136], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![1480, 1480, 1568, 1568, 1568, 3136], 3⟩, ⟨![2496, 2496, 2496, 2672, 2672, 5168], 5⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨1, by decide⟩],
    95361243009696693341976569776689815336163227568358779361314819370376224038428778094919680⟩]

theorem geometryD6Chunk016_checked :
    geometryD6Chunk016.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk017 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9499, 9883, 10004, 10103, 10596, 18315], 19⟩, [⟨![464, 538, 538, 538, 566, 956], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 3, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 6, 4], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 6, 4], ![0, 9, 10, 11, 6, 4]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨65, 0⟩, ⟨88, 0⟩], ⟨107824, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 14⟩, ⟨0, 9⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 58016⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨9, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩, ⟨88, 0⟩], ⟨49808, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 23⟩], ⟨21952, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨65, 0⟩], ⟨71760, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 7], [7], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨11, by decide⟩],
    95361243009696693341976569776664706905177054391136298749851416678825818764130218214948864⟩]

theorem geometryD6Chunk017_checked :
    geometryD6Chunk017.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk018 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10593, 10779, 10886, 11050, 11728, 20564], 21⟩, [⟨![508, 508, 508, 508, 566, 1002], 1⟩, ⟨![501, 501, 501, 538, 566, 993], 1⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![487, 515, 515, 538, 566, 979], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![1438, 1568, 1568, 1568, 1698, 2960], 3⟩, ⟨![508, 508, 508, 508, 552, 1016], 1⟩, ⟨![487, 515, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 515, 515, 566, 1002], 1⟩, ⟨![501, 501, 501, 529, 566, 1002], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 11, 1, 4, 5], ![0, 10, 11, 8, 4, 5], ![0, 10, 11, 8, 9, 5], ![0, 10, 11, 12, 1, 4], ![0, 10, 11, 12, 8, 4], ![0, 10, 11, 12, 13, 1], ![0, 10, 7, 3, 4, 5], ![0, 10, 7, 8, 4, 5], ![0, 10, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 768⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 31248⟩⟩, [0], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 88⟩], ⟨0, 49808⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 29⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 22⟩], ⟨0, 45472⟩⟩, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨14, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [2, 12], [3, 4, 13, 14]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨23, 0⟩, ⟨28, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 0⟩⟩, [3, 13], [4, 14]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩], ⟨0, 18796⟩⟩, [5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2032, 0⟩⟩, [5, 6], [7, 8, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 83⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [6], [9, 10, 11]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨29, 0⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨33020, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨139, 0⟩, ⟨56, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨132080, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 139⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 132080⟩⟩, [7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨46, 0⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨18288, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 46⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 75184⟩⟩, [9], [11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 102⟩, ⟨0, 28⟩, ⟨0, 0⟩], ⟨0, 132080⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 6, 6, 6, 6, 7, 7, 7], [7, 7, 8, 8, 8, 9, 9, 9], [10, 11, 11, 11, 9, 9, 9], [11, 11, 11, 9, 9, 9], [12, 13, 9, 9, 9], [14, 9, 9, 9], [9, 9, 9], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨26, by decide⟩],
    95361243009696693341976569776689815312118601114191641907544247344490228181404474725629952⟩]

theorem geometryD6Chunk018_checked :
    geometryD6Chunk018.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk019 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8634, 8786, 9011, 9087, 9450, 16232], 17⟩, [⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![501, 501, 529, 538, 566, 965], 1⟩, ⟨![1002, 1002, 1067, 1067, 1132, 1930], 2⟩, ⟨![492, 510, 538, 538, 566, 956], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![501, 501, 538, 538, 566, 956], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 9, 4, 5], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 6, 5], ![0, 10, 11, 7, 6, 5]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 14112⟩⟩, [0, 3, 6], [1, 4, 7]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨57648, 0⟩⟩, [0, 1, 6, 7], [2, 8]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨23, 0⟩], ⟨0, 7840⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩], ⟨7840, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨63920, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨65, 0⟩], ⟨57648, 0⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [0, 1, 5], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨36, by decide⟩],
    95361243009696693341976569776262972394112306822250808226766126028195268015965994982834176⟩,
  ⟨⟨⟨![9274, 9408, 9475, 9676, 9974, 16993], 18⟩, [⟨![1568, 1568, 1568, 1656, 1656, 2784], 3⟩, ⟨![492, 538, 538, 538, 566, 928], 1⟩, ⟨![508, 508, 552, 552, 552, 928], 1⟩, ⟨![515, 515, 538, 538, 566, 928], 1⟩, ⟨![1568, 1568, 1568, 1568, 1698, 2830], 3⟩, ⟨![515, 515, 515, 538, 566, 951], 1⟩, ⟨![1568, 1568, 1568, 1568, 1568, 2960], 3⟩, ⟨![508, 508, 508, 552, 552, 972], 1⟩, ⟨![464, 552, 552, 552, 552, 928], 1⟩, ⟨![1568, 1568, 1568, 1614, 1698, 2784], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 7⟩, ⟨0, 14⟩, ⟨0, 21⟩, ⟨0, 44⟩], ⟨0, 57832⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩, ⟨44, 0⟩], ⟨57832, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 42⟩, ⟨0, 14⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩], ⟨0, 43904⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk005 massD6Chunk005_checked ⟨41, by decide⟩],
    95361243009696693341976569673418937561536929187565234316931719466774276413868353035173888⟩]

theorem geometryD6Chunk019_checked :
    geometryD6Chunk019.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
