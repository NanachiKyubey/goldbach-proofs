import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part22

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk252 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7846, 8784, 9152, 9310, 10078, 12430], 16⟩, [⟨![538, 566, 566, 566, 566, 798], 1⟩, ⟨![538, 566, 566, 566, 668, 696], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![504, 566, 600, 600, 600, 730], 1⟩, ⟨![464, 566, 580, 580, 640, 770], 1⟩, ⟨![464, 566, 566, 594, 640, 770], 1⟩, ⟨![487, 566, 566, 617, 617, 747], 1⟩, ⟨![464, 566, 566, 566, 668, 770], 1⟩, ⟨![464, 566, 566, 566, 640, 798], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![538, 538, 566, 566, 566, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 9, 3, 5], ![0, 1, 8, 9, 10, 5], ![0, 1, 8, 6, 3, 5], ![0, 1, 8, 6, 7, 5], ![0, 1, 8, 11, 10, 5], ![0, 1, 8, 11, 7, 5], ![0, 1, 12, 3, 4, 5], ![0, 1, 12, 9, 3, 5], ![0, 1, 12, 9, 10, 5], ![0, 13, 14, 3, 4, 5], ![0, 13, 12, 3, 4, 5], ![0, 13, 12, 9, 3, 5], ![0, 13, 12, 9, 10, 5], ![0, 15, 14, 3, 4, 5], ![0, 15, 2, 3, 4, 5], ![0, 15, 2, 6, 3, 5], ![0, 15, 2, 6, 7, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨49416, 0⟩⟩, [0, 17], [1, 2, 18, 19]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨51, 0⟩, ⟨65, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨66048, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34352, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 90264⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 81504⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨15456, 0⟩⟩, [1, 3, 4, 5, 18], [2, 6, 7, 8, 19]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨566, 0⟩⟩, [3, 10, 14], [4, 11, 15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 20⟩, ⟨0, 3⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨4136, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 49416⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨51, 0⟩, ⟨0, 28⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨13410, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨14, 0⟩, ⟨0, 0⟩], ⟨2438, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2264, 0⟩⟩, [9, 13], [10, 11, 14, 15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨3368, 0⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 34352⟩⟩, [12, 13, 14, 15], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨90264, 0⟩⟩, [16], [17, 18, 19]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [5, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4], [6, 7, 7, 5, 5, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [7, 7, 5, 5, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [5, 9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [9, 9, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [10, 8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [8, 8, 8, 3, 3, 3, 3, 4, 4, 4, 4], [11, 11, 3, 3, 3, 3, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4], [12, 12, 12, 13, 13, 13, 13], [11, 11, 13, 13, 13, 13], [6, 13, 13, 13, 13], [13, 13, 13, 13], [14, 14, 14], [0, 0], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk172 massD6Chunk172_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨12, by decide⟩],
    95360024080275579828220198590833617687541241977092761032997657909457455584529276752363520⟩]

theorem geometryD6Chunk252_checked :
    geometryD6Chunk252.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk253 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6149, 6545, 7524, 8380, 8641, 9561], 13⟩, [⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![464, 464, 566, 668, 668, 770], 1⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 464, 566, 640, 696, 770], 1⟩, ⟨![464, 538, 566, 668, 668, 696], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 3, 7, 6], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 5, 6], ![0, 9, 10, 11, 5, 6]], [
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 82448⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨66600, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 62800⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 15848⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 22696⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 93⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 59000⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 38544⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 38544⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk173 massD6Chunk173_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨3, by decide⟩],
    95360024080275579828442565494691776187253895847771116182565810535548340601010271475990528⟩]

theorem geometryD6Chunk253_checked :
    geometryD6Chunk253.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk254 : List (ChamberPacket 5) := [
  ⟨⟨⟨![10504, 10874, 12822, 14470, 15047, 15483], 22⟩, [⟨![464, 464, 566, 702, 702, 702], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![464, 464, 566, 668, 668, 770], 1⟩, ⟨![464, 464, 566, 640, 696, 770], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![464, 538, 566, 668, 668, 696], 1⟩, ⟨![464, 464, 566, 640, 733, 733], 1⟩, ⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![1392, 1392, 1920, 2032, 2032, 2032], 3⟩, ⟨![1392, 1614, 1698, 2032, 2032, 2032], 3⟩, ⟨![1503, 1503, 1698, 2032, 2032, 2032], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 7, 6], ![0, 1, 3, 7, 6, 8], ![0, 9, 1, 2, 4, 5], ![0, 9, 10, 1, 2, 5], ![0, 11, 1, 2, 6, 5], ![0, 11, 1, 2, 7, 6], ![0, 11, 1, 7, 6, 8], ![0, 11, 12, 1, 6, 5], ![0, 11, 12, 1, 6, 8], ![0, 11, 12, 13, 6, 5], ![0, 11, 12, 13, 10, 5], ![0, 11, 12, 10, 1, 5], ![0, 11, 10, 1, 2, 5]], [
      ⟨⟨![⟨65, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨59000, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨15848, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨0, 0⟩⟩, [0, 1, 2, 6, 7], [3, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨31, 0⟩], ⟨18264, 0⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨71, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨119912, 0⟩⟩, [0, 1, 2, 3], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4064, 0⟩⟩, [4, 6, 7, 8, 9, 10], [5, 13, 14]⟩,
      ⟨⟨![⟨68, 0⟩, ⟨31, 0⟩, ⟨31, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨89456, 0⟩⟩, [4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 241⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 74⟩, ⟨0, 148⟩], ⟨0, 343888⟩⟩, [6, 9], [7, 10]⟩,
      ⟨⟨![⟨213, 0⟩, ⟨102, 0⟩, ⟨74, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨343888, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨241, 0⟩, ⟨74, 0⟩, ⟨74, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨343888, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 204⟩, ⟨0, 93⟩, ⟨0, 37⟩, ⟨0, 111⟩, ⟨0, 0⟩], ⟨0, 236672⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨56, 0⟩, ⟨223, 0⟩], ⟨334800, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 260⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 111⟩, ⟨0, 0⟩], ⟨0, 236672⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 2, 8, 8, 8, 8, 8, 5], [2, 8, 8, 8, 8, 8, 5], [8, 8, 8, 8, 8, 5], [7, 9, 9, 5, 10], [9, 9, 5, 10], [11, 12, 10], [12, 10], [10], []],
    [VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk174 massD6Chunk174_checked ⟨18, by decide⟩],
    95360024080275579828442565494691776187253895134147269829586028462730384404937890372517888⟩]

theorem geometryD6Chunk254_checked :
    geometryD6Chunk254.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk255 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8155, 8357, 9876, 10776, 11009, 13027], 17⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![464, 464, 566, 668, 668, 770], 1⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 464, 566, 640, 696, 770], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 4], ![0, 1, 2, 7, 6, 4], ![0, 1, 2, 4, 5, 8], ![0, 1, 2, 9, 7, 4], ![0, 1, 2, 9, 4, 8], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 4], ![0, 10, 1, 4, 5, 8], ![0, 10, 11, 4, 5, 8], ![0, 10, 11, 12, 5, 8], ![0, 10, 11, 12, 13, 8], ![0, 10, 14, 11, 12, 13], ![0, 15, 14, 11, 12, 13]], [
      ⟨⟨![⟨0, 34⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 14384⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨9, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 59000⟩⟩, [0, 1, 3], [2, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 15848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 22696⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [13]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨14384, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 38544⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 38544⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 28624⟩⟩, [6, 7, 8], [12]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 102664⟩⟩, [6, 7, 8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨2671, 0⟩, ⟨0, 2139⟩, ⟨0, 0⟩, ⟨0, 1036⟩, ⟨0, 1036⟩], ⟨0, 1079232⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68704⟩⟩, [9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 2139⟩, ⟨0, 2139⟩, ⟨0, 0⟩, ⟨0, 5846⟩, ⟨0, 1036⟩], ⟨0, 6389472⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4], [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4], [1, 1, 3, 3, 3, 3, 3, 3, 3, 4], [5, 3, 3, 3, 3, 3, 3, 3, 4], [3, 3, 3, 3, 3, 3, 3, 4], [0, 6, 7, 7, 7, 8, 9], [6, 7, 7, 7, 8, 9], [7, 7, 7, 8, 9], [10, 10, 11, 9], [12, 11, 9], [11, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨13, by decide⟩],
    95360024080275579828442565494691776187253895892372606579624521517419320687504001081540608⟩,
  ⟨⟨⟨![2971, 2999, 3410, 3667, 3695, 4858], 6⟩, [⟨![501, 501, 566, 603, 603, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨14, by decide⟩],
    95360024080275579828442565494691776187253895892546831150839004903395715032942754364653568⟩]

theorem geometryD6Chunk255_checked :
    geometryD6Chunk255.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
