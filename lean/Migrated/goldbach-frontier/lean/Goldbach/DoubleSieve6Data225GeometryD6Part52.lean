import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part22
import Goldbach.DoubleSieve6Data225MassD6Part23

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk256 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6306, 6711, 7524, 8260, 8595, 9404], 13⟩, [⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 538, 566, 668, 668, 696], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 5], ![0, 9, 2, 6, 5, 7], ![0, 9, 10, 2, 4, 5], ![0, 9, 10, 2, 5, 7], ![0, 9, 10, 11, 5, 7]], [
      ⟨⟨![⟨0, 74⟩, ⟨0, 93⟩, ⟨0, 65⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 168520⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨66600, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 184368⟩⟩, [1, 5, 7], [2, 6, 8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨0, 101920⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82448⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 184368⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk175 massD6Chunk175_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨4, by decide⟩],
    95360024080275579828435825508024988527305229093999361274897401249442705457889995590205440⟩]

theorem geometryD6Chunk256_checked :
    geometryD6Chunk256.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk257 : List (ChamberPacket 5) := [
  ⟨⟨⟨![11338, 11708, 13388, 14975, 15533, 15858], 23⟩, [⟨![1614, 1614, 1698, 1958, 1958, 1958], 3⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 538, 566, 668, 668, 696], 1⟩, ⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![1392, 1392, 1920, 2032, 2032, 2032], 3⟩, ⟨![1392, 1614, 1698, 2032, 2032, 2032], 3⟩, ⟨![1503, 1503, 1698, 2032, 2032, 2032], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 10, 1, 6, 3, 5], ![0, 10, 1, 6, 5, 7], ![0, 10, 1, 3, 5, 8], ![0, 10, 11, 1, 5, 7], ![0, 10, 11, 1, 5, 8], ![0, 10, 11, 12, 5, 7], ![0, 10, 11, 12, 9, 7], ![0, 10, 11, 9, 1, 7], ![0, 10, 9, 1, 6, 7]], [
      ⟨⟨![⟨74, 0⟩, ⟨0, 93⟩, ⟨0, 65⟩, ⟨74, 0⟩, ⟨148, 0⟩], ⟨97880, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨0, 0⟩⟩, [0, 1, 2, 5, 6], [3, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2496, 0⟩⟩, [0, 1, 2, 3, 5, 6, 7, 8, 9], [4, 12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨0, 65⟩, ⟨0, 65⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨97880, 0⟩⟩, [0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨74, 0⟩, ⟨148, 0⟩], ⟨82032, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 130⟩, ⟨0, 130⟩, ⟨111, 0⟩, ⟨0, 0⟩], ⟨0, 81296⟩⟩, [4], [5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨0, 65⟩, ⟨0, 93⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨82032, 0⟩⟩, [5, 6, 7], [8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨0, 74⟩, ⟨0, 148⟩], ⟨0, 82032⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨74, 0⟩, ⟨0, 93⟩, ⟨0, 93⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨82032, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨130, 0⟩, ⟨186, 0⟩, ⟨0, 111⟩, ⟨0, 0⟩], ⟨112992, 0⟩⟩, [8, 9, 10, 11, 12], [13]⟩,
      ⟨⟨![⟨93, 0⟩, ⟨93, 0⟩, ⟨93, 0⟩, ⟨56, 0⟩, ⟨223, 0⟩], ⟨334800, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨186, 0⟩, ⟨186, 0⟩, ⟨0, 111⟩, ⟨0, 0⟩], ⟨112992, 0⟩⟩, [10, 11], [12]⟩]⟩,
    [[0, 0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 5, 5, 5, 5], [4, 1, 6, 6, 6, 6, 6, 2], [1, 6, 6, 6, 6, 6, 2], [6, 6, 6, 6, 6, 2], [7, 8, 8, 2, 9], [8, 8, 2, 9], [10, 11, 9], [11, 9], [9], []],
    [VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk176 massD6Chunk176_checked ⟨18, by decide⟩],
    95360024080275579828435825508024988527305228380375514921917619176624749261817614486732800⟩]

theorem geometryD6Chunk257_checked :
    geometryD6Chunk257.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk258 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9428, 9690, 11042, 11799, 12208, 14233], 19⟩, [⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![1002, 1002, 1132, 1299, 1299, 1466], 2⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 464, 640, 668, 668, 696], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![538, 538, 566, 631, 631, 696], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 3], ![0, 1, 6, 8, 3, 4], ![0, 1, 6, 8, 9, 3], ![0, 1, 6, 7, 9, 3], ![0, 10, 11, 3, 4, 5], ![0, 10, 11, 12, 4, 5], ![0, 10, 11, 12, 13, 5], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 3], ![0, 10, 14, 11, 3, 5], ![0, 10, 14, 11, 13, 5], ![0, 10, 14, 1, 3, 5], ![0, 10, 14, 1, 9, 3], ![0, 10, 14, 15, 11, 3], ![0, 10, 14, 15, 9, 3], ![0, 10, 16, 11, 12, 13], ![0, 10, 14, 16, 11, 13], ![0, 10, 14, 17, 16, 11], ![0, 10, 14, 17, 15, 11]], [
      ⟨⟨![⟨65, 0⟩, ⟨102, 0⟩, ⟨93, 0⟩, ⟨74, 0⟩, ⟨0, 0⟩], ⟨184368, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨37, 0⟩, ⟨0, 37⟩], ⟨101920, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82448⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [0, 1, 2, 3, 4, 5], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨34, 0⟩, ⟨31, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨34224, 0⟩⟩, [1, 3, 10, 14], [2, 4, 11, 15]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨37, 0⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨752, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1495, 0⟩, ⟨0, 3315⟩, ⟨0, 1176⟩, ⟨0, 1036⟩, ⟨0, 1036⟩], ⟨0, 2923200⟩⟩, [6, 12], [7, 8, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨51, 0⟩, ⟨42, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨104400, 0⟩⟩, [6, 7, 8, 12, 13], [9, 10, 11, 14, 15]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 74⟩, ⟨0, 0⟩], ⟨0, 1728⟩⟩, [6, 7, 8, 18], [12, 13, 14, 15, 16, 17, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 32640⟩⟩, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17], [18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2139, 0⟩, ⟨0, 5846⟩, ⟨0, 1036⟩], ⟨0, 3035520⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨910, 0⟩, ⟨3315, 0⟩, ⟨2730, 0⟩, ⟨2923, 0⟩, ⟨1887, 0⟩], ⟨6786000, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 1036⟩, ⟨0, 1887⟩, ⟨0, 1428⟩, ⟨0, 2923⟩, ⟨0, 1887⟩], ⟨0, 5348592⟩⟩, [9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 1728⟩⟩, [12, 13, 19], [16, 17, 20, 21]⟩,
      ⟨⟨![⟨0, 1036⟩, ⟨0, 1887⟩, ⟨0, 1428⟩, ⟨0, 2405⟩, ⟨0, 2405⟩], ⟨0, 5348592⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨629, 0⟩, ⟨560, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨792336, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [20], [21]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [10, 7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [7, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9], [11, 11, 12, 12, 12, 12, 12, 12, 9, 9, 9, 9], [4, 12, 12, 12, 12, 12, 12, 9, 9, 9, 9], [12, 12, 12, 12, 12, 12, 9, 9, 9, 9], [6, 7, 7, 13, 13, 9, 9, 9, 9], [7, 7, 13, 13, 9, 9, 9, 9], [4, 14, 14, 9, 9, 9, 9], [14, 14, 9, 9, 9, 9], [15, 9, 9, 9, 9], [9, 9, 9, 9], [8, 8, 8], [13, 13], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk177 massD6Chunk177_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨3, by decide⟩],
    95360024080275579828435825508024988527305229138600851671956112231313685544383725195755520⟩]

theorem geometryD6Chunk258_checked :
    geometryD6Chunk258.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk259 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5089, 5168, 5708, 6016, 6146, 7873], 10⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 617, 617, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![538, 538, 566, 617, 617, 724], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 5], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨146568, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨0, 37⟩, ⟨37, 0⟩], ⟨64872, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨64872, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨51, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨8, by decide⟩],
    95360024080275579828435825508024988527305229138775076243170595617290079889822478478868480⟩,
  ⟨⟨⟨![8105, 9456, 10497, 10887, 11027, 11228], 17⟩, [⟨![1392, 1698, 1920, 1930, 1930, 1930], 3⟩, ⟨![464, 520, 640, 640, 640, 696], 1⟩, ⟨![464, 566, 566, 668, 668, 668], 1⟩, ⟨![974, 1132, 1234, 1234, 1313, 1313], 2⟩, ⟨![464, 566, 594, 640, 668, 668], 1⟩, ⟨![464, 520, 640, 640, 668, 668], 1⟩, ⟨![1540, 1698, 1772, 1930, 1930, 1930], 3⟩, ⟨![464, 492, 640, 668, 668, 668], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 566, 640, 640, 645, 645], 1⟩, ⟨![464, 566, 640, 640, 640, 650], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 6, 3], ![0, 1, 8, 2, 9, 4], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨102, 0⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨69, 0⟩, ⟨0, 0⟩], ⟨103608, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 66952⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 69⟩, ⟨0, 0⟩], ⟨0, 72696⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 69⟩, ⟨0, 0⟩], ⟨0, 66952⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 103608⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 74⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 72696⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk178 massD6Chunk178_checked ⟨18, by decide⟩],
    95360024080275579828220145934675229205474196608500870844825481430250369837788259619438592⟩]

theorem geometryD6Chunk259_checked :
    geometryD6Chunk259.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
