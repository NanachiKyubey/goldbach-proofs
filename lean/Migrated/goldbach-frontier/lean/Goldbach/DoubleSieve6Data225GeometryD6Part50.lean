import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part21

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk246 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4435, 4583, 5168, 5427, 6375, 6412], 9⟩, [⟨![1002, 1002, 1132, 1206, 1429, 1429], 2⟩, ⟨![464, 538, 566, 640, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![1466, 1540, 1698, 1772, 2162, 2162], 3⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨9, by decide⟩],
    95360024080275579828435878164170822805898577339389356757133778624172449536373241642221568⟩]

theorem geometryD6Chunk246_checked :
    geometryD6Chunk246.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk247 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8705, 9323, 10416, 10895, 11660, 13801], 18⟩, [⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![464, 464, 640, 640, 696, 696], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![501, 501, 566, 603, 696, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![473, 538, 566, 631, 631, 761], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 7, 8, 3, 4], ![0, 9, 1, 3, 4, 5], ![0, 9, 1, 3, 6, 5], ![0, 9, 1, 8, 3, 4], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 6, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 10, 13, 4, 5], ![0, 9, 10, 13, 12, 5], ![0, 9, 14, 8, 3, 4], ![0, 9, 14, 10, 3, 4], ![0, 9, 14, 10, 13, 4], ![0, 9, 10, 13, 15, 12], ![0, 9, 10, 16, 15, 12], ![0, 9, 10, 16, 11, 12], ![0, 9, 14, 17, 16, 15], ![0, 9, 14, 10, 13, 15], ![0, 9, 14, 10, 16, 15]], [
      ⟨⟨![⟨0, 28⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 40848⟩⟩, [0, 4], [1, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨102, 0⟩, ⟨93, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨143520, 0⟩⟩, [0, 1, 4, 5], [2, 6]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨65, 0⟩, ⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨61072, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 82448⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 39600⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 51⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 104400⟩⟩, [4, 5, 6], [7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 518⟩, ⟨0, 1887⟩, ⟨0, 1428⟩, ⟨0, 1887⟩, ⟨0, 2405⟩], ⟨0, 4776720⟩⟩, [4, 5, 6], [13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 32640⟩⟩, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨63552, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 88⟩, ⟨0, 42⟩, ⟨0, 74⟩, ⟨0, 37⟩], ⟨0, 145248⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨196, 0⟩, ⟨0, 1173⟩, ⟨0, 966⟩, ⟨0, 333⟩, ⟨0, 851⟩], ⟨0, 1829328⟩⟩, [7, 8], [11, 12]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨39120, 0⟩⟩, [7, 8, 9, 10, 11, 12, 16, 17, 18], [13, 14, 15, 19, 20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 104400⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨40848, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 910⟩, ⟨0, 3315⟩, ⟨0, 1176⟩, ⟨0, 3441⟩, ⟨0, 1036⟩], ⟨0, 5578320⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 518⟩, ⟨0, 1887⟩, ⟨0, 1680⟩, ⟨0, 851⟩, ⟨0, 333⟩], ⟨0, 2948880⟩⟩, [13], [14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 629⟩, ⟨0, 560⟩, ⟨0, 111⟩, ⟨0, 111⟩], ⟨0, 792336⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 40848⟩⟩, [16], [17, 18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨0, 8208⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨23, 0⟩, ⟨37, 0⟩], ⟨0, 13728⟩⟩, [19], [20, 21]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨51, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 1728⟩⟩, [20], [21]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [0, 1, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7], [1, 5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7], [5, 5, 5, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7, 7, 7], [9, 9, 10, 10, 11, 11, 11, 7, 7, 7, 7, 7, 7], [12, 13, 13, 11, 11, 11, 7, 7, 7, 7, 7, 7], [13, 13, 11, 11, 11, 7, 7, 7, 7, 7, 7], [14, 11, 11, 11, 7, 7, 7, 7, 7, 7], [11, 11, 11, 7, 7, 7, 7, 7, 7], [15, 15, 7, 7, 7, 7, 7, 7], [16, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [17, 17, 11, 11, 11], [18, 11, 11, 11], [11, 11, 11], [19, 19], [20], []],
    [VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk165 massD6Chunk165_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨11, by decide⟩],
    95360024080275579828435878164170822805898578097614693507172271678861385818939352351244288⟩]

theorem geometryD6Chunk247_checked :
    geometryD6Chunk247.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk248 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5906, 6267, 6854, 7088, 7500, 9585], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 538, 566, 566, 668, 724], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![501, 501, 566, 603, 631, 798], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![487, 538, 566, 617, 617, 775], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 4], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 9, 3, 4], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 7, 4, 5], ![0, 10, 11, 7, 4, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 23⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 74808⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨40848, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨51, 0⟩, ⟨88, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨105720, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 22⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16218⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨14, 0⟩, ⟨44, 0⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨40164, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩], ⟨71760, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 28⟩, ⟨0, 88⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 105720⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 23⟩, ⟨0, 37⟩], ⟨0, 131112⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 5, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [6, 7, 8], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk166 massD6Chunk166_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨2, by decide⟩],
    95360024080275579828435878164170822805898578097788918078386755064837780164378105634357248⟩,
  ⟨⟨⟨![5173, 6134, 6833, 6925, 7139, 7396], 11⟩, [⟨![464, 566, 640, 640, 645, 645], 1⟩, ⟨![464, 520, 640, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 668, 668], 1⟩, ⟨![974, 1132, 1234, 1234, 1313, 1313], 2⟩, ⟨![464, 566, 594, 640, 668, 668], 1⟩, ⟨![464, 520, 640, 640, 668, 668], 1⟩, ⟨![487, 566, 617, 617, 617, 696], 1⟩, ⟨![464, 566, 594, 640, 640, 696], 1⟩, ⟨![464, 566, 617, 617, 640, 696], 1⟩, ⟨![464, 566, 640, 640, 640, 650], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 4], ![0, 1, 6, 7, 2, 4], ![0, 1, 6, 7, 2, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 23⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 66952⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 46⟩], ⟨0, 41784⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨5, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 46⟩], ⟨0, 103608⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 51⟩, ⟨0, 46⟩], ⟨0, 103608⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk167 massD6Chunk167_checked ⟨7, by decide⟩],
    95360024080275579828220198590821063484067545567514712680041640877798070112343886774927360⟩]

theorem geometryD6Chunk248_checked :
    geometryD6Chunk248.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
