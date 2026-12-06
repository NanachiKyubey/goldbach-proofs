import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part03

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk055 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6994, 7484, 7728, 7840, 8208, 12146], 14⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![478, 538, 552, 552, 566, 914], 1⟩, ⟨![464, 552, 552, 552, 566, 914], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![538, 552, 552, 552, 566, 840], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![538, 538, 552, 552, 566, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 6, 7], ![0, 1, 2, 4, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 1, 8, 4, 6, 7], ![0, 1, 8, 4, 5, 7], ![0, 1, 8, 9, 4, 6], ![0, 1, 8, 10, 4, 5], ![0, 1, 8, 10, 9, 4], ![0, 11, 8, 4, 6, 7], ![0, 11, 8, 4, 5, 7], ![0, 11, 8, 9, 4, 6], ![0, 11, 8, 10, 4, 5], ![0, 11, 8, 10, 9, 4], ![0, 11, 12, 9, 4, 6], ![0, 11, 12, 4, 6, 7], ![0, 11, 12, 4, 5, 7], ![0, 11, 12, 13, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨538, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 3440⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 15064⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 10972⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 97⟩, ⟨28, 0⟩], ⟨0, 21944⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩, ⟨14, 0⟩], ⟨4484, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨616, 0⟩, ⟨1036, 0⟩, ⟨0, 851⟩, ⟨0, 1369⟩, ⟨616, 0⟩], ⟨0, 19088⟩⟩, [4, 5], [7, 8]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨7, 0⟩], ⟨0, 13214⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 23⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [7, 12], [8, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 23⟩, ⟨28, 0⟩], ⟨15848, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1670, 0⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨88, 0⟩], ⟨116048, 0⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨22988, 0⟩⟩, [9, 10, 11, 12, 13], [14]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 23⟩, ⟨0, 37⟩, ⟨0, 74⟩], ⟨0, 100592⟩⟩, [9, 10, 11, 12, 13], [15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 7532⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 1670⟩⟩, [14], [15, 16, 17]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 23⟩], ⟨0, 42372⟩⟩, [15], [16]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 30⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 37⟩], ⟨0, 50296⟩⟩, [15, 16], [17]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3], [6, 7, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3], [7, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3], [9, 9, 3, 3, 3, 3, 3, 3, 3, 3, 3], [10, 3, 3, 3, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3, 3, 3, 3], [11, 12, 13, 13, 14, 15, 15, 15], [12, 13, 13, 14, 15, 15, 15], [16, 16, 14, 15, 15, 15], [10, 14, 15, 15, 15], [14, 15, 15, 15], [17, 17, 17], [18, 19], [19], []],
    [VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk018 massD6Chunk018_checked ⟨25, by decide⟩],
    95361242991177196069576570668339260363448346509051129551702267671721708160750853107482624⟩]

theorem geometryD6Chunk055_checked :
    geometryD6Chunk055.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
