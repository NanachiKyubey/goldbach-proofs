import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part06

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk086 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7818, 8382, 8776, 9000, 10435, 13189], 16⟩, [⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![515, 515, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 696, 798], 1⟩, ⟨![501, 501, 566, 566, 668, 798], 1⟩, ⟨![508, 508, 552, 552, 696, 784], 1⟩, ⟨![501, 501, 538, 566, 696, 798], 1⟩, ⟨![464, 538, 566, 566, 668, 798], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![464, 538, 538, 566, 640, 854], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![508, 508, 552, 552, 596, 884], 1⟩, ⟨![501, 501, 538, 566, 603, 891], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 552, 552, 552, 640, 840], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 6, 7], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 6, 3, 4], ![0, 9, 2, 6, 7, 4], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 11, 4, 5], ![0, 9, 10, 11, 12, 5], ![0, 9, 13, 6, 3, 4], ![0, 9, 13, 6, 7, 4], ![0, 9, 13, 14, 7, 4], ![0, 9, 13, 14, 11, 4], ![0, 9, 13, 10, 3, 4], ![0, 9, 13, 10, 11, 4], ![0, 15, 8, 2, 6, 7], ![0, 15, 9, 2, 6, 7], ![0, 15, 9, 13, 6, 7], ![0, 15, 9, 13, 14, 7]], [
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨58016, 0⟩⟩, [0, 4, 7, 8, 9], [1, 2, 5, 6, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨66976, 0⟩⟩, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [3, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 107⟩, ⟨0, 107⟩, ⟨0, 28⟩, ⟨0, 135⟩, ⟨0, 28⟩], ⟨0, 218176⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨107, 0⟩, ⟨0, 23⟩, ⟨84, 0⟩, ⟨0, 23⟩], ⟨76728, 0⟩⟩, [0, 1, 2, 3], [16, 17, 18, 19]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨17168, 0⟩⟩, [1, 5, 10], [2, 6, 11]⟩,
      ⟨⟨![⟨0, 3175⟩, ⟨0, 4743⟩, ⟨0, 1036⟩, ⟨0, 4995⟩, ⟨0, 1036⟩], ⟨0, 8072512⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨28, 0⟩, ⟨0, 135⟩, ⟨0, 28⟩], ⟨0, 130368⟩⟩, [4, 5, 6], [10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 3175⟩, ⟨0, 4743⟩, ⟨0, 3441⟩, ⟨0, 7400⟩, ⟨0, 1036⟩], ⟨0, 10727632⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 3175⟩, ⟨0, 4743⟩, ⟨0, 3441⟩, ⟨0, 0⟩, ⟨0, 1036⟩], ⟨0, 6539232⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 163⟩, ⟨0, 28⟩], ⟨0, 161280⟩⟩, [10, 11], [12, 13]⟩,
      ⟨⟨![⟨0, 2531⟩, ⟨0, 3315⟩, ⟨0, 0⟩, ⟨0, 4995⟩, ⟨0, 1036⟩], ⟨0, 6448064⟩⟩, [10, 11], [14, 15]⟩,
      ⟨⟨![⟨0, 883⟩, ⟨0, 1275⟩, ⟨0, 0⟩, ⟨0, 1275⟩, ⟨0, 308⟩], ⟨0, 2014432⟩⟩, [12], [13]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨0, 17168⟩⟩, [12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 50⟩, ⟨0, 7⟩], ⟨0, 36028⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2264⟩⟩, [17], [18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 1⟩], ⟨0, 3368⟩⟩, [18], [19]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [0, 0, 5, 5, 5, 6, 6, 6, 6, 6, 6, 1, 1, 1, 1], [4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 1, 1, 1, 1], [5, 5, 5, 6, 6, 6, 6, 6, 6, 1, 1, 1, 1], [7, 7, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [8, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [4, 9, 9, 10, 10, 1, 1, 1, 1], [9, 9, 10, 10, 1, 1, 1, 1], [11, 12, 12, 1, 1, 1, 1], [12, 12, 1, 1, 1, 1], [13, 1, 1, 1, 1], [1, 1, 1, 1], [14, 14, 14], [15, 15], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk042 massD6Chunk042_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨13, by decide⟩],
    95361242991177196069583310655006035763432686335712017592594459755353874353958151524450304⟩]

theorem geometryD6Chunk086_checked :
    geometryD6Chunk086.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk087 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5950, 6422, 6624, 6736, 8644, 8824], 12⟩, [⟨![464, 538, 566, 566, 733, 733], 1⟩, ⟨![464, 552, 552, 552, 740, 740], 1⟩, ⟨![492, 538, 538, 566, 733, 733], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 3], ![0, 1, 6, 7, 3, 4], ![0, 1, 6, 3, 4, 5], ![0, 6, 9, 10, 7, 4], ![0, 6, 9, 7, 8, 3], ![0, 6, 9, 7, 3, 4], ![0, 6, 11, 9, 10, 4], ![0, 6, 11, 9, 3, 4], ![0, 6, 11, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨0, 51⟩, ⟨0, 28⟩], ⟨0, 59360⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨9, 0⟩, ⟨37, 0⟩, ⟨0, 28⟩], ⟨0, 9552⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 23⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨0, 21952⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨8960, 0⟩⟩, [1, 2, 7, 8], [3, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨42, 0⟩, ⟨5, 0⟩, ⟨0, 37⟩, ⟨28, 0⟩], ⟨31504, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 296⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 21⟩, ⟨0, 7⟩, ⟨23, 0⟩, ⟨0, 14⟩], ⟨0, 15752⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨28, 0⟩, ⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨30912, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [7, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk043 massD6Chunk043_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨1, by decide⟩],
    95361242991177196069576570668339248103481096533889885910816448770421058440534214475513856⟩]

theorem geometryD6Chunk087_checked :
    geometryD6Chunk087.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk088 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6075, 6385, 6582, 6750, 8549, 8859], 12⟩, [⟨![492, 538, 538, 566, 696, 770], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![464, 552, 552, 552, 696, 784], 1⟩, ⟨![464, 538, 566, 566, 696, 770], 1⟩, ⟨![492, 538, 538, 566, 724, 742], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 8, 7, 3, 6], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 5, 6], ![0, 9, 2, 7, 3, 6], ![0, 9, 10, 2, 5, 6], ![0, 9, 10, 2, 7, 6], ![0, 9, 10, 5, 6, 11]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨4724, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 9⟩], ⟨2696, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨14, 0⟩, ⟨0, 9⟩], ⟨0, 38152⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨9, 0⟩], ⟨16200, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 5⟩, ⟨23, 0⟩, ⟨46, 0⟩, ⟨9, 0⟩], ⟨35096, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨74, 0⟩, ⟨9, 0⟩], ⟨66008, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 9⟩], ⟨0, 47112⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨23, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩, ⟨9, 0⟩], ⟨25160, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [7, 8], [8], []],
    [VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨11, by decide⟩],
    95361242991177196069576570668339248103484019537164547716652856101400864778905392750002176⟩,
  ⟨⟨⟨![5216, 5272, 5464, 5632, 7180, 7236], 10⟩, [⟨![538, 538, 538, 566, 710, 710], 1⟩, ⟨![515, 515, 538, 566, 733, 733], 1⟩, ⟨![501, 501, 566, 566, 733, 733], 1⟩, ⟨![508, 508, 552, 552, 740, 740], 1⟩, ⟨![515, 515, 538, 566, 719, 747], 1⟩, ⟨![501, 529, 538, 566, 733, 733], 1⟩, ⟨![538, 538, 566, 566, 696, 696], 1⟩, ⟨![552, 552, 552, 552, 696, 696], 1⟩, ⟨![538, 538, 538, 566, 696, 724], 1⟩, ⟨![510, 538, 538, 566, 724, 724], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 9], ![0, 6, 3, 8, 4, 5], ![0, 6, 3, 8, 9, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 16⟩, ⟨7, 0⟩, ⟨7, 0⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 30424⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨4724, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨32, 0⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨83, 0⟩, ⟨46, 0⟩], ⟨101696, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩], ⟨0, 18896⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk044 massD6Chunk044_checked ⟨16, by decide⟩],
    95361242991177196069576570668339248103484018823540701363673074028582908582833011646529536⟩]

theorem geometryD6Chunk088_checked :
    geometryD6Chunk088.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
