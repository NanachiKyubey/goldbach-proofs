import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part09

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk146 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6073, 6313, 6550, 6875, 7055, 10334], 12⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![538, 538, 538, 566, 566, 854], 1⟩, ⟨![492, 538, 538, 566, 612, 854], 1⟩, ⟨![515, 515, 538, 566, 589, 877], 1⟩, ⟨![492, 538, 538, 566, 566, 900], 1⟩, ⟨![1568, 1568, 1568, 1744, 1744, 2608], 3⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 3, 5]], [
      ⟨⟨![⟨0, 14⟩, ⟨0, 14⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨3440, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 28⟩, ⟨23, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩], ⟨18896, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 49808⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk069 massD6Chunk069_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk069 massD6Chunk069_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk069 massD6Chunk069_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨1, by decide⟩],
    95361238248333220909105206118871714407591640839112557647064764615539067196629063055704064⟩,
  ⟨⟨⟨![6566, 7570, 7734, 8815, 8865, 10850], 14⟩, [⟨![464, 552, 552, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![464, 520, 520, 640, 640, 816], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![2384, 2728, 2728, 3136, 3136, 3888], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 7⟩, ⟨0, 16⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 21656⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 7248⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨9, 0⟩, ⟨0, 9⟩, ⟨0, 14⟩, ⟨14, 0⟩], ⟨23664, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7888, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨6, by decide⟩],
    95361238248333220909111942814529387425128223238170232471758969568325596640657129355608064⟩]

theorem geometryD6Chunk146_checked :
    geometryD6Chunk146.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk147 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9396, 10483, 11098, 12471, 12613, 15939], 20⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 520, 520, 640, 640, 816], 1⟩, ⟨![464, 552, 552, 624, 624, 784], 1⟩, ⟨![464, 552, 552, 608, 640, 784], 1⟩, ⟨![2384, 2728, 2728, 3136, 3136, 3888], 5⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![464, 464, 520, 640, 640, 872], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 7, 6, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 10, 11, 12, 13], ![0, 9, 10, 14, 15, 13], ![0, 9, 10, 14, 12, 13], ![0, 9, 11, 2, 3, 4], ![0, 9, 11, 12, 3, 4], ![0, 9, 11, 12, 13, 4], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 3, 6, 5], ![0, 11, 2, 7, 6, 5], ![0, 11, 12, 3, 4, 5], ![0, 11, 12, 3, 6, 5], ![0, 11, 12, 13, 4, 5]], [
      ⟨⟨![⟨0, 476⟩, ⟨69, 0⟩, ⟨84, 0⟩, ⟨153, 0⟩, ⟨153, 0⟩], ⟨54536, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1428⟩, ⟨207, 0⟩, ⟨252, 0⟩, ⟨851, 0⟩, ⟨67, 0⟩], ⟨163608, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 644⟩, ⟨207, 0⟩, ⟨252, 0⟩, ⟨851, 0⟩, ⟨851, 0⟩], ⟨1029144, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 22696⟩⟩, [0, 1, 2, 3], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 75952⟩⟩, [4], [5, 6, 7]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 28624⟩⟩, [4], [8, 9, 10]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨60, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨102664, 0⟩⟩, [4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 12400⟩⟩, [5], [6, 7]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨37, 0⟩, ⟨37, 0⟩], ⟨68704, 0⟩⟩, [5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨23, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨12400, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨581, 0⟩, ⟨0, 184⟩, ⟨0, 0⟩, ⟨0, 506⟩, ⟨0, 86⟩], ⟨0, 194672⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨581, 0⟩, ⟨0, 184⟩, ⟨0, 0⟩, ⟨0, 296⟩, ⟨0, 296⟩], ⟨0, 194672⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 560⟩, ⟨69, 0⟩, ⟨180, 0⟩, ⟨111, 0⟩, ⟨111, 0⟩], ⟨16136, 0⟩⟩, [11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 1680⟩, ⟨207, 0⟩, ⟨540, 0⟩, ⟨851, 0⟩, ⟨0, 185⟩], ⟨48408, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨1680, 0⟩, ⟨0, 207⟩, ⟨644, 0⟩, ⟨0, 851⟩, ⟨185, 0⟩], ⟨621736, 0⟩⟩, [11, 12, 13], [14, 15, 16]⟩,
      ⟨⟨![⟨1680, 0⟩, ⟨0, 207⟩, ⟨644, 0⟩, ⟨0, 333⟩, ⟨0, 333⟩], ⟨621736, 0⟩⟩, [14, 15], [16]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 7], [8, 8, 9, 9, 9, 7, 7, 7, 7, 7, 7], [10, 9, 9, 9, 7, 7, 7, 7, 7, 7], [9, 9, 9, 7, 7, 7, 7, 7, 7], [11, 11, 7, 7, 7, 7, 7, 7], [12, 7, 7, 7, 7, 7, 7], [7, 7, 7, 7, 7, 7], [13, 14, 15, 15, 15], [14, 15, 15, 15], [15, 15, 15], [13, 16], [16], []],
    [VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk070 massD6Chunk070_checked ⟨23, by decide⟩],
    95361238248333220909111942814529387425128223282771722868817680550196576727150858961158144⟩]

theorem geometryD6Chunk147_checked :
    geometryD6Chunk147.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
