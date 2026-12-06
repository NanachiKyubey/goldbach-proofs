import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk226 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6603, 6920, 8012, 8249, 8716, 11900], 14⟩, [⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 37⟩], ⟨0, 44648⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 60104⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 760⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 51⟩], ⟨0, 60104⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 0⟩], ⟨0, 3800⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨14, by decide⟩],
    95360024080275579828442621544690772200799033723295478877366798080309607126668727633838080⟩,
  ⟨⟨⟨![5691, 5860, 6954, 7318, 7494, 9883], 12⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 102664⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 162024⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 21144⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨19, by decide⟩],
    95360024080275579828442621441846737368223656088435680396317908132912221179132332403064832⟩]

theorem geometryD6Chunk226_checked :
    geometryD6Chunk226.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk227 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6693, 7010, 8012, 8339, 8626, 11720], 14⟩, [⟨![501, 501, 566, 603, 603, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 110504⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 162024⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 21144⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 51⟩], ⟨0, 125960⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 42⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 0⟩], ⟨0, 69656⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨29, by decide⟩],
    95360024080275579828442621441846737368223656088609904967532391518888615524571085686177792⟩,
  ⟨⟨⟨![2878, 2978, 3592, 3622, 3706, 4824], 6⟩, [⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨30, by decide⟩],
    95360024080275579828435881455179949708274989334663925488649498846806586036012056517279744⟩]

theorem geometryD6Chunk227_checked :
    geometryD6Chunk227.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk228 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4882, 5130, 5782, 5849, 6044, 8313], 10⟩, [⟨![538, 538, 566, 566, 566, 826], 1⟩, ⟨![504, 504, 600, 600, 600, 792], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 538, 566, 566, 640, 826], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![501, 501, 566, 603, 603, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 51⟩], ⟨0, 162024⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 65⟩, ⟨0, 88⟩, ⟨0, 37⟩, ⟨0, 0⟩], ⟨0, 105720⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨7, 0⟩, ⟨0, 0⟩], ⟨0, 8490⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk154 massD6Chunk154_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨1, by decide⟩],
    95360024080275579828435881455179949708274989334838150059863982232782980381450809800392704⟩,
  ⟨⟨⟨![2790, 3186, 3414, 3807, 3825, 4578], 6⟩, [⟨![464, 538, 566, 640, 640, 752], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨2, by decide⟩],
    95360024080275579828442618150837622725811571733895824884558187185569509825478876100296704⟩]

theorem geometryD6Chunk228_checked :
    geometryD6Chunk228.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk229 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7506, 8173, 9210, 9893, 10063, 12755], 16⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 520, 566, 640, 640, 770], 1⟩, ⟨![464, 520, 584, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 631, 631, 770], 1⟩, ⟨![464, 538, 566, 622, 640, 770], 1⟩, ⟨![470, 532, 566, 634, 634, 764], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![464, 538, 566, 617, 617, 798], 1⟩, ⟨![464, 538, 566, 594, 640, 798], 1⟩, ⟨![487, 515, 566, 617, 617, 798], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 524, 580, 580, 640, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![464, 510, 566, 594, 640, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 9, 10], ![0, 6, 7, 8, 11, 10], ![0, 6, 7, 12, 11, 10], ![0, 13, 14, 15, 9, 10], ![0, 13, 14, 8, 9, 10], ![0, 13, 14, 8, 11, 10], ![0, 13, 7, 8, 9, 10], ![0, 13, 7, 8, 11, 10], ![0, 13, 7, 12, 11, 10]], [
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨28, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 22696⟩⟩, [0], [1, 2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 28⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 38544⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩], ⟨0, 28624⟩⟩, [1], [5, 6, 7]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 102664⟩⟩, [1, 2, 3, 4, 5, 6, 7], [8, 9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨1680, 0⟩, ⟨0, 207⟩, ⟨0, 0⟩, ⟨0, 851⟩, ⟨185, 0⟩], ⟨257232, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 68704⟩⟩, [2, 3, 4], [5, 6, 7]⟩,
      ⟨⟨![⟨560, 0⟩, ⟨0, 69⟩, ⟨0, 0⟩, ⟨0, 111⟩, ⟨0, 111⟩], ⟨85744, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 81696⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 0⟩, ⟨0, 23⟩, ⟨0, 51⟩], ⟨0, 81696⟩⟩, [5, 6], [7]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨23, 0⟩, ⟨60, 0⟩, ⟨23, 0⟩, ⟨0, 0⟩], ⟨46360, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨23, 0⟩, ⟨60, 0⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨46360, 0⟩⟩, [8, 9, 10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5242, 0⟩⟩, [9, 11], [10, 12]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨0, 0⟩, ⟨30, 0⟩, ⟨7, 0⟩, ⟨0, 7⟩], ⟨10484, 0⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 4], [5, 5, 6, 6, 6, 4, 4, 4, 4, 4, 4], [7, 6, 6, 6, 4, 4, 4, 4, 4, 4], [6, 6, 6, 4, 4, 4, 4, 4, 4], [8, 9, 4, 4, 4, 4, 4, 4], [9, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [10, 10, 11, 11, 11], [12, 11, 11, 11], [11, 11, 11], [12, 13], [13], []],
    [VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk155 massD6Chunk155_checked ⟨16, by decide⟩],
    95360024080275579828442618150837622725811571778497315281616898167440489911972605705846784⟩]

theorem geometryD6Chunk229_checked :
    geometryD6Chunk229.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
