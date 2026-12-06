import Goldbach.DoubleSieve6ChambersPacket
import Goldbach.DoubleSieve6Data225Tables
import Goldbach.DoubleSieve6Data225MassD6Part19
import Goldbach.DoubleSieve6Data225MassD6Part20

namespace Goldbach.DS6.Finite

set_option maxRecDepth 12000
set_option maxHeartbeats 0

def geometryD6Chunk221 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5147, 5210, 6416, 6722, 6828, 9277], 11⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 600, 600, 600, 872], 1⟩, ⟨![464, 464, 566, 617, 617, 872], 1⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 3, 4, 6, 7], ![0, 1, 3, 4, 5, 7], ![0, 1, 3, 8, 6, 7], ![0, 9, 1, 8, 6, 7]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨37976, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨60, 0⟩, ⟨14, 0⟩, ⟨37, 0⟩], ⟨66600, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 20⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 22200⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨22200, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨10, by decide⟩],
    95360024080275579828442621544690772990992046982095196897175000568706663218159464581431296⟩]

theorem geometryD6Chunk221_checked :
    geometryD6Chunk221.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk222 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8919, 9102, 10916, 11171, 11397, 16895], 19⟩, [⟨![1392, 1392, 1744, 1744, 1744, 2784], 3⟩, ⟨![464, 464, 600, 600, 600, 872], 1⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 464, 566, 617, 617, 872], 1⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![487, 487, 566, 566, 566, 928], 1⟩, ⟨![464, 510, 566, 566, 566, 928], 1⟩, ⟨![464, 464, 566, 589, 589, 928], 1⟩, ⟨![464, 464, 566, 566, 612, 928], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 2, 3, 6], ![0, 9, 2, 3, 4, 5], ![0, 9, 2, 3, 6, 5], ![0, 9, 2, 7, 4, 5], ![0, 9, 10, 3, 4, 5], ![0, 9, 10, 3, 6, 5], ![0, 9, 10, 11, 6, 5], ![0, 12, 8, 2, 3, 6], ![0, 12, 9, 10, 3, 6], ![0, 12, 9, 10, 11, 6], ![0, 12, 9, 2, 3, 6], ![0, 12, 13, 9, 10, 3], ![0, 12, 13, 9, 2, 3], ![0, 12, 13, 8, 2, 3], ![0, 12, 13, 14, 9, 2], ![0, 12, 13, 14, 8, 2], ![0, 12, 13, 14, 15, 9]], [
      ⟨⟨![⟨51, 0⟩, ⟨0, 51⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨14, 0⟩], ⟨0, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 23⟩, ⟨37, 0⟩, ⟨0, 14⟩], ⟨0, 47328⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨0, 22⟩, ⟨0, 22⟩, ⟨0, 1⟩], ⟨0, 6672⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 107⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 88944⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨633, 0⟩, ⟨0, 115⟩, ⟨0, 440⟩, ⟨0, 0⟩, ⟨0, 115⟩], ⟨0, 82288⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 259⟩, ⟨0, 259⟩, ⟨440, 0⟩, ⟨0, 0⟩, ⟨115, 0⟩], ⟨82288, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨777, 0⟩, ⟨777, 0⟩, ⟨0, 814⟩, ⟨0, 506⟩, ⟨0, 345⟩], ⟨0, 246864⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 88⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 85872⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨1899, 0⟩, ⟨0, 345⟩, ⟨0, 814⟩, ⟨0, 506⟩, ⟨0, 345⟩], ⟨0, 246864⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨51, 0⟩, ⟨130, 0⟩, ⟨0, 14⟩, ⟨37, 0⟩], ⟨136272, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨0, 102⟩, ⟨0, 0⟩, ⟨0, 107⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 136272⟩⟩, [10], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2601, 0⟩, ⟨1173, 0⟩, ⟨4810, 0⟩, ⟨0, 322⟩, ⟨1173, 0⟩], ⟨5042064, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 1887⟩, ⟨0, 1887⟩, ⟨0, 4810⟩, ⟨322, 0⟩, ⟨0, 1173⟩], ⟨0, 5042064⟩⟩, [11, 12, 14], [13, 15]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 23⟩, ⟨0, 88⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 98864⟩⟩, [11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 130⟩, ⟨14, 0⟩, ⟨0, 37⟩], ⟨0, 136272⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 88⟩, ⟨0, 0⟩, ⟨0, 23⟩], ⟨0, 98864⟩⟩, [14, 15], [17, 18, 19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 107⟩, ⟨0, 23⟩, ⟨0, 23⟩], ⟨0, 136272⟩⟩, [16], [17, 18, 19]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨23, 0⟩, ⟨51, 0⟩, ⟨0, 5⟩], ⟨61456, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 51⟩, ⟨0, 23⟩], ⟨0, 98864⟩⟩, [17], [19]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 79⟩, ⟨0, 23⟩], ⟨0, 136272⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4], [5, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [5, 9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [9, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [8, 8, 8, 8, 8, 8, 8, 8, 8, 8], [10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 13, 14, 14, 14, 14, 14, 14], [13, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [13, 15, 16, 16, 16], [15, 16, 16, 16], [17, 17, 17], [18, 19], [20], []],
    [VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨30, by decide⟩],
    95360024080275579828442621544690772990992046982269421468389483954683057563598217864544256⟩]

theorem geometryD6Chunk222_checked :
    geometryD6Chunk222.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk223 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6145, 6208, 7540, 7925, 8101, 10881], 13⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 60⟩, ⟨0, 14⟩, ⟨0, 37⟩], ⟨0, 66600⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 60⟩, ⟨0, 14⟩, ⟨0, 102⟩], ⟨0, 168520⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 24428⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨48856, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk152 massD6Chunk152_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨3, by decide⟩],
    95360024080275579828442621544690772967046804156065683485325828269487804590599535442526208⟩,
  ⟨⟨⟨![7147, 7284, 8598, 8909, 9196, 12866], 15⟩, [⟨![501, 501, 566, 566, 603, 863], 1⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 464, 580, 580, 640, 872], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![464, 464, 566, 594, 640, 872], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩, ⟨![464, 464, 566, 566, 640, 900], 1⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 60⟩, ⟨0, 14⟩, ⟨0, 102⟩], ⟨0, 168520⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 65⟩, ⟨0, 37⟩, ⟨0, 37⟩, ⟨0, 102⟩], ⟨0, 168520⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 24428⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨48856, 0⟩⟩, [1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 102⟩], ⟨0, 146568⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 37⟩, ⟨0, 23⟩, ⟨0, 102⟩], ⟨0, 146568⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [2, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨13, by decide⟩],
    95360024080275579828442621544690772967046804156239908056540311655464198936038288725639168⟩]

theorem geometryD6Chunk223_checked :
    geometryD6Chunk223.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

def geometryD6Chunk224 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6198, 6261, 7540, 7978, 8048, 10775], 13⟩, [⟨![464, 464, 566, 640, 640, 826], 1⟩, ⟨![464, 464, 640, 640, 640, 752], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 23⟩, ⟨0, 23⟩, ⟨0, 60⟩, ⟨0, 37⟩, ⟨0, 37⟩], ⟨0, 102664⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨13, 0⟩], ⟨0, 6792⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨18, by decide⟩],
    95360024080275579828442621441846738134471426521380109575491421708066812988501893494865920⟩,
  ⟨⟨⟨![7237, 7374, 8598, 8999, 9106, 12686], 15⟩, [⟨![501, 501, 566, 603, 603, 826], 1⟩, ⟨![487, 487, 566, 617, 617, 826], 1⟩, ⟨![494, 494, 580, 610, 610, 812], 1⟩, ⟨![464, 504, 600, 600, 600, 832], 1⟩, ⟨![484, 484, 600, 600, 600, 832], 1⟩, ⟨![488, 488, 592, 592, 616, 824], 1⟩, ⟨![464, 487, 566, 617, 617, 849], 1⟩, ⟨![951, 951, 1132, 1234, 1234, 1698], 2⟩, ⟨![1438, 1438, 1698, 1828, 1874, 2524], 3⟩, ⟨![464, 538, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 566, 900], 1⟩, ⟨![501, 501, 566, 566, 603, 863], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 6, 3, 4, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 11, 8, 5]], [
      ⟨⟨![⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 28⟩, ⟨0, 28⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 110504⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 102⟩, ⟨0, 60⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 146568⟩⟩, [1, 4], [2, 3, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 13⟩, ⟨13, 0⟩], ⟨0, 6792⟩⟩, [2, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨0, 79⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨0, 37⟩], ⟨0, 110504⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨0, 37⟩, ⟨0, 65⟩, ⟨65, 0⟩], ⟨2104, 0⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 2, 4, 4, 4], [3, 4, 4, 4], [4, 4, 4], [3, 5], [5], []],
    [VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk massD6Chunk153 massD6Chunk153_checked ⟨28, by decide⟩],
    95360024080275579828442621441846738134471426521554334146705905094043207333940646777978880⟩]

theorem geometryD6Chunk224_checked :
    geometryD6Chunk224.all (fun row => row.check compactGrid [2, 3, 4, 5]) = true := by
  decide +kernel

end Goldbach.DS6.Finite
