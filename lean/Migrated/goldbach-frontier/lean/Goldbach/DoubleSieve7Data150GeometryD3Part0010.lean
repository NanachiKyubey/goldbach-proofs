import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD3Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D3Packet0010 : List (ChamberPacket 2) := [
  ⟨⟨⟨![3324, 3828, 7248], 4⟩, [⟨![786, 1014, 1800], 1⟩, ⟨![888, 912, 1800], 1⟩, ⟨![864, 912, 1824], 1⟩, ⟨![786, 990, 1824], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩], ⟨0, 26544⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨249, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨250, by decide⟩],
    9903501498603524066033742080⟩,
  ⟨⟨⟨![3267, 3771, 7362], 4⟩, [⟨![786, 990, 1824], 1⟩, ⟨![864, 912, 1824], 1⟩, ⟨![831, 912, 1857], 1⟩, ⟨![786, 957, 1857], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 26⟩, ⟨0, 15⟩], ⟨0, 35286⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨251, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨252, by decide⟩],
    9903501498603524065765306624⟩,
  ⟨⟨⟨![2403, 2781, 5616], 3⟩, [⟨![786, 912, 1902], 1⟩, ⟨![786, 957, 1857], 1⟩, ⟨![831, 912, 1857], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨253, by decide⟩],
    9903501498603524065631088896⟩,
  ⟨⟨⟨![2655, 3303, 4842], 3⟩, [⟨![900, 1116, 1584], 1⟩, ⟨![900, 1071, 1629], 1⟩, ⟨![855, 1116, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨254, by decide⟩],
    9903501461710035935257629440⟩,
  ⟨⟨⟨![3453, 4317, 6630], 4⟩, [⟨![900, 1071, 1629], 1⟩, ⟨![855, 1116, 1629], 1⟩, ⟨![798, 1116, 1686], 1⟩, ⟨![900, 1014, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩], ⟨0, 49914⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨255, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨256, by decide⟩],
    9903501461710035926667694848⟩,
  ⟨⟨⟨![4113, 5331, 8556], 5⟩, [⟨![786, 1116, 1698], 1⟩, ⟨![786, 1071, 1743], 1⟩, ⟨![843, 1014, 1743], 1⟩, ⟨![900, 1014, 1686], 1⟩, ⟨![798, 1116, 1686], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨34, 0⟩, ⟨19, 0⟩], ⟨47928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1902, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨19, 0⟩], ⟨34566, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨257, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨258, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨259, by decide⟩],
    9903501461710035922372727552⟩,
  ⟨⟨⟨![3225, 4137, 7038], 4⟩, [⟨![786, 1071, 1743], 1⟩, ⟨![843, 1014, 1743], 1⟩, ⟨![810, 1014, 1776], 1⟩, ⟨![786, 1038, 1776], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 8⟩], ⟨0, 23502⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨260, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨261, by decide⟩],
    9903501461710035920225243904⟩,
  ⟨⟨⟨![2382, 3066, 5352], 3⟩, [⟨![786, 1014, 1800], 1⟩, ⟨![786, 1038, 1776], 1⟩, ⟨![810, 1014, 1776], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨262, by decide⟩],
    9903501461710035919151502080⟩,
  ⟨⟨⟨![3498, 4488, 6414], 4⟩, [⟨![900, 1116, 1584], 1⟩, ⟨![900, 1128, 1572], 1⟩, ⟨![843, 1128, 1629], 1⟩, ⟨![855, 1116, 1629], 1⟩], [![0, 1, 2], ![0, 3, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 19⟩], ⟨0, 24804⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨263, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨264, by decide⟩],
    9903501443263291861547553536⟩,
  ⟨⟨⟨![3282, 4488, 6630], 4⟩, [⟨![855, 1116, 1629], 1⟩, ⟨![786, 1128, 1686], 1⟩, ⟨![798, 1116, 1686], 1⟩, ⟨![843, 1128, 1629], 1⟩], [![0, 1, 2], ![0, 3, 1]], [
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩], ⟨29088, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨265, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨266, by decide⟩],
    9903501443263291852957618944⟩,
  ⟨⟨⟨![2370, 3360, 5070], 3⟩, [⟨![786, 1116, 1698], 1⟩, ⟨![786, 1128, 1686], 1⟩, ⟨![798, 1116, 1686], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨267, by decide⟩],
    9903501443263291848662651648⟩,
  ⟨⟨⟨![2628, 3528, 4644], 3⟩, [⟨![900, 1200, 1500], 1⟩, ⟨![900, 1128, 1572], 1⟩, ⟨![828, 1200, 1572], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨268, by decide⟩],
    9903501434039919841872643840⟩,
  ⟨⟨⟨![4143, 5841, 8016], 5⟩, [⟨![786, 1200, 1614], 1⟩, ⟨![786, 1185, 1629], 1⟩, ⟨![843, 1128, 1629], 1⟩, ⟨![900, 1128, 1572], 1⟩, ⟨![828, 1200, 1572], 1⟩], [![0, 1, 2], ![0, 3, 2], ![0, 3, 4]], [
      ⟨⟨![⟨24, 0⟩, ⟨19, 0⟩], ⟨41664, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩], ⟨1986, 0⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨19, 0⟩], ⟨32232, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨269, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨270, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨271, by decide⟩],
    9903501434039919824692777728⟩,
  ⟨⟨⟨![2415, 3441, 4944], 3⟩, [⟨![786, 1128, 1686], 1⟩, ⟨![786, 1185, 1629], 1⟩, ⟨![843, 1128, 1629], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨272, by decide⟩],
    9903501434039919816102843136⟩,
  ⟨⟨⟨![2682, 4032, 4086], 3⟩, [⟨![900, 1350, 1350], 1⟩, ⟨![900, 1332, 1368], 1⟩, ⟨![882, 1350, 1368], 1⟩], [![0, 1, 2]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD3Chunk0001 w150MassD3Chunk0001_checked ⟨273, by decide⟩],
    9903501429428233857804994304⟩]

theorem w150D3Packet0010_checked : w150D3Packet0010.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D3Packet0010_volume :
    volumeSumCheck (packetsToGeometry w150D3Packet0010) 51840000 106272 = true := by decide +kernel


end Goldbach.DS7.Finite
