import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0203 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7368, 7968, 8016, 8232, 11616], 12⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 1320⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 12540⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2, 9], [3, 4, 5, 6, 7, 8, 10, 11]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 112356⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 37116⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [3, 4, 5, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 39036⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨8016, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 41076⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [5, 7, 7, 6, 6, 6], [7, 7, 6, 6, 6], [8, 6, 6, 6], [6, 6, 6], [2, 2], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨16, by decide⟩],
    14134775043854947337152168718656954183185193482715345137381690585416466432⟩,
  ⟨⟨⟨![4482, 5976, 6012, 6534, 9396], 9⟩, [⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨12336, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨1116, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨22, by decide⟩],
    14134775043854947337152168718656867070899261722468698495053458377554264064⟩,
  ⟨⟨⟨![4632, 6624, 6672, 7422, 10650], 10⟩, [⟨![456, 660, 660, 786, 1038], 1⟩, ⟨![456, 672, 672, 786, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 786, 1014], 1⟩, ⟨![468, 660, 672, 786, 1014], 1⟩, ⟨![456, 660, 672, 786, 1026], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩, ⟨![456, 660, 660, 708, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨13, 0⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨4, 0⟩], ⟨9072, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 4⟩], ⟨0, 31512⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨19632, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨8412, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨30, by decide⟩],
    14134775043854947337152168718656867070899261732372218809336500576713703424⟩]

theorem w150D5Packet0203_fast : w150D5Packet0203.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0203_checked : w150D5Packet0203.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0203_fast

theorem w150D5Packet0203_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0203) 96745881600000000 288064512 = true := by decide +kernel

def w150D5Packet0204 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7188, 9288, 9348, 9600, 14976], 14⟩, [⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![558, 660, 660, 708, 1014], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![558, 672, 672, 684, 1014], 1⟩, ⟨![558, 660, 672, 696, 1014], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 4], ![0, 2, 7, 3, 4], ![0, 2, 7, 8, 4], ![0, 9, 5, 2, 4], ![0, 9, 5, 6, 4], ![0, 9, 2, 8, 4], ![0, 9, 10, 2, 8], ![0, 9, 10, 11, 8], ![0, 9, 12, 6, 4], ![0, 9, 12, 8, 4], ![0, 9, 12, 11, 8], ![0, 13, 2, 7, 8], ![0, 13, 10, 2, 8], ![0, 13, 10, 11, 8]], [
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨16392, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 71⟩, ⟨0, 71⟩, ⟨0, 55⟩], ⟨0, 140340⟩⟩, [0, 1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [0, 1, 2], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 16⟩, ⟨0, 67⟩, ⟨0, 67⟩, ⟨0, 67⟩], ⟨0, 143172⟩⟩, [0, 1, 2], [13, 14, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨17, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 59⟩, ⟨51, 0⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 5, 6], [4, 7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨47760, 0⟩⟩, [3, 4], [5, 6, 7, 8, 9, 10, 11, 12]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [3, 4, 7, 11], [8, 9, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 55⟩, ⟨47, 0⟩, ⟨0, 55⟩], ⟨0, 44820⟩⟩, [5, 6], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [5, 6], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 16392⟩⟩, [5, 6, 7, 8, 9, 10, 11, 12], [13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 49⟩, ⟨61, 0⟩, ⟨0, 0⟩], ⟨11460, 0⟩⟩, [7], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [8, 14], [9, 15]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [8, 9], [10, 11, 12]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 11256⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 10⟩, ⟨0, 61⟩], ⟨0, 60336⟩⟩, [10], [12]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 3⟩], ⟨0, 708⟩⟩, [13], [14, 15]⟩]⟩,
    [[0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3], [5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7], [4, 5, 8, 8, 9, 9, 9, 10, 10, 10], [5, 8, 8, 9, 9, 9, 10, 10, 10], [7, 7, 11, 11, 11, 10, 10, 10], [12, 13, 13, 13, 10, 10, 10], [13, 13, 13, 10, 10, 10], [14, 15, 10, 10, 10], [7, 10, 10, 10], [10, 10, 10], [16, 16], [12], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0147 w150MassD5Chunk0147_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨6, by decide⟩],
    14134775043854947337152168718656867070899261722468698513482188052754333696⟩,
  ⟨⟨⟨![3264, 4632, 4668, 4860, 7776], 7⟩, [⟨![456, 660, 660, 708, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![468, 660, 672, 696, 1104], 1⟩, ⟨![480, 660, 660, 708, 1092], 1⟩, ⟨![456, 660, 672, 696, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨9, by decide⟩],
    14134775043854947337152168718656867070899261732372218827765230251913773056⟩,
  ⟨⟨⟨![4236, 5976, 6012, 6108, 10068], 9⟩, [⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![480, 660, 660, 684, 1116], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![468, 660, 672, 684, 1116], 1⟩, ⟨![456, 672, 672, 684, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨6744, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨5424, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0148 w150MassD5Chunk0148_checked ⟨15, by decide⟩],
    14134775043854947337152168718656823514756295842345375200955976034119843840⟩]

theorem w150D5Packet0204_fast : w150D5Packet0204.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0204_checked : w150D5Packet0204.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0204_fast

theorem w150D5Packet0204_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0204) 96745881600000000 85929984 = true := by decide +kernel


end Goldbach.DS7.Finite
