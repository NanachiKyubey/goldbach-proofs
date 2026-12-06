import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part017
import Goldbach.DoubleSieve7Data150MassD5Part018
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0150 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6102, 7314, 8088, 8136, 13560], 12⟩, [⟨![560, 560, 676, 676, 1128], 1⟩, ⟨![460, 660, 676, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 676, 676, 1132], 1⟩, ⟨![456, 660, 676, 680, 1128], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![558, 558, 676, 680, 1128], 1⟩, ⟨![558, 558, 676, 676, 1132], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 3, 8, 9], ![0, 7, 3, 4, 8], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 9], ![0, 5, 3, 8, 9], ![0, 5, 3, 4, 8], ![0, 5, 6, 10, 8], ![0, 5, 6, 4, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 444⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 0⟩], ⟨0, 17460⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 28560⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [1, 8, 9], [2, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91596, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 50⟩, ⟨0, 52⟩, ⟨51, 0⟩, ⟨0, 51⟩], ⟨0, 57120⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨22644, 0⟩⟩, [6, 7, 10], [8, 9, 11]⟩,
      ⟨⟨![⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩], ⟨126072, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨100, 0⟩, ⟨104, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩], ⟨148716, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 3, 3], [3, 3], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0102 w150MassD5Chunk0102_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨1, by decide⟩],
    14134775254479527535715674421152475186130965946144367724912092506342031360⟩,
  ⟨⟨⟨![5638, 5970, 8088, 8772, 14732], 12⟩, [⟨![456, 456, 676, 676, 1336], 1⟩, ⟨![456, 592, 676, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![469, 469, 676, 786, 1200], 1⟩, ⟨![456, 482, 676, 786, 1200], 1⟩, ⟨![524, 524, 676, 676, 1200], 1⟩, ⟨![456, 456, 672, 786, 1230], 1⟩, ⟨![456, 456, 676, 786, 1226], 1⟩, ⟨![456, 456, 672, 676, 1340], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 4, 6], ![0, 1, 3, 7, 6], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 6], ![0, 9, 3, 4, 6], ![0, 9, 3, 7, 6], ![0, 9, 10, 7, 6], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨22, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨8004, 0⟩⟩, [0, 9], [1, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩, ⟨1, 0⟩], ⟨25248, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨13, 0⟩], ⟨0, 78552⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 35⟩, ⟨0, 1⟩], ⟨0, 25248⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 220⟩, ⟨0, 0⟩, ⟨715, 0⟩, ⟨26, 0⟩], ⟨400596, 0⟩⟩, [2, 6], [3, 7]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 13⟩], ⟨78552, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 110⟩, ⟨0, 110⟩, ⟨715, 0⟩, ⟨26, 0⟩], ⟨400596, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 2⟩], ⟨0, 38532⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨0, 8004⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [5, 7, 8, 8, 8], [7, 8, 8, 8], [8, 8, 8], [0, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨13, by decide⟩],
    14134775254479527535715674421152464297097820624542804310738919937923874816⟩]

theorem w150D5Packet0150_fast : w150D5Packet0150.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0150_checked : w150D5Packet0150.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0150_fast

theorem w150D5Packet0150_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0150) 96745881600000000 504800256 = true := by decide +kernel

def w150D5Packet0151 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7116, 7652, 8088, 9914, 10430], 12⟩, [⟨![660, 660, 672, 804, 804], 1⟩, ⟨![660, 660, 676, 802, 802], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 8, 2, 3], ![0, 7, 8, 9, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 10, 9, 3], ![0, 7, 10, 3, 4], ![0, 11, 6, 5, 4], ![0, 11, 7, 5, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨0, 94⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 140400⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨0, 39⟩, ⟨0, 78⟩], ⟨0, 67800⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 24⟩, ⟨0, 1⟩], ⟨0, 18252⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 9⟩, ⟨0, 2⟩], ⟨0, 7656⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩], ⟨0, 31584⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨440, 0⟩, ⟨0, 13⟩], ⟨289188, 0⟩⟩, [3, 4, 7], [5, 6, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨25, 0⟩, ⟨0, 13⟩, ⟨0, 26⟩], ⟨0, 21720⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 6492⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨997, 0⟩, ⟨0, 763⟩, ⟨17160, 0⟩, ⟨0, 507⟩], ⟨11278332, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨19, 0⟩, ⟨0, 312⟩, ⟨0, 13⟩], ⟨0, 216156⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 39⟩, ⟨0, 0⟩], ⟨0, 26208⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [4, 5, 5, 6, 6, 7, 7, 7], [5, 5, 6, 6, 7, 7, 7], [8, 9, 9, 7, 7, 7], [9, 9, 7, 7, 7], [5, 7, 7, 7], [7, 7, 7], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨25, by decide⟩],
    14134775254479527535715651037126953011900245819194808298731661092150312960⟩,
  ⟨⟨⟨![6705, 7515, 8096, 10100, 10784], 12⟩, [⟨![619, 619, 676, 786, 900], 1⟩, ⟨![578, 660, 676, 786, 900], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![582, 660, 672, 786, 900], 1⟩, ⟨![582, 660, 676, 786, 896], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![621, 621, 672, 786, 900], 1⟩, ⟨![621, 621, 676, 786, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 2, 3, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 9, 4, 6], ![0, 10, 9, 11, 6], ![0, 10, 5, 3, 4], ![0, 10, 5, 4, 6]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩, ⟨53, 0⟩], ⟨108396, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 110⟩, ⟨41, 0⟩, ⟨41, 0⟩], ⟨0, 8148⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨37, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩], ⟨80508, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩], ⟨146928, 0⟩⟩, [1, 6, 7, 10], [2, 8, 9, 11]⟩,
      ⟨⟨![⟨48, 0⟩, ⟨46, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨126900, 0⟩⟩, [3, 6], [4, 7]⟩,
      ⟨⟨![⟨0, 48⟩, ⟨0, 46⟩, ⟨1, 0⟩, ⟨0, 47⟩], ⟨0, 94452⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 32⟩, ⟨6, 0⟩, ⟨0, 13⟩, ⟨0, 45⟩], ⟨0, 60252⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨2255, 0⟩, ⟨2035, 0⟩, ⟨2145, 0⟩, ⟨2067, 0⟩], ⟨5730192, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 41⟩, ⟨0, 37⟩, ⟨0, 39⟩, ⟨0, 41⟩], ⟨0, 106872⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [4, 3, 3, 6, 6], [3, 3, 6, 6], [7, 8, 8], [8, 8], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0103 w150MassD5Chunk0103_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨10, by decide⟩],
    14134775254479527535715651037126953011900245819194883856595382608427220992⟩]

theorem w150D5Packet0151_fast : w150D5Packet0151.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0151_checked : w150D5Packet0151.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0151_fast

theorem w150D5Packet0151_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0151) 96745881600000000 602052096 = true := by decide +kernel

def w150D5Packet0152 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4128, 4896, 5400, 7184, 7192], 8⟩, [⟨![562, 562, 676, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![472, 660, 676, 896, 896], 1⟩, ⟨![468, 660, 676, 896, 900], 1⟩, ⟨![564, 564, 672, 900, 900], 1⟩, ⟨![566, 566, 676, 896, 896], 1⟩, ⟨![564, 564, 676, 896, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 78348⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 49⟩], ⟨0, 45900⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 47⟩, ⟨0, 49⟩, ⟨0, 48⟩, ⟨0, 96⟩], ⟨0, 172800⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨14, by decide⟩],
    14134775254479527535715651037126953011900245819194864967129468722032410624⟩,
  ⟨⟨⟨![4054, 4866, 5400, 7192, 7288], 8⟩, [⟨![456, 656, 676, 900, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 676, 896, 912], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 660, 676, 896, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨55800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 81288⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 46812⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0104 w150MassD5Chunk0104_checked ⟨18, by decide⟩],
    14134775254479527535715651037126604562759114936541066199628766038707929088⟩]

theorem w150D5Packet0152_fast : w150D5Packet0152.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0152_checked : w150D5Packet0152.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0152_fast

theorem w150D5Packet0152_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0152) 96745881600000000 1213440 = true := by decide +kernel


end Goldbach.DS7.Finite
