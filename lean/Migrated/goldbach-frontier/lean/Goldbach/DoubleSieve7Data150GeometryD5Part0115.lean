import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part013
import Goldbach.DoubleSieve7Data150MassD5Part014
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0115 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3664, 5040, 5296, 5424, 9376], 8⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 2, 3], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨11, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨15240, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨5340, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨17, by decide⟩],
    14134775254479530674266542114492857104028273698406843780199327395276128256⟩,
  ⟨⟨⟨![6138, 7326, 7968, 8184, 13584], 12⟩, [⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![558, 558, 660, 696, 1128], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 696, 1128], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 3, 4], ![0, 7, 2, 3, 4], ![0, 5, 10, 11, 9], ![0, 5, 10, 8, 9], ![0, 5, 11, 9, 4], ![0, 5, 11, 6, 4], ![0, 5, 8, 9, 4], ![0, 5, 8, 3, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 5⟩], ⟨0, 5652⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 41⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 51336⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 43⟩, ⟨0, 0⟩, ⟨0, 46⟩], ⟨0, 82800⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩], ⟨0, 6972⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨40704, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨29484, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩], ⟨6972, 0⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 49⟩, ⟨0, 0⟩], ⟨0, 36300⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨98, 0⟩, ⟨86, 0⟩, ⟨0, 0⟩, ⟨245, 0⟩], ⟨269028, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 98⟩, ⟨0, 153⟩], ⟨0, 176028⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨200, 0⟩, ⟨188, 0⟩, ⟨102, 0⟩, ⟨347, 0⟩], ⟨521172, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 6, 6], [6, 6], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨29, by decide⟩],
    14134775254479530674266542114492857104025677549977424660362365108735705088⟩]

theorem w150D5Packet0115_fast : w150D5Packet0115.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0115_checked : w150D5Packet0115.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0115_fast

theorem w150D5Packet0115_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0115) 96745881600000000 51938304 = true := by decide +kernel

def w150D5Packet0116 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6572, 7968, 8660, 8820, 14780], 13⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![562, 562, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![456, 660, 672, 684, 1128], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![558, 558, 660, 684, 1140], 1⟩, ⟨![558, 558, 672, 684, 1128], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 672, 676, 1136], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 7], ![0, 1, 5, 8, 7], ![0, 1, 5, 4, 7], ![0, 9, 1, 6, 7], ![0, 9, 1, 8, 7], ![0, 9, 10, 1, 8], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 7], ![0, 9, 11, 3, 4], ![0, 12, 11, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨0, 147⟩, ⟨0, 159⟩, ⟨0, 98⟩, ⟨0, 147⟩], ⟨0, 337200⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 57324⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [12]⟩,
      ⟨⟨![⟨147, 0⟩, ⟨159, 0⟩, ⟨98, 0⟩, ⟨300, 0⟩], ⟨440628, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨0, 0⟩], ⟨0, 34476⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨34, 0⟩, ⟨0, 51⟩], ⟨0, 68952⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨1, 0⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 91800⟩⟩, [6, 7, 8], [12]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 77124⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 47⟩, ⟨0, 34⟩, ⟨0, 51⟩], ⟨0, 111600⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 4740⟩⟩, [9, 10, 11], [12]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5], [6, 0, 0, 3, 3, 3, 4, 4, 4, 5], [0, 0, 3, 3, 3, 4, 4, 4, 5], [7, 3, 3, 3, 4, 4, 4, 5], [3, 3, 3, 4, 4, 4, 5], [8, 9, 10, 10, 10, 11], [9, 10, 10, 10, 11], [10, 10, 10, 11], [12, 13, 14], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0078 w150MassD5Chunk0078_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨7, by decide⟩],
    14134775254479530674266542114492857104025677549977575776089814738359287808⟩,
  ⟨⟨⟨![2296, 3292, 3308, 3388, 5716], 5⟩, [⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![456, 660, 660, 684, 1140], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨8, by decide⟩],
    14134775254479530674266542114492857104025677549977576366385062147111518208⟩]

theorem w150D5Packet0116_fast : w150D5Packet0116.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0116_checked : w150D5Packet0116.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0116_fast

theorem w150D5Packet0116_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0116) 96745881600000000 22265856 = true := by decide +kernel

def w150D5Packet0117 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7494, 8130, 10648, 11492, 19836], 16⟩, [⟨![456, 456, 672, 676, 1340], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![456, 596, 672, 676, 1200], 1⟩, ⟨![456, 486, 672, 786, 1200], 1⟩, ⟨![471, 471, 672, 786, 1200], 1⟩, ⟨![526, 526, 672, 676, 1200], 1⟩, ⟨![456, 498, 660, 786, 1200], 1⟩, ⟨![477, 477, 660, 786, 1200], 1⟩, ⟨![456, 456, 660, 786, 1242], 1⟩, ⟨![456, 456, 672, 786, 1230], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 9, 10], ![0, 7, 8, 11, 10], ![0, 7, 8, 6, 4], ![0, 7, 8, 12, 4], ![0, 7, 8, 12, 9], ![0, 7, 12, 13, 10], ![0, 7, 12, 9, 10], ![0, 14, 2, 3, 4], ![0, 14, 2, 5, 3], ![0, 14, 7, 5, 3], ![0, 14, 7, 3, 4], ![0, 14, 7, 12, 4], ![0, 14, 7, 12, 13], ![0, 14, 12, 13, 10], ![0, 14, 12, 9, 10], ![0, 14, 15, 9, 10]], [
      ⟨⟨![⟨18, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨7752, 0⟩⟩, [0, 11], [1, 12]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 18⟩], ⟨0, 19920⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨36, 0⟩, ⟨1, 0⟩, ⟨36, 0⟩, ⟨36, 0⟩], ⟨65400, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1, 2], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨57, 0⟩], ⟨100572, 0⟩⟩, [0, 1, 2], [17, 18, 19]⟩,
      ⟨⟨![⟨108, 0⟩, ⟨3, 0⟩, ⟨703, 0⟩, ⟨108, 0⟩], ⟨596040, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨89, 0⟩, ⟨19, 0⟩, ⟨684, 0⟩, ⟨684, 0⟩], ⟨971280, 0⟩⟩, [3], [6, 7, 8]⟩,
      ⟨⟨![⟨209, 0⟩, ⟨0, 176⟩, ⟨209, 0⟩, ⟨447, 0⟩], ⟨457668, 0⟩⟩, [3], [9, 10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 38⟩, ⟨0, 3⟩], ⟨0, 30300⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [11, 12, 13, 14, 15, 16]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨3, 0⟩], ⟨0, 15396⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10], [17, 18, 19]⟩,
      ⟨⟨![⟨66, 0⟩, ⟨0, 0⟩, ⟨418, 0⟩, ⟨0, 9⟩], ⟨304908, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 14136⟩⟩, [4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 33⟩, ⟨0, 418⟩, ⟨9, 0⟩], ⟨0, 304908⟩⟩, [4, 5], [9, 10]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨38, 0⟩, ⟨57, 0⟩], ⟨66804, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨1083, 0⟩], ⟨1509588, 0⟩⟩, [6], [8]⟩,
      ⟨⟨![⟨176, 0⟩, ⟨0, 209⟩, ⟨0, 209⟩, ⟨57, 0⟩], ⟨0, 116964⟩⟩, [6, 7, 8], [9, 10]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨1045, 0⟩, ⟨114, 0⟩], ⟨854544, 0⟩⟩, [7, 15], [8, 16]⟩,
      ⟨⟨![⟨0, 77⟩, ⟨143, 0⟩, ⟨418, 0⟩, ⟨0, 9⟩], ⟨304908, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨0, 0⟩, ⟨110, 0⟩, ⟨12, 0⟩], ⟨157272, 0⟩⟩, [11, 12], [13]⟩,
      ⟨⟨![⟨24, 0⟩, ⟨17, 0⟩, ⟨220, 0⟩, ⟨24, 0⟩], ⟨182760, 0⟩⟩, [11, 12], [14, 15, 16]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨41016, 0⟩⟩, [11, 12, 13, 14, 15, 16], [17, 18, 19]⟩,
      ⟨⟨![⟨165, 0⟩, ⟨165, 0⟩, ⟨2090, 0⟩, ⟨228, 0⟩], ⟨1709088, 0⟩⟩, [13], [14, 15, 16]⟩,
      ⟨⟨![⟨337, 0⟩, ⟨323, 0⟩, ⟨4180, 0⟩, ⟨456, 0⟩], ⟨3418176, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨3960, 0⟩, ⟨2805, 0⟩, ⟨42845, 0⟩, ⟨4674, 0⟩], ⟨35036304, 0⟩⟩, [14], [16]⟩,
      ⟨⟨![⟨0, 44⟩, ⟨0, 0⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨20952, 0⟩⟩, [17], [18]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 22⟩, ⟨55, 0⟩, ⟨6, 0⟩], ⟨20952, 0⟩⟩, [17, 18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4], [5, 5, 6, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9], [10, 11, 11, 11, 12, 12, 8, 8, 8, 8, 8, 8, 9, 9, 9], [11, 11, 11, 12, 12, 8, 8, 8, 8, 8, 8, 9, 9, 9], [13, 14, 15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [16, 15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [15, 15, 8, 8, 8, 8, 8, 8, 9, 9, 9], [17, 8, 8, 8, 8, 8, 8, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9], [0, 18, 19, 19, 19, 20, 20, 20], [18, 19, 19, 19, 20, 20, 20], [21, 21, 21, 20, 20, 20], [22, 23, 20, 20, 20], [16, 20, 20, 20], [20, 20, 20], [24, 25], [25], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨28, by decide⟩],
    14134775254479530674266542114492846214992532228376012361916642169941131264⟩,
  ⟨⟨⟨![3664, 4248, 5296, 5424, 10168], 8⟩, [⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 456, 668, 676, 1344], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 600, 668, 676, 1200], 1⟩, ⟨![456, 600, 660, 684, 1200], 1⟩, ⟨![456, 456, 660, 684, 1344], 1⟩, ⟨![464, 464, 660, 676, 1336], 1⟩, ⟨![456, 464, 660, 676, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 2, 4], ![0, 1, 5, 6, 2], ![0, 7, 1, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 1⟩], ⟨0, 14280⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 18⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 34200⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 19⟩, ⟨0, 19⟩], ⟨0, 26448⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0079 w150MassD5Chunk0079_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0080 w150MassD5Chunk0080_checked ⟨0, by decide⟩],
    14134775254479530674266542114492846214992532228376012952211889578693361664⟩]

theorem w150D5Packet0117_fast : w150D5Packet0117.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0117_checked : w150D5Packet0117.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0117_fast

theorem w150D5Packet0117_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0117) 96745881600000000 1767899136 = true := by decide +kernel


end Goldbach.DS7.Finite
