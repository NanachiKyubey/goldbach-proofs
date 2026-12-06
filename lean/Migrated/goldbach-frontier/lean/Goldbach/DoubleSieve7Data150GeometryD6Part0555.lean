import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0555 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5500, 5600, 7948, 7976, 8080, 8096], 12⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 2, 5, 9], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 8, 4, 5], ![0, 10, 1, 8, 5, 9], ![0, 10, 11, 1, 8, 9]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6972, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7860⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [3, 4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [1, 1, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨76, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275461611882710519076397014084378839096720812039733248⟩]

theorem w150D6Packet0555_fast : w150D6Packet0555.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0555_checked : w150D6Packet0555.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0555_fast

theorem w150D6Packet0555_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0555) 32651735040000000000000 60364800 = true := by decide +kernel

def w150D6Packet0556 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5508, 5556, 7956, 8004, 8076, 8100], 12⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 460, 668, 668, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 4, 5], ![0, 1, 8, 2, 7, 4], ![0, 1, 8, 2, 5, 9], ![0, 10, 11, 8, 7, 4], ![0, 10, 1, 6, 3, 4], ![0, 10, 1, 6, 7, 4], ![0, 10, 1, 8, 7, 4]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨3372, 0⟩⟩, [0, 3], [1, 2, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4260⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1, 7], [2, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨6060, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 5⟩], ⟨0, 9660⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [0, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [3, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨86, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534885985180882233421415358645435091990314221568⟩]

theorem w150D6Packet0556_fast : w150D6Packet0556.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0556_checked : w150D6Packet0556.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0556_fast

theorem w150D6Packet0556_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0556) 32651735040000000000000 23500800 = true := by decide +kernel

def w150D6Packet0557 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6424, 6456, 9272, 9368, 9432, 9448], 14⟩, [⟨![462, 462, 660, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![456, 456, 668, 668, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 456, 672, 672, 672, 672], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 3, 6, 7], ![0, 1, 8, 9, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 3, 7], ![0, 10, 11, 1, 2, 7], ![0, 10, 2, 3, 4, 5], ![0, 10, 2, 3, 6, 5], ![0, 10, 2, 3, 6, 7], ![0, 10, 12, 2, 4, 5], ![0, 10, 13, 2, 6, 5], ![0, 10, 13, 2, 6, 7], ![0, 10, 13, 11, 2, 7], ![0, 10, 13, 12, 2, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨684, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 5172⟩⟩, [0, 1, 2, 3, 4, 5], [10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4512⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨5856, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7860⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨684, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7860⟩⟩, [6, 7, 8, 9], [10, 11, 12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩], ⟨6540, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [10, 11, 14], [12, 15]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6516⟩⟩, [10, 11, 12], [13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 6492⟩⟩, [10, 11, 12], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [13], [14, 15, 16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩], ⟨8544, 0⟩⟩, [14, 15], [16]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6528⟩⟩, [14, 15], [17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 7872⟩⟩, [16], [17]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [6, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4], [7, 7, 8, 9, 9, 9, 9, 9, 9, 9, 9], [10, 8, 9, 9, 9, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9, 9, 9, 9], [11, 12, 13, 14, 14, 14, 14], [12, 13, 14, 14, 14, 14], [13, 14, 14, 14, 14], [15, 15, 15, 15], [12, 16, 17], [16, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0943 w150MassD6Chunk0943_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨15, by decide⟩],
    161390602950985656588226396359347413913090376270217135064959412186275464534172361334529253639342540689239019609210748928⟩]

theorem w150D6Packet0557_fast : w150D6Packet0557.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0557_checked : w150D6Packet0557.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0557_fast

theorem w150D6Packet0557_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0557) 32651735040000000000000 39628800 = true := by decide +kernel


end Goldbach.DS7.Finite
