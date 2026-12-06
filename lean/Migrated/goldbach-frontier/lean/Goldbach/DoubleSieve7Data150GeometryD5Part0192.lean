import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part024
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0192 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7666, 8406, 11660, 14496, 15372], 16⟩, [⟨![456, 456, 786, 900, 1002], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![456, 546, 786, 900, 912], 1⟩, ⟨![501, 501, 786, 900, 912], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 6, 4, 5], ![0, 7, 2, 3, 4], ![0, 7, 2, 4, 5], ![0, 7, 8, 2, 5], ![0, 7, 8, 9, 2], ![0, 7, 9, 2, 3], ![0, 7, 9, 10, 3], ![0, 7, 9, 11, 12], ![0, 7, 9, 10, 11], ![0, 7, 13, 11, 12], ![0, 7, 13, 14, 12], ![0, 7, 8, 9, 12], ![0, 7, 8, 14, 12], ![0, 15, 6, 4, 5], ![0, 15, 7, 4, 5], ![0, 15, 7, 8, 5], ![0, 15, 7, 8, 14], ![0, 15, 7, 13, 14]], [
      ⟨⟨![⟨6, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨38700, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨43, 0⟩], ⟨33228, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨138174, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2598, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3498, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨660, 0⟩, ⟨0, 0⟩, ⟨294, 0⟩, ⟨2695, 0⟩], ⟨2957544, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4606, 0⟩, ⟨5170, 0⟩], ⟨12988356, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨98, 0⟩, ⟨0, 825⟩], ⟨0, 565152⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨11, 0⟩, ⟨20, 0⟩, ⟨11, 0⟩], ⟨35652, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨55, 0⟩], ⟨54216, 0⟩⟩, [3, 4, 5, 6, 7, 8, 9, 10, 13], [11, 12, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 42300⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨550, 0⟩, ⟨490, 0⟩, ⟨0, 4125⟩], ⟨0, 3081576⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 0⟩, ⟨0, 30⟩, ⟨0, 275⟩], ⟨0, 286128⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨47, 0⟩], ⟨42300, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨8304, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨13, 0⟩], ⟨10128, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 55⟩, ⟨0, 94⟩, ⟨0, 0⟩], ⟨0, 73884⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨83958, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1698, 0⟩⟩, [15], [18, 19]⟩,
      ⟨⟨![⟨7975, 0⟩, ⟨2365, 0⟩, ⟨4042, 0⟩, ⟨0, 0⟩], ⟨7892052, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨124044, 0⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨0, 0⟩], ⟨73884, 0⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [6, 6, 7, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [7, 10, 10, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [10, 10, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [11, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9], [12, 9, 9, 13, 13, 14, 14, 14, 14, 14], [9, 9, 13, 13, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14], [9, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [17, 17, 18, 18], [19, 20, 20], [20, 20], [21], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0140 w150MassD5Chunk0140_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨3, by decide⟩],
    14134775254479525966440205498443140732016549984652507195976742609914691584⟩,
  ⟨⟨⟨![3740, 3924, 5592, 7248, 8296], 8⟩, [⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 774, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 3]], [
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 43⟩], ⟨0, 29172⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 33228⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 38700⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨7, by decide⟩],
    14134775254479525966440205498443053619730618224405860572077240077252558848⟩]

theorem w150D5Packet0192_fast : w150D5Packet0192.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0192_checked : w150D5Packet0192.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0192_fast

theorem w150D5Packet0192_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0192) 96745881600000000 3866480640 = true := by decide +kernel

def w150D5Packet0193 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5192, 5544, 7962, 10251, 10651], 11⟩, [⟨![456, 456, 676, 1006, 1006], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩, ⟨![456, 456, 786, 951, 951], 1⟩, ⟨![456, 534, 786, 912, 912], 1⟩, ⟨![495, 495, 786, 912, 912], 1⟩, ⟨![456, 456, 786, 912, 990], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 7, 8], ![0, 9, 2, 3, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 8, 4], ![0, 9, 10, 7, 8], ![0, 9, 6, 7, 8]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨59, 0⟩, ⟨55, 0⟩], ⟨145374, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩], ⟨117894, 0⟩⟩, [0], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨0, 55⟩], ⟨0, 87102⟩⟩, [1], [2, 3, 4, 5, 6]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨94, 0⟩, ⟨86, 0⟩], ⟨235788, 0⟩⟩, [2], [3, 4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨106, 0⟩, ⟨110, 0⟩], ⟨232476, 0⟩⟩, [2, 3], [5, 6]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨94, 0⟩, ⟨86, 0⟩], ⟨189276, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨110, 0⟩], ⟨174204, 0⟩⟩, [3, 4, 5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨94, 0⟩, ⟨110, 0⟩], ⟨224364, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2], [3, 3, 3, 4], [5, 4, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨14, by decide⟩],
    14134775254479525966440199652436591408404877169913176330844663986184519680⟩,
  ⟨⟨⟨![2323, 2409, 3466, 4646, 5156], 5⟩, [⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 456, 762, 912, 1014], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨15, by decide⟩],
    14134775254479525966440199652436504296118945409666529706945161453522386944⟩,
  ⟨⟨⟨![6387, 7305, 10634, 11024, 11450], 13⟩, [⟨![456, 456, 896, 896, 896], 1⟩, ⟨![456, 660, 828, 828, 828], 1⟩, ⟨![456, 660, 786, 849, 849], 1⟩, ⟨![558, 558, 786, 849, 849], 1⟩, ⟨![558, 558, 786, 798, 900], 1⟩, ⟨![456, 660, 786, 798, 900], 1⟩, ⟨![558, 558, 828, 828, 828], 1⟩, ⟨![558, 558, 792, 792, 900], 1⟩, ⟨![456, 660, 792, 792, 900], 1⟩, ⟨![507, 507, 786, 900, 900], 1⟩, ⟨![456, 558, 786, 900, 900], 1⟩, ⟨![456, 456, 888, 900, 900], 1⟩, ⟨![456, 456, 894, 894, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 4, 7], ![0, 1, 8, 5, 4], ![0, 1, 8, 4, 7], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 2, 5], ![0, 11, 8, 5, 4], ![0, 11, 8, 4, 7], ![0, 11, 9, 5, 4], ![0, 11, 9, 10, 5], ![0, 11, 12, 8, 7]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨70776, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩, ⟨0, 21⟩], ⟨0, 7200⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 141552⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 138816⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 70⟩, ⟨0, 34⟩, ⟨0, 51⟩, ⟨0, 51⟩], ⟨0, 138816⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩, ⟨0, 17⟩], ⟨912, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 275⟩, ⟨0, 165⟩, ⟨0, 212⟩, ⟨0, 220⟩], ⟨0, 587712⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 165⟩, ⟨0, 55⟩, ⟨0, 102⟩, ⟨0, 0⟩], ⟨0, 191712⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 146928⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 68952⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8112, 0⟩⟩, [9, 10], [11, 12]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 26⟩, ⟨0, 17⟩, ⟨0, 34⟩], ⟨0, 69408⟩⟩, [9, 10], [13]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨7200, 0⟩⟩, [11], [12]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 36⟩, ⟨0, 72⟩], ⟨0, 146928⟩⟩, [11, 12], [13]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4, 4, 4], [3, 3, 3, 4, 4, 4, 4, 4], [7, 8, 9, 9, 9, 9, 9], [8, 9, 9, 9, 9, 9], [9, 9, 9, 9, 9], [10, 11, 11, 12], [11, 11, 12], [13, 14], [14], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0141 w150MassD5Chunk0141_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0142 w150MassD5Chunk0142_checked ⟨11, by decide⟩],
    14134775254479525181802500267121666573481808264749226342560442296184078336⟩]

theorem w150D5Packet0193_fast : w150D5Packet0193.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0193_checked : w150D5Packet0193.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0193_fast

theorem w150D5Packet0193_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0193) 96745881600000000 14820161280 = true := by decide +kernel


end Goldbach.DS7.Finite
