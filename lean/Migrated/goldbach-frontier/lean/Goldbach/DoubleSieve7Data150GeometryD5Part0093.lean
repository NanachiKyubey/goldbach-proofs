import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part011
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0093 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4410, 4806, 5976, 6012, 11196], 9⟩, [⟨![540, 540, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![528, 528, 672, 672, 1200], 1⟩, ⟨![534, 534, 660, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 2, 5], ![0, 7, 1, 5, 4], ![0, 7, 1, 6, 5], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨11, 0⟩], ⟨7920, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨12, 0⟩, ⟨0, 0⟩], ⟨7920, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5160, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨10, 0⟩, ⟨0, 12⟩], ⟨0, 2400⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨6, 0⟩], ⟨1200, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0063 w150MassD5Chunk0063_checked ⟨41, by decide⟩],
    14134775254479530674266682418650029981672679782119953125086529139465256960⟩,
  ⟨⟨⟨![4632, 5388, 6624, 6672, 12684], 10⟩, [⟨![456, 624, 660, 660, 1200], 1⟩, ⟨![456, 600, 672, 672, 1200], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![480, 600, 660, 660, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 6], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 4, 6], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨6, 0⟩, ⟨1, 0⟩, ⟨0, 5⟩, ⟨7, 0⟩], ⟨4680, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 12600⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 1⟩, ⟨0, 6⟩, ⟨4, 0⟩], ⟨0, 4680⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨15336, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9864⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨7416, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨7, by decide⟩],
    14134775254479530674266682418650029981672679782119953715381776548217487360⟩,
  ⟨⟨⟨![5064, 5124, 7287, 7341, 14784], 11⟩, [⟨![456, 456, 669, 669, 1350], 1⟩, ⟨![456, 456, 672, 672, 1344], 1⟩, ⟨![456, 480, 660, 660, 1344], 1⟩, ⟨![480, 480, 660, 660, 1320], 1⟩, ⟨![468, 468, 660, 672, 1332], 1⟩, ⟨![456, 468, 660, 672, 1344], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![465, 465, 660, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 5, 4], ![0, 6, 7, 5, 4], ![0, 6, 7, 8, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 7, 5, 4], ![0, 9, 7, 8, 4], ![0, 9, 10, 3, 4], ![0, 9, 10, 8, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 5], [1, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [0, 1], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3132⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2676⟩⟩, [2, 3, 4], [5, 6, 7, 8, 9, 10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 3132⟩⟩, [3, 7], [4, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 3588⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 5⟩, ⟨0, 3⟩], ⟨0, 6720⟩⟩, [5, 6], [9, 10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2676⟩⟩, [7, 8], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 5⟩, ⟨1, 0⟩], ⟨0, 4500⟩⟩, [9], [10]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 3, 4, 4, 4, 4, 4, 4], [5, 4, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4, 4], [0, 6, 6, 7, 7], [6, 6, 7, 7], [5, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨18, by decide⟩],
    14134775254479530674266682418650029981672679782119953752266257496381849600⟩]

theorem w150D5Packet0093_fast : w150D5Packet0093.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0093_checked : w150D5Packet0093.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0093_fast

theorem w150D5Packet0093_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0093) 96745881600000000 251950176 = true := by decide +kernel

def w150D5Packet0094 : List (ChamberPacket 4) := [
  ⟨⟨⟨![3660, 3684, 5295, 5337, 10824], 8⟩, [⟨![456, 456, 660, 660, 1368], 1⟩, ⟨![456, 456, 660, 672, 1356], 1⟩, ⟨![456, 456, 666, 672, 1350], 1⟩, ⟨![456, 462, 660, 672, 1350], 1⟩, ⟨![459, 459, 660, 672, 1350], 1⟩, ⟨![456, 456, 669, 669, 1350], 1⟩, ⟨![456, 474, 660, 660, 1350], 1⟩, ⟨![465, 465, 660, 660, 1350], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨2484, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1824, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨1824, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨22, by decide⟩],
    14134775254479530674266682418650024537154809047104538338272538588090466304⟩,
  ⟨⟨⟨![7476, 7772, 7992, 8088, 11872], 12⟩, [⟨![660, 660, 672, 672, 936], 1⟩, ⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 3, 6, 7], ![0, 1, 3, 4, 6], ![0, 1, 8, 2, 3], ![0, 1, 8, 3, 7], ![0, 9, 3, 6, 7], ![0, 9, 3, 4, 6], ![0, 9, 10, 6, 7], ![0, 11, 2, 3, 4], ![0, 11, 2, 5, 4], ![0, 11, 9, 3, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩, ⟨0, 33⟩], ⟨0, 29568⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨0, 2⟩], ⟨6048, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨31536, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨2, 0⟩], ⟨0, 3408⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 6⟩, ⟨0, 35⟩, ⟨0, 0⟩], ⟨0, 23520⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 41⟩], ⟨0, 28896⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 41⟩, ⟨0, 123⟩], ⟨0, 118128⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨41, 0⟩, ⟨123, 0⟩], ⟨118128, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 35⟩], ⟨0, 26160⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩], ⟨26160, 0⟩⟩, [9, 10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 8, 9, 9, 9], [8, 9, 9, 9], [9, 9, 9], [10, 11], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨34, by decide⟩],
    14134775254479530674266588882545404139419440638420182859536542083879796736⟩]

theorem w150D5Packet0094_fast : w150D5Packet0094.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0094_checked : w150D5Packet0094.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0094_fast

theorem w150D5Packet0094_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0094) 96745881600000000 38556576 = true := by decide +kernel

def w150D5Packet0095 : List (ChamberPacket 4) := [
  ⟨⟨⟨![9060, 10060, 10656, 10784, 17040], 16⟩, [⟨![621, 621, 672, 672, 1014], 1⟩, ⟨![570, 570, 672, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![568, 568, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![625, 625, 660, 676, 1014], 1⟩, ⟨![619, 619, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![627, 627, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 2, 4], ![0, 1, 6, 7, 2], ![0, 1, 7, 8, 5], ![0, 1, 7, 2, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 9, 10, 5, 3], ![0, 9, 10, 11, 3], ![0, 9, 11, 3, 4], ![0, 9, 11, 12, 4], ![0, 13, 6, 2, 4], ![0, 13, 6, 7, 2], ![0, 13, 14, 7, 2], ![0, 13, 14, 9, 2], ![0, 13, 9, 2, 4], ![0, 13, 9, 12, 4], ![0, 14, 7, 8, 5], ![0, 14, 7, 2, 5], ![0, 14, 15, 8, 5], ![0, 14, 15, 10, 5], ![0, 14, 9, 2, 5], ![0, 14, 9, 10, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 3⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 28896⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 46⟩], ⟨0, 31584⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2, 6, 7, 8, 9, 10, 11, 12], [3, 4, 5, 13, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13, 14, 18, 19, 20], [6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨47, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨54732, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2, 3, 4, 5, 12, 13], [14, 15, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 14⟩, ⟨1, 0⟩], ⟨0, 8736⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨14, 0⟩, ⟨42, 0⟩], ⟨37632, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 92⟩, ⟨0, 159⟩], ⟨0, 176124⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 32⟩, ⟨70, 0⟩, ⟨1855, 0⟩], ⟨1380540, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [6, 7, 8, 16], [9, 10, 11, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 39⟩], ⟨0, 23724⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨35, 0⟩, ⟨0, 0⟩], ⟨23520, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨82, 0⟩, ⟨286, 0⟩, ⟨779, 0⟩, ⟨184, 0⟩], ⟨875664, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [12, 13, 14, 15, 16, 17], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩, ⟨86, 0⟩], ⟨69012, 0⟩⟩, [18], [19]⟩,
      ⟨⟨![⟨56, 0⟩, ⟨0, 12⟩, ⟨0, 165⟩, ⟨22, 0⟩], ⟨0, 68772⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨11, 0⟩, ⟨33, 0⟩], ⟨29568, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨172, 0⟩, ⟨0, 32⟩, ⟨0, 491⟩, ⟨172, 0⟩], ⟨0, 127428⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [2, 6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 6, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [10, 12, 12, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [12, 12, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [13, 11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [11, 11, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2], [2, 5, 5, 3, 3, 14, 14, 14, 14, 14, 14], [5, 5, 3, 3, 14, 14, 14, 14, 14, 14], [3, 15, 15, 14, 14, 14, 14, 14, 14], [15, 15, 14, 14, 14, 14, 14, 14], [10, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [16, 17, 17, 3, 3], [17, 17, 3, 3], [3, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0064 w150MassD5Chunk0064_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0065 w150MassD5Chunk0065_checked ⟨9, by decide⟩],
    14134775254479530674266588882545317027133508878173536235637039551217664000⟩]

theorem w150D5Packet0095_fast : w150D5Packet0095.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0095_checked : w150D5Packet0095.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0095_fast

theorem w150D5Packet0095_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0095) 96745881600000000 176256000 = true := by decide +kernel


end Goldbach.DS7.Finite
