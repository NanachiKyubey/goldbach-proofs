import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part132
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0461 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5544, 6372, 7356, 7944, 7968, 8016], 12⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 4, 5], ![0, 1, 8, 7, 4, 5], ![0, 9, 7, 4, 10, 5], ![0, 9, 8, 7, 4, 5], ![0, 2, 7, 4, 10, 5], ![0, 2, 3, 4, 10, 5], ![0, 2, 3, 10, 11, 6], ![0, 2, 3, 10, 5, 6]], [
      ⟨⟨![⟨13, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨5928, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 16⟩, ⟨0, 0⟩], ⟨0, 16488⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 16488⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨40296, 0⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0, 1, 2, 3], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 27864⟩⟩, [4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨17, 0⟩, ⟨0, 30⟩], ⟨0, 27864⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 17⟩, ⟨0, 15⟩, ⟨0, 30⟩], ⟨0, 48984⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 22⟩, ⟨0, 13⟩, ⟨0, 9⟩, ⟨0, 11⟩, ⟨0, 22⟩], ⟨0, 44616⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 4, 4, 4, 4], [1, 2, 3, 3, 4, 4, 4, 4], [2, 3, 3, 4, 4, 4, 4], [3, 3, 4, 4, 4, 4], [5, 6, 6, 6, 6], [6, 6, 6, 6], [7, 7, 7], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨9, by decide⟩],
    161390602950985728260058146049113980439322149600567524567579996465708425550888570169860771113520282751753831530809524224⟩]

theorem w150D6Packet0461_fast : w150D6Packet0461.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0461_checked : w150D6Packet0461.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0461_fast

theorem w150D6Packet0461_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0461) 32651735040000000000000 11589350400 = true := by decide +kernel

def w150D6Packet0462 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4656, 5262, 6090, 6624, 6672, 6696], 10⟩, [⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![456, 570, 570, 660, 672, 672], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 15⟩], ⟨0, 29232⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 0⟩], ⟨0, 25200⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 16⟩, ⟨0, 15⟩], ⟨0, 39792⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 11⟩], ⟨0, 7008⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911896324250097841439617528853114956455713259623809024⟩,
  ⟨⟨⟨![4704, 5268, 6060, 6624, 6648, 6696], 10⟩, [⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![456, 564, 564, 672, 672, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 6, 7], ![0, 9, 1, 3, 4, 5]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 11⟩, ⟨1, 0⟩], ⟨0, 10608⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨6396, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 21600⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 13⟩], ⟨0, 10608⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1, 2], [3, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0788 w150MassD6Chunk0788_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0789 w150MassD6Chunk0789_checked ⟨3, by decide⟩],
    161390602950985728260058146049113980439322149600567524567580009019911899247253372503245453936184094762794084437898297344⟩]

theorem w150D6Packet0462_fast : w150D6Packet0462.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0462_checked : w150D6Packet0462.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0462_fast

theorem w150D6Packet0462_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0462) 32651735040000000000000 7558272000 = true := by decide +kernel


end Goldbach.DS7.Finite
