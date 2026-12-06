import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part134
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0473 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4600, 4820, 6580, 6620, 6640, 6740], 10⟩, [⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨6972, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5196, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 5856⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨14, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496707674623536831823443942753618058422961030283425910687268864⟩]

theorem w150D6Packet0473_fast : w150D6Packet0473.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0473_checked : w150D6Packet0473.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0473_fast

theorem w150D6Packet0473_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0473) 32651735040000000000000 97228800 = true := by decide +kernel

def w150D6Packet0474 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6464, 6676, 9200, 9268, 9352, 9440], 14⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 2, 6, 7], ![0, 9, 10, 1, 6, 7], ![0, 11, 2, 3, 4, 5], ![0, 11, 2, 6, 7, 5], ![0, 11, 2, 6, 4, 5], ![0, 11, 10, 6, 7, 5], ![0, 11, 10, 6, 4, 5], ![0, 11, 10, 12, 6, 4], ![0, 11, 10, 12, 4, 5], ![0, 11, 10, 12, 13, 5], ![0, 11, 9, 2, 6, 7], ![0, 11, 9, 10, 6, 7]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2256, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 1596⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 7656⟩⟩, [4, 5], [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨3, 0⟩, ⟨7, 0⟩, ⟨8, 0⟩], ⟨17568, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 8748⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8784, 0⟩⟩, [6, 7, 8], [14, 15]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 15588⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 24972⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 7428⟩⟩, [9, 10], [11]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 8⟩, ⟨0, 7⟩], ⟨0, 26292⟩⟩, [9, 10], [12, 13]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 9432⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 9⟩, ⟨0, 7⟩], ⟨0, 26952⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6, 6, 6, 6, 6], [7, 7, 8, 8, 8, 8, 8, 9, 9], [10, 8, 8, 8, 8, 8, 9, 9], [8, 8, 8, 8, 8, 9, 9], [11, 12, 13, 13, 14, 14], [12, 13, 13, 14, 14], [15, 15, 14, 14], [16, 14, 14], [14, 14], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0804 w150MassD6Chunk0804_checked ⟨30, by decide⟩],
    161390602950985728260058146049113980438373580805531979421496720228827007605184971614332464473755793234985307639501553664⟩]

theorem w150D6Packet0474_fast : w150D6Packet0474.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0474_checked : w150D6Packet0474.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0474_fast

theorem w150D6Packet0474_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0474) 32651735040000000000000 254822400 = true := by decide +kernel


end Goldbach.DS7.Finite
