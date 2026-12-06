import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0020 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6642, 7218, 7650, 8199, 8415, 8676], 13⟩, [⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![552, 564, 564, 624, 624, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 2], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 2, 4, 5], ![0, 9, 1, 6, 7, 5], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 6, 7, 5], ![0, 9, 10, 6, 4, 5], ![0, 9, 10, 11, 7, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 9, 3, 4, 5], ![0, 12, 9, 10, 4, 5], ![0, 12, 9, 10, 11, 5]], [
      ⟨⟨![⟨11, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨39408, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 1140⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 39408⟩⟩, [0, 1, 2, 3], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 41640⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 16⟩, ⟨0, 14⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 39408⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 6840⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 11⟩, ⟨0, 15⟩], ⟨0, 34848⟩⟩, [4, 5, 6, 7, 8, 9], [10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨0, 13680⟩⟩, [7, 8], [9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨11, 0⟩, ⟨15, 0⟩], ⟨21168, 0⟩⟩, [10], [11, 12, 13]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [11], [12, 13]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [12], [13]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [3, 4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [4, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2, 2], [5, 6, 7, 7, 7, 8, 8, 8, 8], [6, 7, 7, 7, 8, 8, 8, 8], [7, 7, 7, 8, 8, 8, 8], [5, 9, 8, 8, 8, 8], [9, 8, 8, 8, 8], [8, 8, 8, 8], [10, 10, 10], [11, 11], [12], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0015 w150MassD6Chunk0015_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0016 w150MassD6Chunk0016_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558723664997312469583047457404791967114287325380052685655544952199818961711672053465088⟩]

theorem w150D6Packet0020_fast : w150D6Packet0020.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0020_checked : w150D6Packet0020.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0020_fast

theorem w150D6Packet0020_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0020) 32651735040000000000000 366578524800 = true := by decide +kernel


end Goldbach.DS7.Finite
