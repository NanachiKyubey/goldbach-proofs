import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part141
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0500 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5528, 5656, 7892, 7948, 8080, 8096], 12⟩, [⟨![456, 480, 660, 660, 672, 672], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 1, 2, 8, 3, 4], ![0, 1, 2, 9, 8, 4], ![0, 1, 2, 9, 7, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 3, 4, 5], ![0, 10, 1, 3, 6, 5], ![0, 10, 11, 1, 6, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 7656⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨6312, 0⟩⟩, [0, 1, 3], [2, 4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨8316, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 6972⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8316⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [1, 1, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [0, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨13, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060578411533941360416274779234631027176505503467438080⟩]

theorem w150D6Packet0500_fast : w150D6Packet0500.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0500_checked : w150D6Packet0500.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0500_fast

theorem w150D6Packet0500_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0500) 32651735040000000000000 60364800 = true := by decide +kernel

def w150D6Packet0501 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6016, 6100, 8536, 8624, 8748, 8776], 13⟩, [⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 672, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩, ⟨![468, 476, 648, 660, 672, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 2, 7, 5, 8], ![0, 1, 2, 4, 9, 8], ![0, 1, 2, 4, 5, 8], ![0, 10, 11, 7, 5, 8], ![0, 10, 1, 6, 3, 5], ![0, 10, 1, 6, 7, 5], ![0, 10, 1, 7, 5, 8], ![0, 12, 10, 1, 6, 3]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ⟨2712, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 4716⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 6060⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5400⟩⟩, [0, 1, 2, 3, 4, 5], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨6, 0⟩, ⟨9, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩], ⟨15468, 0⟩⟩, [6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 4080⟩⟩, [6, 7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨48, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 6⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨0, 12⟩], ⟨0, 26268⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 3], [4, 1, 1, 1, 2, 2, 2, 2, 3], [1, 1, 1, 2, 2, 2, 2, 3], [5, 5, 2, 2, 2, 2, 3], [6, 2, 2, 2, 2, 3], [2, 2, 2, 2, 3], [7, 7, 7, 8], [9, 10, 8], [10, 8], [8], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0843 w150MassD6Chunk0843_checked ⟨24, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581334537216022222111186565610833514876681741926400⟩]

theorem w150D6Packet0501_fast : w150D6Packet0501.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0501_checked : w150D6Packet0501.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0501_fast

theorem w150D6Packet0501_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0501) 32651735040000000000000 28569600 = true := by decide +kernel


end Goldbach.DS7.Finite
