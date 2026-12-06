import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part149
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0513 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4580, 4620, 6560, 6620, 6740, 6880], 10⟩, [⟨![456, 456, 660, 660, 672, 696], 1⟩, ⟨![456, 456, 660, 660, 676, 692], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![456, 456, 660, 668, 676, 684], 1⟩, ⟨![464, 464, 652, 660, 676, 684], 1⟩, ⟨![456, 464, 652, 660, 676, 692], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 888⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2004⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 2460⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨14, by decide⟩],
    161390602950985728260058146049082151750769070062921438694333772222358713041945962168154931701727948742782539494454198272⟩,
  ⟨⟨⟨![4592, 4692, 6584, 6616, 6740, 6776], 10⟩, [⟨![456, 472, 660, 660, 676, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 464, 660, 668, 676, 676], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩, ⟨![464, 472, 652, 660, 676, 676], 1⟩, ⟨![456, 464, 660, 660, 676, 684], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![456, 476, 660, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 6], ![0, 1, 7, 8, 3, 6], ![0, 9, 1, 2, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2468, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1, 2, 3], [4]⟩]⟩,
    [[0, 1, 2, 3], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0890 w150MassD6Chunk0890_checked ⟨19, by decide⟩],
    161390602950985728260058146049082151750769070062917987821160376940464992740966947503225811028929012763080093324462260224⟩]

theorem w150D6Packet0513_fast : w150D6Packet0513.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0513_checked : w150D6Packet0513.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0513_fast

theorem w150D6Packet0513_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0513) 32651735040000000000000 134092800 = true := by decide +kernel


end Goldbach.DS7.Finite
