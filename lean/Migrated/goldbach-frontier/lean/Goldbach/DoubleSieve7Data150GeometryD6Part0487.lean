import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part138
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0487 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4140, 4212, 5868, 5952, 6000, 6228], 9⟩, [⟨![456, 456, 660, 660, 660, 708], 1⟩, ⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![480, 480, 636, 660, 660, 684], 1⟩, ⟨![468, 468, 648, 660, 672, 684], 1⟩, ⟨![456, 468, 648, 660, 672, 696], 1⟩, ⟨![456, 480, 636, 660, 660, 708], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 456, 660, 660, 672, 696], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 4, 5], ![0, 8, 1, 7, 4, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1116⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨660, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [3]⟩]⟩,
    [[0, 1, 2], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨6, by decide⟩],
    161390602950985728260058146049113980437899296408019383158215168756125142235596992422071121396249110950591341630488313856⟩,
  ⟨⟨⟨![2752, 2888, 3952, 3968, 3976, 4064], 6⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨7, by decide⟩],
    161390602950985728260058146049113980437899296408015932285041760920027951161256450085563154308117342766187013731682091008⟩]

theorem w150D6Packet0487_fast : w150D6Packet0487.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0487_checked : w150D6Packet0487.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0487_fast

theorem w150D6Packet0487_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0487) 32651735040000000000000 1694361600 = true := by decide +kernel

def w150D6Packet0488 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4592, 4756, 6584, 6616, 6676, 6776], 10⟩, [⟨![456, 476, 660, 660, 672, 676], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 472, 660, 668, 668, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 668, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![456, 468, 660, 660, 672, 684], 1⟩, ⟨![456, 468, 660, 668, 672, 676], 1⟩, ⟨![464, 476, 652, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 1, 2, 3, 4], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 5400⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 8748⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨24, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 636⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0828 w150MassD6Chunk0828_checked ⟨12, by decide⟩],
    161390602950985728260058146049113980437899296408015932285041773474231421934617977757142000723450174970888895460496375808⟩]

theorem w150D6Packet0488_fast : w150D6Packet0488.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0488_checked : w150D6Packet0488.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0488_fast

theorem w150D6Packet0488_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0488) 32651735040000000000000 81100800 = true := by decide +kernel


end Goldbach.DS7.Finite
