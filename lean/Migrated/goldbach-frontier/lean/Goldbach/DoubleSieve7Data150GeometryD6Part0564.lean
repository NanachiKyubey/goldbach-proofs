import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part158
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0564 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4110, 4122, 5952, 6052, 6068, 6096], 9⟩, [⟨![456, 456, 660, 672, 672, 684], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![456, 456, 668, 672, 672, 676], 1⟩, ⟨![460, 460, 660, 672, 672, 676], 1⟩, ⟨![456, 464, 660, 672, 672, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 8, 1, 2, 6, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 660⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 1572⟩⟩, [1], [2]⟩]⟩,
    [[0, 0, 1], [2, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨80, by decide⟩],
    161390602950985656588225328365829453457574894361848003152447164079418700537220393956534878779174032104867595949162102784⟩,
  ⟨⟨⟨![2738, 2742, 3964, 4036, 4058, 4062], 6⟩, [⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 664, 672, 676, 676], 1⟩, ⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0944 w150MassD6Chunk0944_checked ⟨81, by decide⟩],
    161390602950985656588225328365813539114009781189299030920506465812535485940394878829576783931913451000963194881145044992⟩]

theorem w150D6Packet0564_fast : w150D6Packet0564.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0564_checked : w150D6Packet0564.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0564_fast

theorem w150D6Packet0564_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0564) 32651735040000000000000 3571200 = true := by decide +kernel


end Goldbach.DS7.Finite
