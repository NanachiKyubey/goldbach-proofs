import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part141
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0503 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2794, 2798, 3956, 3964, 4036, 4052], 6⟩, [⟨![466, 466, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 660, 660, 672, 672], 1⟩, ⟨![464, 464, 660, 660, 676, 676], 1⟩, ⟨![464, 464, 660, 664, 672, 676], 1⟩, ⟨![464, 468, 660, 660, 672, 676], 1⟩, ⟨![468, 468, 656, 660, 672, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0844 w150MassD6Chunk0844_checked ⟨11, by decide⟩],
    161390602950985728260058146049082151751243354460434034957615323695060581334581817512619169897547481813601370411347476480⟩]

theorem w150D6Packet0503_fast : w150D6Packet0503.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0503_checked : w150D6Packet0503.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0503_fast

theorem w150D6Packet0503_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0503) 32651735040000000000000 230400 = true := by decide +kernel


end Goldbach.DS7.Finite
