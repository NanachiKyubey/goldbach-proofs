import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part045
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0204 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5988, 6504, 7104, 7620, 7956, 8028], 12⟩, [⟨![552, 564, 564, 588, 660, 672], 1⟩, ⟨![480, 492, 636, 660, 660, 672], 1⟩, ⟨![480, 564, 564, 660, 660, 672], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![468, 564, 564, 660, 672, 672], 1⟩, ⟨![468, 570, 570, 660, 660, 672], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![468, 480, 648, 660, 672, 672], 1⟩, ⟨![468, 492, 648, 660, 660, 672], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![552, 564, 564, 576, 672, 672], 1⟩, ⟨![546, 570, 570, 582, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 7, 8, 5], ![0, 1, 6, 7, 4, 5], ![0, 1, 6, 3, 4, 5], ![0, 9, 10, 7, 8, 5], ![0, 9, 10, 7, 4, 5], ![0, 9, 10, 11, 8, 5], ![0, 9, 6, 7, 8, 5], ![0, 9, 6, 7, 4, 5], ![0, 9, 6, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨0, 2⟩, ⟨12, 0⟩], ⟨20280, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨10140, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨21168, 0⟩⟩, [1, 4, 7], [2, 5, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨13, 0⟩, ⟨0, 1⟩], ⟨11928, 0⟩⟩, [1, 2, 7, 8], [3, 9]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩], ⟨0, 21168⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨13, 0⟩, ⟨0, 1⟩], ⟨11928, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 3, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [2, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0268 w150MassD6Chunk0268_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0269 w150MassD6Chunk0269_checked ⟨6, by decide⟩],
    161390602950985728260060282036149901349404544622273694119694611724434255900023319544853276155909875403344107399985233920⟩]

theorem w150D6Packet0204_fast : w150D6Packet0204.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0204_checked : w150D6Packet0204.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0204_fast

theorem w150D6Packet0204_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0204) 32651735040000000000000 43809984000 = true := by decide +kernel


end Goldbach.DS7.Finite
