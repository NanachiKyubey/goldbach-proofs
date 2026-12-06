import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0017 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4950, 5748, 6000, 6126, 6516, 6660], 10⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨9, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨9, 0⟩], ⟨29952, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨14, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩, ⟨9, 0⟩], ⟨33300, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩], ⟨11100, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997312469583100113550626245704713281119232715035297068767712897896120934465536⟩,
  ⟨⟨⟨![5300, 5420, 5660, 6420, 6540, 6660], 10⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 2, 4, 5]], [
      ⟨⟨![⟨3, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨9900, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨7, 0⟩], ⟨29700, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨13, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨32340, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 12⟩, ⟨0, 12⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 32340⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0010 w150MassD6Chunk0010_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558723664997312469798727030741997085471622732452363378064860034762187345488119831986176⟩]

theorem w150D6Packet0017_fast : w150D6Packet0017.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0017_checked : w150D6Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0017_fast

theorem w150D6Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0017) 32651735040000000000000 315742147200 = true := by decide +kernel


end Goldbach.DS7.Finite
