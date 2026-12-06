import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part007
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0035 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4910, 5700, 6000, 6150, 6500, 6740], 10⟩, [⟨![540, 576, 576, 576, 660, 672], 1⟩, ⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![464, 600, 600, 600, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![468, 600, 600, 600, 660, 672], 1⟩, ⟨![468, 576, 576, 648, 660, 672], 1⟩, ⟨![468, 504, 648, 648, 660, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨18, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨19, 0⟩, ⟨18, 0⟩], ⟨54432, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨38, 0⟩, ⟨41, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨39, 0⟩, ⟨38, 0⟩, ⟨40, 0⟩, ⟨39, 0⟩, ⟨36, 0⟩], ⟨112212, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨12, 0⟩], ⟨37404, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0037 w150MassD6Chunk0037_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203657117054533372147131518334107796457531184705071762924109824⟩,
  ⟨⟨⟨![6332, 6468, 6740, 7716, 7852, 8092], 12⟩, [⟨![536, 536, 536, 660, 660, 672], 1⟩, ⟨![1604, 1604, 1604, 1980, 1980, 2028], 3⟩, ⟨![558, 558, 558, 625, 625, 676], 1⟩, ⟨![558, 558, 558, 590, 660, 676], 1⟩, ⟨![488, 488, 628, 660, 660, 676], 1⟩, ⟨![488, 558, 558, 660, 660, 676], 1⟩, ⟨![558, 558, 558, 627, 627, 672], 1⟩, ⟨![558, 558, 558, 594, 660, 672], 1⟩, ⟨![492, 492, 624, 660, 660, 672], 1⟩, ⟨![492, 558, 558, 660, 660, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨11, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨11, 0⟩, ⟨11, 0⟩], ⟨33280, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨33, 0⟩, ⟨37, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩, ⟨35, 0⟩], ⟨102480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 35⟩, ⟨0, 35⟩], ⟨0, 102480⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 33⟩, ⟨0, 36⟩, ⟨0, 36⟩, ⟨0, 33⟩, ⟨0, 37⟩], ⟨0, 102480⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0038 w150MassD6Chunk0038_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558722716428517437704454120848487894300281598464648997137359423525659152663761821630464⟩]

theorem w150D6Packet0035_fast : w150D6Packet0035.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0035_checked : w150D6Packet0035.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0035_fast

theorem w150D6Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0035) 32651735040000000000000 191222678400 = true := by decide +kernel


end Goldbach.DS7.Finite
