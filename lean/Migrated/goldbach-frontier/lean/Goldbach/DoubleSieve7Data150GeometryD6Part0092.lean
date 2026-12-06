import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part022
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0092 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7996, 9016, 9892, 9924, 9940, 10832], 16⟩, [⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 2, 8, 6, 7], ![0, 9, 1, 8, 6, 7]], [
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩], ⟨42540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨79632, 0⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨127620, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨127620, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919156692083166201328457635003355916885447822354640965837258752⟩]

theorem w150D6Packet0092_fast : w150D6Packet0092.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0092_checked : w150D6Packet0092.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0092_fast

theorem w150D6Packet0092_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0092) 32651735040000000000000 518553600 = true := by decide +kernel

def w150D6Packet0093 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8184, 9000, 9712, 9752, 10112, 10840], 16⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![464, 480, 660, 660, 660, 676], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![1564, 1784, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![550, 566, 574, 574, 660, 676], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 2, 8, 4, 5], ![0, 9, 1, 2, 8, 4], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 7, 3], ![0, 9, 10, 11, 3, 4], ![0, 9, 10, 2, 3, 4], ![0, 9, 10, 2, 7, 3]], [
      ⟨⟨![⟨45, 0⟩, ⟨45, 0⟩, ⟨86, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨127620, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [0, 1, 5], [2, 6]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨50220, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 6192⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨0, 41⟩, ⟨0, 6⟩], ⟨0, 3960⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5], [1, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0128 w150MassD6Chunk0128_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0129 w150MassD6Chunk0129_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558722242144119917990764919169246286636974689985306582202332218280027056522694651543552⟩]

theorem w150D6Packet0093_fast : w150D6Packet0093.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0093_checked : w150D6Packet0093.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0093_fast

theorem w150D6Packet0093_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0093) 32651735040000000000000 10844160000 = true := by decide +kernel


end Goldbach.DS7.Finite
