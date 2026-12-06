import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0032 : List (ChamberPacket 5) := [
  ⟨⟨⟨![9675, 9819, 9891, 10002, 10449, 11364], 17⟩, [⟨![588, 588, 588, 588, 588, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 564, 576, 660, 672], 1⟩, ⟨![558, 570, 570, 570, 660, 672], 1⟩, ⟨![564, 564, 600, 600, 600, 672], 1⟩, ⟨![564, 564, 564, 618, 618, 672], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![567, 567, 567, 567, 660, 672], 1⟩, ⟨![2928, 2928, 2928, 2928, 2928, 3360], 5⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 3, 4], ![0, 1, 2, 6, 7, 4], ![0, 1, 8, 2, 6, 7], ![0, 1, 8, 9, 2, 7], ![0, 1, 8, 9, 10, 2], ![0, 11, 1, 3, 4, 5], ![0, 12, 2, 3, 4, 5], ![0, 12, 2, 6, 3, 4], ![0, 12, 2, 6, 7, 4], ![0, 12, 11, 3, 4, 5]], [
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨12, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨20, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2940⟩⟩, [0, 1, 2, 3, 4, 5], [6]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 10584⟩⟩, [0, 1, 2, 3, 4, 5], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩, ⟨12, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨21, 0⟩, ⟨14, 0⟩, ⟨22, 0⟩, ⟨18, 0⟩], ⟨52920, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨7, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨17640, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨0, 7⟩], ⟨0, 18228⟩⟩, [6], [7, 8, 9, 10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 15⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [7, 8, 9], [10]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 7⟩, ⟨8, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 3, 3, 3, 3], [4, 1, 1, 1, 2, 3, 3, 3, 3], [1, 1, 1, 2, 3, 3, 3, 3], [5, 5, 2, 3, 3, 3, 3], [6, 2, 3, 3, 3, 3], [2, 3, 3, 3, 3], [7, 7, 7, 7], [8, 8, 9], [10, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894817345281748159067557997013961236396152521055259792183918592⟩]

theorem w150D6Packet0032_fast : w150D6Packet0032.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0032_checked : w150D6Packet0032.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0032_fast

theorem w150D6Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0032) 32651735040000000000000 58575208320 = true := by decide +kernel

def w150D6Packet0033 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6612, 8189, 8529, 8699, 8927, 9444], 14⟩, [⟨![456, 618, 618, 618, 618, 672], 1⟩, ⟨![456, 617, 617, 617, 617, 676], 1⟩, ⟨![1368, 1808, 1808, 1808, 1980, 2028], 3⟩, ⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨23, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨23, 0⟩], ⟨63636, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨42, 0⟩, ⟨42, 0⟩, ⟨45, 0⟩, ⟨43, 0⟩], ⟨127272, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127272⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 42⟩, ⟨0, 44⟩, ⟨0, 43⟩, ⟨0, 43⟩], ⟨0, 127272⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0035 w150MassD6Chunk0035_checked ⟨15, by decide⟩],
    161390602950985728260060282036213558722716428517437488827203644575111026925712714713622037598327172448953103011578642432⟩]

theorem w150D6Packet0033_fast : w150D6Packet0033.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0033_checked : w150D6Packet0033.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0033_fast

theorem w150D6Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0033) 32651735040000000000000 104430150400 = true := by decide +kernel


end Goldbach.DS7.Finite
