import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part020
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0086 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7808, 9040, 9712, 10088, 10112, 10840], 16⟩, [⟨![456, 574, 574, 660, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![456, 488, 660, 660, 660, 676], 1⟩, ⟨![1540, 1808, 1808, 1808, 1808, 2028], 3⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 7, 3], ![0, 1, 2, 6, 3, 4], ![0, 1, 8, 6, 7, 3], ![0, 1, 8, 6, 3, 4], ![0, 1, 8, 9, 7, 3], ![0, 10, 11, 1, 2, 5], ![0, 10, 1, 2, 4, 5], ![0, 10, 1, 2, 6, 4], ![0, 10, 1, 8, 6, 4]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 81864⟩⟩, [0, 7], [1, 2, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2, 7, 8], [3, 4, 5, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨81864, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 45⟩, ⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 81864⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [5, 5, 5], [0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0119 w150MassD6Chunk0119_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092551973976883579259596147729581471371533015632222227949158400⟩]

theorem w150D6Packet0086_fast : w150D6Packet0086.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0086_checked : w150D6Packet0086.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0086_fast

theorem w150D6Packet0086_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0086) 32651735040000000000000 10844160000 = true := by decide +kernel

def w150D6Packet0087 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6990, 7884, 8384, 8682, 8964, 9496], 14⟩, [⟨![542, 574, 574, 574, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 600, 684], 1⟩, ⟨![1556, 1792, 1792, 1816, 1816, 2028], 3⟩, ⟨![464, 488, 652, 660, 660, 676], 1⟩, ⟨![464, 570, 570, 660, 660, 676], 1⟩, ⟨![464, 574, 574, 652, 660, 676], 1⟩, ⟨![464, 496, 652, 652, 660, 676], 1⟩, ⟨![516, 600, 600, 600, 608, 676], 1⟩, ⟨![456, 480, 660, 660, 660, 684], 1⟩, ⟨![456, 570, 570, 660, 660, 684], 1⟩, ⟨![546, 570, 570, 570, 660, 684], 1⟩, ⟨![546, 570, 570, 578, 660, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 5, 6, 7], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 5, 6], ![0, 1, 8, 9, 4, 5], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 8, 3, 4], ![0, 10, 1, 8, 9, 4], ![0, 10, 11, 2, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨43, 0⟩, ⟨47, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩, ⟨4, 0⟩, ⟨39, 0⟩], ⟨81864, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 15⟩, ⟨0, 13⟩], ⟨0, 42540⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 43⟩, ⟨0, 4⟩, ⟨0, 39⟩], ⟨0, 77400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 43⟩, ⟨0, 47⟩, ⟨0, 45⟩, ⟨0, 39⟩], ⟨0, 127620⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 50220⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩, ⟨6, 0⟩], ⟨54180, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 41⟩, ⟨0, 0⟩], ⟨0, 50220⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0120 w150MassD6Chunk0120_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558722242144119921441638092564528180354352621123819308427886704365220334103956763443200⟩]

theorem w150D6Packet0087_fast : w150D6Packet0087.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0087_checked : w150D6Packet0087.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0087_fast

theorem w150D6Packet0087_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0087) 32651735040000000000000 111410688000 = true := by decide +kernel


end Goldbach.DS7.Finite
