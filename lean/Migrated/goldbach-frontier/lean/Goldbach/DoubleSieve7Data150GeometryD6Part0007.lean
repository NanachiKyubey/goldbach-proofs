import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0007 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8388, 9072, 9603, 9927, 10239, 10371], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 5, 6], ![0, 1, 2, 7, 3, 6], ![0, 1, 3, 5, 6, 8], ![0, 1, 3, 4, 9, 8], ![0, 1, 3, 4, 5, 8], ![0, 10, 1, 3, 4, 9], ![0, 10, 1, 2, 3, 4], ![0, 10, 1, 2, 7, 3], ![0, 10, 11, 3, 4, 9]], [
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨32, 0⟩, ⟨10, 0⟩, ⟨21, 0⟩], ⟨61740, 0⟩⟩, [0, 7], [1, 8]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨38340, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 36108⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 32⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 61740⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨32, 0⟩, ⟨10, 0⟩, ⟨21, 0⟩], ⟨59508, 0⟩⟩, [4, 6], [5, 7, 8]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 37908⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [5, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [0, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨11, by decide⟩],
    161390602950985728260060282036213558725562134902530320720103796528455736668658942306915448584357607875731407947687788544⟩]

theorem w150D6Packet0007_fast : w150D6Packet0007.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0007_checked : w150D6Packet0007.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0007_fast

theorem w150D6Packet0007_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0007) 32651735040000000000000 356865678720 = true := by decide +kernel

def w150D6Packet0008 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7446, 7890, 8337, 8757, 8901, 9069], 14⟩, [⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 2, 3, 4], ![0, 6, 7, 8, 2, 3], ![0, 6, 7, 8, 9, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨28908, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨6, 0⟩, ⟨14, 0⟩], ⟨39708, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨10, 0⟩, ⟨21, 0⟩, ⟨6, 0⟩, ⟨14, 0⟩], ⟨41940, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 11⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 7⟩], ⟨0, 19800⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558725562134902530320720103796528455739591662216968721284991688587682069779125962276864⟩]

theorem w150D6Packet0008_fast : w150D6Packet0008.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0008_checked : w150D6Packet0008.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0008_fast

theorem w150D6Packet0008_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0008) 32651735040000000000000 282796246080 = true := by decide +kernel

def w150D6Packet0009 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8568, 8892, 9423, 10074, 10272, 10371], 16⟩, [⟨![558, 558, 558, 642, 642, 642], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 3, 4, 5, 8], ![0, 9, 1, 6, 4, 5], ![0, 9, 1, 6, 7, 5], ![0, 9, 1, 4, 5, 8], ![0, 9, 10, 1, 7, 5], ![0, 9, 10, 1, 5, 8], ![0, 9, 10, 11, 1, 8]], [
      ⟨⟨![⟨3, 0⟩, ⟨0, 19⟩, ⟨0, 8⟩, ⟨0, 12⟩, ⟨0, 12⟩], ⟨0, 28800⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 2⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [0, 1, 2, 4, 5, 7], [3, 6, 8]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 19⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 16⟩], ⟨0, 28800⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 16⟩], ⟨0, 45540⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [7, 8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [3, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [1, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0005 w150MassD6Chunk0005_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558725562134902530320720103796528455739590948593122368305209615769725873706744858804224⟩,
  ⟨⟨⟨![3244, 3296, 3661, 3700, 3778, 3921], 6⟩, [⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558725562134902530320720103796528455739591706818459118343702670458662156272855567826944⟩]

theorem w150D6Packet0009_fast : w150D6Packet0009.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0009_checked : w150D6Packet0009.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0009_fast

theorem w150D6Packet0009_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0009) 32651735040000000000000 339828618240 = true := by decide +kernel


end Goldbach.DS7.Finite
