import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part001
import Goldbach.DoubleSieve7Data150MassD6Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0010 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7453, 8279, 8366, 8642, 8708, 8952], 14⟩, [⟨![495, 621, 621, 621, 621, 621], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 4, 7, 8], ![0, 1, 6, 4, 5, 8], ![0, 1, 6, 2, 4, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 12780⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 21⟩], ⟨0, 38340⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨19, 0⟩, ⟨0, 3⟩, ⟨21, 0⟩], ⟨38340, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨8, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨38340, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 3, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714591809460617144925955377422860220586966191968723118227193856⟩]

theorem w150D6Packet0010_fast : w150D6Packet0010.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0010_checked : w150D6Packet0010.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0010_fast

theorem w150D6Packet0010_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0010) 32651735040000000000000 104665504320 = true := by decide +kernel

def w150D6Packet0011 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8658, 9330, 9441, 9741, 10119, 10311], 16⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 4, 5, 6], ![0, 1, 2, 4, 7, 6], ![0, 1, 3, 8, 4, 5], ![0, 9, 1, 2, 3, 4], ![0, 9, 1, 2, 4, 7], ![0, 9, 1, 3, 8, 4], ![0, 9, 10, 11, 4, 7], ![0, 9, 10, 1, 4, 7], ![0, 9, 10, 1, 8, 4]], [
      ⟨⟨![⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 38340⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨7, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨4, 0⟩], ⟨12780, 0⟩⟩, [0, 1, 2, 4, 5], [3, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 32⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 61740⟩⟩, [1, 4], [2, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 26⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨26, 0⟩, ⟨4, 0⟩, ⟨9, 0⟩], ⟨40140, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨32, 0⟩, ⟨10, 0⟩, ⟨21, 0⟩], ⟨61740, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 1, 2, 2, 2, 2, 2, 2], [3, 1, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2], [3, 1, 4, 4, 4], [1, 4, 4, 4], [4, 4, 4], [5, 5], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0006 w150MassD6Chunk0006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714604363664087918287483049001706635919798396670604847041478656⟩]

theorem w150D6Packet0011_fast : w150D6Packet0011.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0011_checked : w150D6Packet0011.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0011_fast

theorem w150D6Packet0011_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0011) 32651735040000000000000 191116506240 = true := by decide +kernel

def w150D6Packet0012 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8766, 9246, 9381, 9822, 10056, 10329], 16⟩, [⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 7, 5], ![0, 1, 8, 2, 3, 5], ![0, 1, 8, 2, 7, 5], ![0, 1, 8, 7, 5, 9], ![0, 10, 8, 2, 3, 5], ![0, 10, 8, 2, 7, 5], ![0, 10, 8, 7, 5, 9], ![0, 10, 11, 7, 5, 9]], [
      ⟨⟨![⟨21, 0⟩, ⟨34, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩], ⟨61740, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 23⟩, ⟨0, 8⟩, ⟨0, 6⟩, ⟨0, 14⟩], ⟨0, 41940⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 23⟩, ⟨0, 8⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨15, 0⟩, ⟨7, 0⟩], ⟨19800, 0⟩⟩, [1, 3, 6], [2, 4, 7]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 6⟩, ⟨0, 14⟩], ⟨0, 41940⟩⟩, [3, 4, 6, 7], [5, 8]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 0⟩, ⟨0, 8⟩], ⟨0, 31140⟩⟩, [6, 7, 8], [9]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2], [3, 4, 2, 2, 2, 2], [4, 2, 2, 2, 2], [2, 2, 2, 2], [3, 4, 5], [4, 5], [5], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714604363664090841290757710807543043250778203008976025315966976⟩]

theorem w150D6Packet0012_fast : w150D6Packet0012.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0012_checked : w150D6Packet0012.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0012_fast

theorem w150D6Packet0012_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0012) 32651735040000000000000 232553799360 = true := by decide +kernel

def w150D6Packet0013 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8844, 9144, 9255, 9879, 10167, 10311], 16⟩, [⟨![558, 558, 558, 642, 642, 642], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 3, 4, 5], ![0, 1, 8, 3, 6, 5], ![0, 1, 8, 4, 9, 5], ![0, 10, 11, 4, 9, 5], ![0, 10, 8, 3, 4, 5], ![0, 10, 8, 3, 6, 5], ![0, 10, 8, 4, 9, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨19, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩, ⟨16, 0⟩], ⟨28800, 0⟩⟩, [0, 3, 7], [1, 4, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨19, 0⟩, ⟨8, 0⟩, ⟨12, 0⟩, ⟨12, 0⟩], ⟨28800, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 22770⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 17⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 8⟩], ⟨0, 22770⟩⟩, [3, 4, 7, 8], [5, 9]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨8, 0⟩, ⟨16, 0⟩], ⟨45540, 0⟩⟩, [6], [7, 8, 9]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [0, 4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 5], [0, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨20, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714604363664090840577133864454563261177960246812903644212494336⟩]

theorem w150D6Packet0013_fast : w150D6Packet0013.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0013_checked : w150D6Packet0013.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0013_fast

theorem w150D6Packet0013_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0013) 32651735040000000000000 143337379680 = true := by decide +kernel


end Goldbach.DS7.Finite
