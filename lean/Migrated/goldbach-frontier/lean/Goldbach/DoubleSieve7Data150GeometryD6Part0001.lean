import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0001 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4599, 6080, 6236, 6314, 6366, 6405], 10⟩, [⟨![2280, 3144, 3144, 3144, 3144, 3144], 5⟩, ⟨![456, 621, 621, 621, 621, 660], 1⟩, ⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![495, 621, 621, 621, 621, 621], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558725562134902533771645933325102684540949114677857429434098053339969983479615749881856⟩,
  ⟨⟨⟨![2827, 3544, 3700, 3778, 3830, 3921], 6⟩, [⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![456, 621, 621, 621, 621, 660], 1⟩, ⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![495, 621, 621, 621, 621, 621], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558725562134902533771645933325102684540949114677856764820100160882033531576085609709568⟩,
  ⟨⟨⟨![4843, 5833, 6097, 6229, 6455, 6543], 10⟩, [⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![495, 621, 621, 621, 621, 621], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩], ⟨30096, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨10032, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 7⟩], ⟨0, 10548⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558725562134902533771645933325090424576622187566989898043882958408564581663108140892160⟩]

theorem w150D6Packet0001_fast : w150D6Packet0001.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0001_checked : w150D6Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0001_fast

theorem w150D6Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0001) 32651735040000000000000 489080384640 = true := by decide +kernel

def w150D6Packet0002 : List (ChamberPacket 5) := [
  ⟨⟨⟨![3006, 3492, 3600, 3654, 3906, 3942], 6⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![480, 600, 600, 600, 660, 660], 1⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558725562134902533771645933337644628047395549094661476890298291240769283544836955176960⟩,
  ⟨⟨⟨![3222, 3276, 3384, 3861, 3915, 3942], 6⟩, [⟨![540, 540, 540, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 642, 642, 642], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨8, by decide⟩],
    161390602950985728260060282036213558725562134902533987272850529015467814305000427792139919861257235243731136835852697600⟩]

theorem w150D6Packet0002_fast : w150D6Packet0002.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0002_checked : w150D6Packet0002.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0002_fast

theorem w150D6Packet0002_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0002) 32651735040000000000000 53569252800 = true := by decide +kernel

def w150D6Packet0003 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8055, 9207, 9603, 10125, 10239, 10371], 16⟩, [⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![495, 621, 621, 621, 621, 621], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 1, 6, 3, 5], ![0, 9, 1, 6, 8, 5], ![0, 9, 1, 3, 4, 5], ![0, 9, 10, 11, 8, 5], ![0, 9, 10, 1, 8, 5], ![0, 9, 10, 1, 4, 5]], [
      ⟨⟨![⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 49464⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 19⟩, ⟨0, 23⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 49464⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 7⟩], ⟨0, 7200⟩⟩, [2, 4], [3, 5]⟩,
      ⟨⟨![⟨10, 0⟩, ⟨21, 0⟩, ⟨21, 0⟩, ⟨10, 0⟩, ⟨21, 0⟩], ⟨49464, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨27864, 0⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨8, 0⟩, ⟨21, 0⟩], ⟨33876, 0⟩⟩, [7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨7, 0⟩], ⟨7200, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [1, 1, 1, 1, 1, 1], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0001 w150MassD6Chunk0001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558725562134902533771593277179256145983273228553148062827723510860864307107480985403392⟩]

theorem w150D6Packet0003_fast : w150D6Packet0003.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0003_checked : w150D6Packet0003.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0003_fast

theorem w150D6Packet0003_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0003) 32651735040000000000000 356865678720 = true := by decide +kernel


end Goldbach.DS7.Finite
