import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part001
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0004 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7220, 8044, 8284, 8752, 9010, 9090], 14⟩, [⟨![534, 582, 582, 582, 660, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![480, 582, 582, 636, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 6, 2, 3, 5], ![0, 1, 6, 7, 2, 5], ![0, 1, 6, 7, 8, 5], ![0, 9, 1, 6, 7, 8]], [
      ⟨⟨![⟨0, 10⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 49464⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 4⟩, ⟨0, 9⟩], ⟨0, 23400⟩⟩, [0, 1, 2, 3], [4]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 19⟩, ⟨0, 23⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 49464⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 45000⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 1], [2, 2, 1], [3, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨9, by decide⟩],
    161390602950985728260060282036213558725562134902533771593277191810349454046590080819641674138843693069008989209799688192⟩,
  ⟨⟨⟨![5240, 5722, 5854, 6325, 6391, 6468], 10⟩, [⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨10, by decide⟩],
    161390602950985728260060282036213558725562134902533771593277191810349456969593355481447510546174672875347360388074176512⟩]

theorem w150D6Packet0004_fast : w150D6Packet0004.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0004_checked : w150D6Packet0004.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0004_fast

theorem w150D6Packet0004_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0004) 32651735040000000000000 283866768000 = true := by decide +kernel

def w150D6Packet0005 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7398, 7866, 8106, 8910, 9030, 9090], 14⟩, [⟨![558, 558, 558, 642, 642, 642], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![546, 570, 570, 594, 660, 660], 1⟩, ⟨![546, 570, 570, 627, 627, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩, ⟨![480, 570, 570, 660, 660, 660], 1⟩, ⟨![558, 558, 558, 606, 660, 660], 1⟩, ⟨![558, 558, 558, 633, 633, 660], 1⟩, ⟨![504, 504, 612, 660, 660, 660], 1⟩, ⟨![504, 558, 558, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 15180⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 12⟩, ⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 8⟩, ⟨0, 16⟩], ⟨0, 45540⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 11⟩, ⟨0, 15⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0002 w150MassD6Chunk0002_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨3, by decide⟩],
    161390602950985728260060282036213558725562134902533771593277191810349456968879731635094530764101854919151288006970703872⟩]

theorem w150D6Packet0005_fast : w150D6Packet0005.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0005_checked : w150D6Packet0005.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0005_fast

theorem w150D6Packet0005_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0005) 32651735040000000000000 156545110080 = true := by decide +kernel

def w150D6Packet0006 : List (ChamberPacket 5) := [
  ⟨⟨⟨![8209, 9095, 9758, 10058, 10148, 10332], 16⟩, [⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![495, 621, 621, 621, 621, 621], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![2664, 2916, 2916, 3168, 3168, 3168], 5⟩, ⟨![516, 600, 600, 600, 642, 642], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![480, 528, 636, 636, 660, 660], 1⟩, ⟨![480, 504, 636, 660, 660, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 3, 4], ![0, 1, 8, 2, 6, 5], ![0, 2, 9, 3, 10, 4], ![0, 2, 9, 3, 11, 10], ![0, 2, 9, 7, 3, 4], ![0, 2, 3, 10, 4, 5], ![0, 2, 3, 11, 6, 5], ![0, 2, 3, 11, 10, 5]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 19⟩, ⟨3, 0⟩, ⟨0, 21⟩], ⟨0, 36108⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨6, 0⟩, ⟨19, 0⟩, ⟨6, 0⟩, ⟨12, 0⟩], ⟨36108, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 8⟩, ⟨0, 8⟩, ⟨0, 21⟩], ⟨0, 36108⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 0⟩], ⟨0, 25632⟩⟩, [0, 1, 2, 3], [4, 5, 6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 21⟩, ⟨0, 32⟩, ⟨0, 10⟩, ⟨0, 21⟩], ⟨0, 61740⟩⟩, [4, 7], [5, 8, 9]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨21, 0⟩, ⟨32, 0⟩, ⟨19, 0⟩, ⟨12, 0⟩], ⟨61740, 0⟩⟩, [4, 5], [6]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 19⟩, ⟨0, 6⟩, ⟨0, 12⟩], ⟨0, 36108⟩⟩, [4, 5, 6], [7, 8, 9]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨6, 0⟩, ⟨19, 0⟩, ⟨0, 3⟩, ⟨21, 0⟩], ⟨36108, 0⟩⟩, [8], [9]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3], [3, 3, 3, 3, 3, 3], [4, 5, 6, 6, 6], [5, 6, 6, 6], [6, 6, 6], [4, 4], [7], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0003 w150MassD6Chunk0003_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0004 w150MassD6Chunk0004_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558725562134902530320720103783974252265895297414635336602169024775671029526218873503744⟩]

theorem w150D6Packet0006_fast : w150D6Packet0006.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0006_checked : w150D6Packet0006.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0006_fast

theorem w150D6Packet0006_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0006) 32651735040000000000000 277567508160 = true := by decide +kernel


end Goldbach.DS7.Finite
