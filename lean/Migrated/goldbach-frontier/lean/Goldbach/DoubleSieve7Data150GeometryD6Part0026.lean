import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part005
import Goldbach.DoubleSieve7Data150MassD6Part006
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0026 : List (ChamberPacket 5) := [
  ⟨⟨⟨![7416, 7560, 8508, 8622, 8946, 9348], 14⟩, [⟨![474, 474, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 660, 660, 660, 660], 1⟩, ⟨![468, 480, 660, 660, 660, 672], 1⟩, ⟨![480, 480, 648, 660, 660, 672], 1⟩, ⟨![558, 558, 570, 621, 621, 672], 1⟩, ⟨![558, 558, 570, 582, 660, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![552, 564, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![558, 558, 576, 576, 660, 672], 1⟩, ⟨![558, 558, 604, 604, 604, 672], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 6, 4, 5], ![0, 1, 2, 6, 5, 7], ![0, 1, 8, 6, 4, 5], ![0, 1, 8, 6, 5, 7], ![0, 1, 8, 9, 6, 4], ![0, 1, 8, 9, 10, 6], ![0, 11, 1, 8, 9, 10], ![0, 11, 8, 6, 4, 5], ![0, 11, 8, 6, 5, 7], ![0, 11, 8, 9, 6, 4], ![0, 11, 8, 9, 10, 6], ![0, 11, 12, 8, 5, 7], ![0, 11, 13, 6, 4, 5], ![0, 11, 13, 6, 5, 7], ![0, 11, 13, 12, 5, 7]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 11220⟩⟩, [0, 1, 2], [3, 4, 5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 660⟩⟩, [0, 1, 2, 3, 4, 5, 6], [7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 28⟩], ⟨0, 49284⟩⟩, [0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [1, 13], [2, 14]⟩,
      ⟨⟨![⟨0, 14⟩, ⟨14, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨11220, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨17, 0⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 11220⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 40044⟩⟩, [7], [8, 9, 10, 11, 12, 13, 14, 15]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 263⟩, ⟨0, 0⟩, ⟨0, 476⟩, ⟨0, 238⟩], ⟨0, 680748⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨179, 0⟩, ⟨263, 0⟩, ⟨182, 0⟩, ⟨294, 0⟩, ⟨238, 0⟩], ⟨680748, 0⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 27⟩, ⟨0, 0⟩, ⟨0, 28⟩, ⟨0, 14⟩], ⟨0, 40044⟩⟩, [8, 9, 10, 11], [12]⟩,
      ⟨⟨![⟨0, 179⟩, ⟨0, 263⟩, ⟨0, 182⟩, ⟨0, 266⟩, ⟨0, 266⟩], ⟨0, 680748⟩⟩, [8, 9, 10, 11], [13, 14, 15]⟩,
      ⟨⟨![⟨179, 0⟩, ⟨263, 0⟩, ⟨238, 0⟩, ⟨238, 0⟩, ⟨238, 0⟩], ⟨680748, 0⟩⟩, [10], [11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 13⟩, ⟨0, 16⟩], ⟨0, 40044⟩⟩, [12], [13, 14, 15]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨0, 14⟩, ⟨13, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 0⟩⟩, [13, 14], [15]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [4, 1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [1, 1, 1, 1, 2, 3, 3, 3, 3, 3, 3, 3, 3], [5, 6, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [6, 6, 2, 3, 3, 3, 3, 3, 3, 3, 3], [7, 2, 3, 3, 3, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3, 3, 3, 3], [8, 8, 8, 8, 8, 8, 8, 8], [9, 10, 10, 11, 12, 12, 12], [10, 10, 11, 12, 12, 12], [13, 11, 12, 12, 12], [11, 12, 12, 12], [14, 14, 14], [4, 15], [15], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0029 w150MassD6Chunk0029_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0030 w150MassD6Chunk0030_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558723664997312466132174284009510073396909438843030356488701447985605770624139547115520⟩]

theorem w150D6Packet0026_fast : w150D6Packet0026.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0026_checked : w150D6Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0026_fast

theorem w150D6Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0026) 32651735040000000000000 201853296000 = true := by decide +kernel

def w150D6Packet0027 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5220, 5976, 6012, 6048, 6084, 6660], 10⟩, [⟨![508, 608, 608, 608, 608, 660], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![528, 600, 600, 600, 600, 672], 1⟩, ⟨![524, 592, 604, 604, 604, 672], 1⟩, ⟨![520, 596, 596, 608, 608, 672], 1⟩, ⟨![516, 600, 600, 600, 612, 672], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩, ⟨![524, 592, 592, 616, 616, 660], 1⟩, ⟨![516, 600, 600, 600, 624, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨4056, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2940, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0031 w150MassD6Chunk0031_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558723664997311582708641894804791078274462657979948661005219364493135583074402206482432⟩]

theorem w150D6Packet0027_fast : w150D6Packet0027.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0027_checked : w150D6Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0027_fast

theorem w150D6Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0027) 32651735040000000000000 1157068800 = true := by decide +kernel


end Goldbach.DS7.Finite
