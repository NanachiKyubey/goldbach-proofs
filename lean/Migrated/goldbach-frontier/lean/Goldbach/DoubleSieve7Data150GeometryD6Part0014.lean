import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0014 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5614, 5726, 5941, 6025, 6193, 6501], 10⟩, [⟨![558, 558, 608, 608, 608, 660], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩, ⟨![558, 558, 621, 621, 621, 621], 1⟩, ⟨![558, 558, 582, 582, 660, 660], 1⟩, ⟨![558, 558, 582, 621, 621, 660], 1⟩, ⟨![532, 584, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 4, 8, 9], ![0, 6, 7, 4, 5, 9], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨12, 0⟩, ⟨13, 0⟩, ⟨25, 0⟩, ⟨25, 0⟩], ⟨45000, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 21⟩, ⟨0, 9⟩, ⟨0, 8⟩, ⟨8, 0⟩, ⟨0, 0⟩], ⟨0, 16740⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨9, 0⟩, ⟨8, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨16740, 0⟩⟩, [1, 2, 3], [4]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨15, 0⟩, ⟨8, 0⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 2], [3, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨25, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714604363664090841335359201204601754232649183095469754921517056⟩,
  ⟨⟨⟨![3438, 3498, 3528, 3573, 3663, 3900], 6⟩, [⟨![588, 588, 588, 588, 588, 660], 1⟩, ⟨![600, 600, 600, 600, 600, 600], 1⟩, ⟨![570, 570, 570, 570, 660, 660], 1⟩, ⟨![570, 570, 600, 600, 600, 660], 1⟩, ⟨![570, 570, 570, 615, 615, 660], 1⟩, ⟨![540, 600, 600, 600, 600, 660], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0007 w150MassD6Chunk0007_checked ⟨26, by decide⟩],
    161390602950985728260060282036213558725562134901646897187714604363664090841335533425775816237618625577440908508204630016⟩]

theorem w150D6Packet0014_fast : w150D6Packet0014.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0014_checked : w150D6Packet0014.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0014_fast

theorem w150D6Packet0014_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0014) 32651735040000000000000 164016640800 = true := by decide +kernel

def w150D6Packet0015 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4668, 5817, 6141, 6303, 6411, 6660], 10⟩, [⟨![456, 621, 621, 621, 621, 660], 1⟩, ⟨![456, 618, 618, 618, 618, 672], 1⟩, ⟨![456, 604, 604, 604, 660, 672], 1⟩, ⟨![456, 576, 576, 660, 660, 672], 1⟩, ⟨![456, 492, 660, 660, 660, 672], 1⟩, ⟨![512, 604, 604, 604, 604, 672], 1⟩, ⟨![456, 608, 608, 608, 660, 660], 1⟩, ⟨![456, 582, 582, 660, 660, 660], 1⟩, ⟨![456, 504, 660, 660, 660, 660], 1⟩, ⟨![508, 608, 608, 608, 608, 660], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩], ⟨42528, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩, ⟨16, 0⟩, ⟨14, 0⟩], ⟨42528, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 42528⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 13⟩, ⟨0, 15⟩, ⟨0, 14⟩, ⟨0, 14⟩], ⟨0, 42528⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0008 w150MassD6Chunk0008_checked ⟨4, by decide⟩],
    161390602950985728260060282036213558723664997312469583100113538084302198266846702428002965098938408977145927369588998144⟩]

theorem w150D6Packet0015_fast : w150D6Packet0015.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0015_checked : w150D6Packet0015.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0015_fast

theorem w150D6Packet0015_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0015) 32651735040000000000000 258989011200 = true := by decide +kernel


end Goldbach.DS7.Finite
