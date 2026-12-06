import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part105
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0355 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4696, 5036, 5240, 5648, 6740, 8640], 10⟩, [⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 5], ![0, 6, 7, 4, 9, 8], ![0, 6, 7, 3, 4, 5], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 51⟩], ⟨0, 37620⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨2, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨51, 0⟩], ⟨32904, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0627 w150MassD6Chunk0627_checked ⟨9, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844161764980300342983913385813360203573631203195003786804330496⟩,
  ⟨⟨⟨![4798, 4934, 5138, 5546, 6740, 8844], 10⟩, [⟨![507, 507, 507, 507, 672, 900], 1⟩, ⟨![507, 507, 507, 507, 676, 896], 1⟩, ⟨![456, 524, 524, 524, 676, 896], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 524, 524, 524, 672, 900], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 4, 8, 5], ![0, 6, 7, 4, 9, 8], ![0, 6, 7, 3, 4, 5]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 28188⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 51⟩], ⟨0, 28188⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨51, 0⟩], ⟨28188, 0⟩⟩, [2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0628 w150MassD6Chunk0628_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660614322885869807153844186873387241889706968728971053034239295612612278043315011584⟩]

theorem w150D6Packet0355_fast : w150D6Packet0355.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0355_checked : w150D6Packet0355.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0355_fast

theorem w150D6Packet0355_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0355) 32651735040000000000000 649459296000 = true := by decide +kernel

def w150D6Packet0356 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4798, 5002, 5308, 5716, 6740, 8436], 10⟩, [⟨![507, 507, 558, 558, 672, 798], 1⟩, ⟨![507, 507, 558, 558, 676, 794], 1⟩, ⟨![456, 456, 558, 558, 676, 896], 1⟩, ⟨![456, 456, 456, 660, 676, 896], 1⟩, ⟨![456, 558, 558, 558, 676, 794], 1⟩, ⟨![524, 524, 524, 524, 676, 828], 1⟩, ⟨![456, 456, 558, 558, 672, 900], 1⟩, ⟨![456, 558, 558, 558, 672, 798], 1⟩, ⟨![524, 524, 524, 524, 672, 832], 1⟩, ⟨![456, 456, 456, 660, 672, 900], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 3, 7, 8, 5], ![0, 6, 3, 7, 4, 5], ![0, 6, 3, 9, 7, 8], ![0, 6, 2, 3, 4, 5]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 51⟩], ⟨0, 40764⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨37620, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 51⟩], ⟨0, 34272⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩], ⟨37620, 0⟩⟩, [1, 2, 3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 2, 3], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0629 w150MassD6Chunk0629_checked ⟨4, by decide⟩],
    161390602950985728260060282036118072660614322885869807153843760030469235595415027895290274912923000652446839563572215808⟩]

theorem w150D6Packet0356_fast : w150D6Packet0356.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0356_checked : w150D6Packet0356.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0356_fast

theorem w150D6Packet0356_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0356) 32651735040000000000000 324729648000 = true := by decide +kernel


end Goldbach.DS7.Finite
