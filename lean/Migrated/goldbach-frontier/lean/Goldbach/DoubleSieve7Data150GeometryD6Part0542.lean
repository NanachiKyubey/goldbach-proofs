import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part157
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0542 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6804, 7208, 8016, 9420, 9470, 9482], 14⟩, [⟨![1576, 1576, 1576, 2016, 2028, 2028], 3⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 678, 678], 1⟩, ⟨![524, 524, 524, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 6, 5], ![0, 1, 2, 7, 6, 5], ![0, 1, 8, 2, 9, 7], ![0, 1, 8, 2, 3, 6], ![0, 1, 8, 2, 7, 6], ![0, 10, 8, 2, 9, 7], ![0, 10, 8, 2, 3, 6], ![0, 10, 8, 2, 7, 6], ![0, 10, 11, 8, 3, 6]], [
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [0, 1, 4], [2, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨52, 0⟩, ⟨52, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 114648⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 34272⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨80376, 0⟩⟩, [6, 7, 8], [9]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 53⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 149328⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3], [4, 4, 3, 3, 3, 3], [1, 3, 3, 3, 3], [3, 3, 3, 3], [5, 5, 6], [7, 6], [6], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0939 w150MassD6Chunk0939_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨6, by decide⟩],
    161390602950985728260057078055548276952162759379519597365909109808332677454097944340688276348705168706900409663566643200⟩]

theorem w150D6Packet0542_fast : w150D6Packet0542.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0542_checked : w150D6Packet0542.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0542_fast

theorem w150D6Packet0542_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0542) 32651735040000000000000 979353600 = true := by decide +kernel

def w150D6Packet0543 : List (ChamberPacket 5) := [
  ⟨⟨⟨![4568, 5080, 6088, 6728, 6764, 6772], 10⟩, [⟨![456, 560, 560, 672, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 678, 678], 1⟩, ⟨![460, 558, 558, 672, 676, 676], 1⟩, ⟨![456, 558, 558, 672, 676, 680], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 2, 7, 8, 9], ![0, 6, 2, 4, 8, 9], ![0, 6, 2, 4, 5, 8]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 25⟩, ⟨0, 26⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 29016⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 50⟩, ⟨0, 52⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 92304⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 102⟩], ⟨0, 68952⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨50, 0⟩, ⟨52, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨114648, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0940 w150MassD6Chunk0940_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨0, by decide⟩],
    161390602950985728260057078055548276952162759379519381686335772603214320117977248183642887251549788382320560834684649472⟩,
  ⟨⟨⟨![2742, 2746, 3956, 4036, 4058, 4062], 6⟩, [⟨![458, 458, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 678, 678], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![456, 460, 660, 672, 676, 676], 1⟩, ⟨![456, 456, 660, 672, 676, 680], 1⟩, ⟨![460, 460, 656, 672, 676, 676], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨1, by decide⟩],
    161390602950985728260057078055548276952162759379515930813162377321320602740046109670916661697063703189042979572572749824⟩]

theorem w150D6Packet0543_fast : w150D6Packet0543.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0543_checked : w150D6Packet0543.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0543_fast

theorem w150D6Packet0543_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0543) 32651735040000000000000 29145600 = true := by decide +kernel

def w150D6Packet0544 : List (ChamberPacket 5) := [
  ⟨⟨⟨![6576, 6672, 6864, 9436, 9656, 11196], 14⟩, [⟨![456, 456, 456, 676, 676, 880], 1⟩, ⟨![456, 456, 456, 672, 676, 884], 1⟩, ⟨![456, 456, 456, 672, 774, 786], 1⟩, ⟨![1466, 1466, 1466, 2016, 2028, 2358], 3⟩, ⟨![456, 505, 505, 672, 676, 786], 1⟩, ⟨![456, 456, 554, 672, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 3, 4], ![0, 6, 7, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨2, 0⟩], ⟨37212, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨35860, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨35860, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 0⟩], ⟨33124, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨6, by decide⟩],
    161390602950985728260057078055548276951925617180761580537668303218694833285568219167000712882838465209995323849949839360⟩,
  ⟨⟨⟨![5634, 5783, 6081, 8227, 8423, 9052], 12⟩, [⟨![456, 456, 456, 744, 744, 744], 1⟩, ⟨![456, 456, 456, 723, 723, 786], 1⟩, ⟨![456, 456, 550, 676, 676, 786], 1⟩, ⟨![1462, 1462, 1462, 2028, 2028, 2358], 3⟩, ⟨![456, 503, 503, 676, 676, 786], 1⟩, ⟨![456, 456, 456, 676, 770, 786], 1⟩, ⟨![456, 456, 660, 676, 676, 676], 1⟩, ⟨![524, 524, 524, 676, 676, 676], 1⟩, ⟨![456, 558, 558, 676, 676, 676], 1⟩, ⟨![456, 456, 456, 676, 778, 778], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨34, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨81480, 0⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨102, 0⟩, ⟨157, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨244440, 0⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 63⟩, ⟨157, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨169200, 0⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨39, 0⟩, ⟨102, 0⟩], ⟨169200, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0941 w150MassD6Chunk0941_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0942 w150MassD6Chunk0942_checked ⟨1, by decide⟩],
    161390602950985728260056544058789296724642160624093061717867125919862036957659229335193989203059829181906024198930694144⟩]

theorem w150D6Packet0544_fast : w150D6Packet0544.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0544_checked : w150D6Packet0544.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0544_fast

theorem w150D6Packet0544_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0544) 32651735040000000000000 4268621785200 = true := by decide +kernel


end Goldbach.DS7.Finite
