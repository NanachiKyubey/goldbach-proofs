import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0278 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4708, 4720, 4744, 5508, 5520], 7⟩, [⟨![672, 676, 676, 788, 788], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 2248⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨19, by decide⟩],
    3533692549872344983268872092245167906976689679339204322765829005453033472⟩,
  ⟨⟨⟨![11460, 11753, 12313, 12637, 13037], 17⟩, [⟨![672, 732, 732, 732, 732], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩, ⟨![676, 731, 731, 731, 731], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 8, 9, 5, 4], ![0, 8, 1, 5, 4], ![0, 8, 1, 7, 4], ![0, 10, 1, 6, 7], ![0, 10, 8, 1, 7]], [
      ⟨⟨![⟨57, 0⟩, ⟨4, 0⟩, ⟨110, 0⟩, ⟨114, 0⟩], ⟨205200, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨1, 0⟩, ⟨28, 0⟩, ⟨28, 0⟩], ⟨60540, 0⟩⟩, [0, 1, 2, 3], [4, 5, 6]⟩,
      ⟨⟨![⟨29, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨23880, 0⟩⟩, [0, 1, 2, 3], [7, 8]⟩,
      ⟨⟨![⟨551, 0⟩, ⟨2, 0⟩, ⟨74, 0⟩, ⟨38, 0⟩], ⟨453720, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨686, 0⟩, ⟨0, 3⟩, ⟨0, 84⟩, ⟨0, 84⟩], ⟨335820, 0⟩⟩, [4], [5, 6]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨10140, 0⟩⟩, [4, 5, 6], [7, 8]⟩,
      ⟨⟨![⟨686, 0⟩, ⟨0, 3⟩, ⟨0, 56⟩, ⟨0, 112⟩], ⟨335820, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 3, 3], [4, 2, 2, 2, 3, 3], [2, 2, 2, 3, 3], [5, 5, 6, 6], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨28, by decide⟩],
    3533692497216199148990302127313048257875618855870392917074087034985906176⟩,
  ⟨⟨⟨![8088, 8264, 8384, 8708, 9756], 12⟩, [⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 714, 714, 714, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 5, 3, 4], ![0, 9, 5, 6, 4], ![0, 9, 8, 6, 4]], [
      ⟨⟨![⟨0, 52⟩, ⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨0, 30876⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨676, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 52⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨0, 30876⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨55, 0⟩, ⟨2, 0⟩], ⟨5628, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩, ⟨0, 0⟩], ⟨30200, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 30200⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 51⟩, ⟨57, 0⟩, ⟨0, 0⟩], ⟨5628, 0⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [4, 4, 5, 5, 5], [6, 5, 5, 5], [5, 5, 5], [3, 7], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨37, by decide⟩],
    3533692497216199148990302127312351359588164773897219925878066773688844288⟩]

theorem w150D5Packet0278_fast : w150D5Packet0278.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0278_checked : w150D5Packet0278.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0278_fast

theorem w150D5Packet0278_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0278) 96745881600000000 174757632 = true := by decide +kernel

def w150D5Packet0279 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5384, 5412, 5420, 5858, 6726], 8⟩, [⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨111540, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨74580, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 53⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨41, by decide⟩],
    3533692497216199148990302127312351359588164778848980083019587873218232320⟩,
  ⟨⟨⟨![3364, 3382, 3388, 3392, 4474], 5⟩, [⟨![672, 676, 678, 678, 896], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨42, by decide⟩],
    3533692497216199148990302127312351359588164778849055640883309389495140352⟩,
  ⟨⟨⟨![3364, 3382, 3384, 3388, 4482], 5⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨43, by decide⟩],
    3533692497216199148990302127312351359588164778849055936030088668941123584⟩,
  ⟨⟨⟨![3364, 3382, 3386, 3932, 3936], 5⟩, [⟨![672, 676, 676, 788, 788], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨44, by decide⟩],
    3533692497216199148990278743286154065141473519891656622491273378297544704⟩,
  ⟨⟨⟨![8211, 8376, 8651, 8761, 9201], 12⟩, [⟨![720, 720, 720, 720, 720], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![1407, 1407, 1407, 1407, 1572], 2⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![676, 731, 731, 731, 731], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨47, by decide⟩],
    1766845432437814819407004626570129742048134958994773958952480833693286400⟩,
  ⟨⟨⟨![5463, 5573, 5628, 5738, 6398], 8⟩, [⟨![676, 676, 676, 676, 896], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![1407, 1407, 1407, 1407, 1572], 2⟩, ⟨![2028, 2138, 2138, 2138, 2358], 3⟩, ⟨![676, 676, 731, 731, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨48, by decide⟩],
    1766845432437814819407004626569432843760680877021600967756460572396224512⟩]

theorem w150D5Packet0279_fast : w150D5Packet0279.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0279_checked : w150D5Packet0279.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0279_fast

theorem w150D5Packet0279_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0279) 96745881600000000 468846848 = true := by decide +kernel


end Goldbach.DS7.Finite
