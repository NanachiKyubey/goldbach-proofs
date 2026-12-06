import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0265 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8080, 8096, 8848, 10184], 12⟩, [⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 8, 5, 3, 4], ![0, 8, 5, 6, 4], ![0, 8, 10, 5, 6], ![0, 8, 10, 11, 6], ![0, 8, 11, 6, 4], ![0, 8, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨672, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨0, 135⟩, ⟨294, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨6, 0⟩, ⟨153, 0⟩, ⟨6, 0⟩], ⟨147180, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨6948, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 45⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 38748⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨126, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨9, by decide⟩],
    7067386679429115211710924324427393192025704533964369725126217018967588864⟩,
  ⟨⟨⟨![5328, 5384, 5400, 5504, 7184], 8⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6756, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨13, by decide⟩],
    7067386679429115211710924324427393192025704533964445282989938535244496896⟩,
  ⟨⟨⟨![5328, 5392, 5400, 5488, 7192], 8⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 3, 4]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨6744, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 8772⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨17, by decide⟩],
    7067386679429115211710924324427393192025704533964445578136717814690480128⟩]

theorem w150D5Packet0265_fast : w150D5Packet0265.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0265_checked : w150D5Packet0265.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0265_fast

theorem w150D5Packet0265_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0265) 96745881600000000 5529600 = true := by decide +kernel

def w150D5Packet0266 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5976, 6060, 6072, 6156, 8136], 9⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨12, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨23, by decide⟩],
    7067386679429115211710924324427044742881977492977859082538707684041949184⟩,
  ⟨⟨⟨![6672, 6728, 6744, 6784, 9072], 10⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 8, 2, 4], ![0, 7, 1, 2, 4], ![0, 7, 1, 6, 4], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨4728, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 1356⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨7404, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3372, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨31, by decide⟩],
    7067386679429115211710924324427044742881977492977859100967437359242018816⟩,
  ⟨⟨⟨![4632, 4708, 4720, 4744, 6396], 7⟩, [⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨34, by decide⟩],
    7067386679429115211710924324426870518310113972484565853168432293917753344⟩]

theorem w150D5Packet0266_fast : w150D5Packet0266.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0266_checked : w150D5Packet0266.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0266_fast

theorem w150D5Packet0266_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0266) 96745881600000000 552960 = true := by decide +kernel

def w150D5Packet0267 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7992, 8080, 8096, 9474, 9558], 12⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 676, 676, 794, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩, ⟨![660, 672, 676, 796, 796], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 4], ![0, 1, 3, 6, 5], ![0, 7, 3, 5, 4], ![0, 7, 3, 6, 5], ![0, 7, 8, 6, 5], ![0, 7, 8, 9, 5], ![0, 7, 9, 5, 4], ![0, 7, 9, 10, 4], ![0, 11, 2, 3, 4], ![0, 11, 7, 3, 4], ![0, 11, 7, 10, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩, ⟨6, 0⟩], ⟨13488, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 4⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨912, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 12⟩, ⟨3, 0⟩, ⟨6, 0⟩], ⟨0, 2640⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨6288, 0⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 4⟩, ⟨6, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨46, by decide⟩],
    7067386679429115211710900940401195897579013275007046264597902524046901248⟩,
  ⟨⟨⟨![10656, 10792, 11724, 12116, 12312], 16⟩, [⟨![672, 672, 752, 752, 752], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![660, 672, 741, 741, 786], 1⟩, ⟨![660, 672, 696, 786, 786], 1⟩, ⟨![660, 676, 739, 739, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![660, 672, 756, 756, 756], 1⟩, ⟨![1980, 2028, 2264, 2264, 2264], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 3], ![0, 1, 8, 2, 3], ![0, 1, 8, 7, 3], ![0, 9, 1, 5, 4], ![0, 9, 1, 6, 4], ![0, 9, 10, 1, 6], ![0, 10, 11, 8, 7], ![0, 10, 1, 8, 7], ![0, 10, 1, 6, 7]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 41⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨0, 25920⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨31584, 0⟩⟩, [0, 1, 6], [2, 3, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1, 2, 6, 7, 8], [3, 4, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨6, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨5664, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨17120, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨6, 0⟩], ⟨31584, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩], ⟨36960, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨51, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨45984, 0⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 171⟩, ⟨0, 18⟩, ⟨0, 18⟩], ⟨0, 185664⟩⟩, [9], [10, 11]⟩,
      ⟨⟨![⟨0, 65⟩, ⟨0, 171⟩, ⟨0, 12⟩, ⟨0, 24⟩], ⟨0, 185664⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [2, 5, 5, 3, 3, 3, 4, 4, 4], [5, 5, 3, 3, 3, 4, 4, 4], [6, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [1, 7, 2, 2, 2], [7, 2, 2, 2], [2, 2, 2], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0186 w150MassD5Chunk0186_checked ⟨58, by decide⟩],
    7067386679429113642435490477757899131365802809069178533591855064726634496⟩]

theorem w150D5Packet0267_fast : w150D5Packet0267.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0267_checked : w150D5Packet0267.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0267_fast

theorem w150D5Packet0267_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0267) 96745881600000000 22545408 = true := by decide +kernel


end Goldbach.DS7.Finite
