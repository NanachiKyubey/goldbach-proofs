import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0274 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5328, 5418, 5448, 5468, 7138], 8⟩, [⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 692, 692, 880], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 2, 3, 4]], [
      ⟨⟨![⟨7, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨12828, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 7⟩, ⟨0, 6⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 12828⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 0], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨76, by decide⟩],
    7067386626772967808156897128798188391243132572600293557126521792080379904⟩,
  ⟨⟨⟨![6648, 6774, 6790, 6822, 8966], 10⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 678, 678, 678, 894], 1⟩, ⟨![660, 684, 684, 684, 888], 1⟩, ⟨![660, 676, 684, 684, 896], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6744⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3372⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 5400⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨82, by decide⟩],
    7067386626772967808156897128798188391243132572600293852273301071526363136⟩,
  ⟨⟨⟨![3312, 3384, 3390, 3402, 4512], 5⟩, [⟨![660, 676, 676, 676, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 680, 680, 680, 900], 1⟩, ⟨![660, 676, 682, 682, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨83, by decide⟩],
    7067386626772967808156897128797839942099405531613707356675290940877832192⟩,
  ⟨⟨⟨![5328, 5418, 5438, 6298, 6318], 8⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 678, 678, 786, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 3702⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 5730⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 6⟩], ⟨0, 11460⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨87, by decide⟩],
    7067386626772967808156873744771991096796441313642894538734485780882784256⟩]

theorem w150D5Packet0274_fast : w150D5Packet0274.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0274_checked : w150D5Packet0274.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0274_fast

theorem w150D5Packet0274_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0274) 96745881600000000 1175040 = true := by decide +kernel

def w150D5Packet0275 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4721, 4725, 4727, 4731, 6296], 7⟩, [⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![675, 675, 675, 675, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨88, by decide⟩],
    3533692549872346552544376090993950749264119258127854601378864077146685440⟩,
  ⟨⟨⟨![6061, 6065, 6071, 6079, 8124], 9⟩, [⟨![672, 672, 672, 672, 912], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![675, 675, 675, 675, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩, ⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 672⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 672⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨91, by decide⟩],
    3533692549872346552544376090993602300120392217141268105780853946498154496⟩,
  ⟨⟨⟨![5384, 5392, 5400, 5868, 6756], 8⟩, [⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨95, by decide⟩],
    3533692549872346552544329322941556160370736740213131808883004616382349312⟩,
  ⟨⟨⟨![3364, 3368, 3376, 3404, 4488], 5⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨96, by decide⟩],
    3533692549872346552544329322941556160370736740213207366746726132659257344⟩,
  ⟨⟨⟨![3364, 3372, 3376, 3396, 4492], 5⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨97, by decide⟩],
    3533692549872346552544329322941556160370736740213207661893505412105240576⟩,
  ⟨⟨⟨![5390, 5394, 5400, 5420, 7196], 8⟩, [⟨![674, 674, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨99, by decide⟩],
    3533692549872346552544329322941556160370736740213207680322235087305310208⟩]

theorem w150D5Packet0275_fast : w150D5Packet0275.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0275_checked : w150D5Packet0275.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0275_fast

theorem w150D5Packet0275_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0275) 96745881600000000 668672 = true := by decide +kernel


end Goldbach.DS7.Finite
