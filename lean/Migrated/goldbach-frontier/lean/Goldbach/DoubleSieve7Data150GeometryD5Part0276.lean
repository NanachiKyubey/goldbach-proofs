import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part032
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0276 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6058, 6062, 6072, 6096, 8112], 9⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![2024, 2024, 2024, 2028, 2700], 3⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2028, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2700⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨102, by decide⟩],
    3533692549872346552544329322941207711227009699226621184724224956656779264⟩,
  ⟨⟨⟨![4708, 4716, 4724, 5514, 5538], 7⟩, [⟨![672, 672, 672, 792, 792], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 676, 676, 786, 790], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 676, 676, 788, 788], 1⟩, ⟨![672, 672, 676, 790, 790], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨105, by decide⟩],
    3533692549872346552544305938915358865924045481255808348354690121461661696⟩,
  ⟨⟨⟨![8756, 8776, 9491, 9809, 9968], 13⟩, [⟨![672, 672, 752, 752, 752], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 731, 731, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![2028, 2028, 2248, 2248, 2248], 3⟩, ⟨![2016, 2028, 2252, 2252, 2252], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 1, 2, 3], ![0, 7, 1, 5, 3], ![0, 7, 8, 5, 3]], [
      ⟨⟨![⟨0, 55⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 36960⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨19, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨17120, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 53⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 36960⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨57, 0⟩, ⟨4, 0⟩, ⟨8, 0⟩], ⟨14400, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨57, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨14400, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [3, 4], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨111, by decide⟩],
    3533692549872344983268895476272062099710835015317940617348642662141394944⟩,
  ⟨⟨⟨![6060, 6072, 6279, 6597, 7392], 9⟩, [⟨![676, 676, 731, 731, 786], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 676, 733, 733, 786], 1⟩, ⟨![672, 672, 735, 735, 786], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 3], ![0, 7, 8, 6, 3]], [
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 51⟩, ⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 28848⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨4, 0⟩, ⟨0, 0⟩], ⟨0, 28848⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0187 w150MassD5Chunk0187_checked ⟨117, by decide⟩],
    3533692549872344983268895476271365201423380933344767626152622400844333056⟩]

theorem w150D5Packet0276_fast : w150D5Packet0276.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0276_checked : w150D5Packet0276.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0276_fast

theorem w150D5Packet0276_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0276) 96745881600000000 17294336 = true := by decide +kernel

def w150D5Packet0277 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6728, 6744, 6784, 7334, 8410], 10⟩, [⟨![672, 676, 676, 786, 790], 1⟩, ⟨![676, 676, 676, 786, 786], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 680, 786, 786], 1⟩, ⟨![672, 672, 684, 786, 786], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 3], ![0, 7, 8, 2, 3], ![0, 7, 1, 2, 3], ![0, 7, 1, 6, 3], ![0, 9, 2, 3, 4], ![0, 9, 8, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨74580, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2028⟩⟩, [0, 1, 2, 6], [3, 4, 5, 7]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 53⟩, ⟨0, 2⟩], ⟨0, 111540⟩⟩, [0, 1, 2], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 32904⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨111540, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨51, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 4056⟩⟩, [3, 4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨4, 0⟩], ⟨37620, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2], [3, 1, 1, 1, 2, 2], [1, 1, 1, 2, 2], [4, 4, 5, 5], [6, 5, 5], [5, 5], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨7, by decide⟩],
    3533692549872344983268895476271365201423380938296527783294143500373721088⟩,
  ⟨⟨⟨![5380, 5392, 5424, 5440, 7164], 8⟩, [⟨![672, 672, 676, 680, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![672, 672, 684, 684, 888], 1⟩, ⟨![672, 676, 680, 680, 892], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 6, 1, 2, 5], ![0, 7, 1, 4, 5], ![0, 7, 6, 1, 5]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1352⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 2028⟩⟩, [0, 1], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 676⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2028⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 2], [1, 2, 2], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨12, by decide⟩],
    3533692549872344983268895476271365201423380938296603341157865016650629120⟩,
  ⟨⟨⟨![4036, 4048, 4060, 4068, 5388], 6⟩, [⟨![672, 676, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩, ⟨![672, 676, 678, 678, 896], 1⟩, ⟨![672, 676, 676, 680, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨676, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨14, by decide⟩],
    3533692549872344983268895476271365201423380938296603636304644296096612352⟩,
  ⟨⟨⟨![3366, 3370, 3382, 3386, 4496], 5⟩, [⟨![674, 674, 676, 676, 900], 1⟩, ⟨![676, 676, 676, 676, 896], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨15, by decide⟩],
    3533692549872344983268895476271365201423380938296603654733373971296681984⟩,
  ⟨⟨⟨![3362, 3366, 3382, 3386, 4504], 5⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 676, 676, 676, 900], 1⟩, ⟨![674, 674, 676, 676, 900], 1⟩, ⟨![672, 672, 676, 680, 900], 1⟩, ⟨![672, 672, 678, 678, 900], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0188 w150MassD5Chunk0188_checked ⟨16, by decide⟩],
    3533692549872344983268895476271016752279653897310017159135363840648151040⟩]

theorem w150D5Packet0277_fast : w150D5Packet0277.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0277_checked : w150D5Packet0277.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0277_fast

theorem w150D5Packet0277_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0277) 96745881600000000 1984512 = true := by decide +kernel


end Goldbach.DS7.Finite
