import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part028
import Goldbach.DoubleSieve7Data150MassD5Part029
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0238 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4896, 5384, 5392, 5400, 7728], 8⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩, ⟨47, 0⟩], ⟨1320, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨36, by decide⟩],
    14134774938542652530044161095450939170513432077901688606711486088929607680⟩,
  ⟨⟨⟨![4104, 5384, 5392, 5400, 8520], 8⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![558, 676, 676, 676, 1014], 1⟩, ⟨![562, 672, 676, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 49⟩, ⟨53, 0⟩], ⟨5172, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨40, by decide⟩],
    14134774938542652530044161095450852058227500317655041982811983556267474944⟩,
  ⟨⟨⟨![3216, 4708, 4716, 4724, 7836], 7⟩, [⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 676, 676, 676, 1116], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![460, 672, 676, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![456, 672, 676, 676, 1120], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 3, 4], ![0, 5, 6, 1, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 456⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨43, by decide⟩],
    14134774938542652530044161095450808502084534437531718670285771537632985088⟩,
  ⟨⟨⟨![5666, 6060, 6072, 6800, 7802], 9⟩, [⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨0, 0⟩], ⟨1320, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 45⟩, ⟨0, 0⟩], ⟨0, 32904⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨34476, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 45⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨2892, 0⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨49, by decide⟩],
    14134774938542652530044114327399067255335640121466845557612641824138067968⟩]

theorem w150D5Packet0238_fast : w150D5Packet0238.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0238_checked : w150D5Packet0238.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0238_fast

theorem w150D5Packet0238_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0238) 96745881600000000 20474880 = true := by decide +kernel

def w150D5Packet0239 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4912, 5384, 5400, 5920, 7184], 8⟩, [⟨![660, 672, 676, 692, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![570, 672, 676, 786, 896], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩], ⟨93744, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨47, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨124164, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨0, 0⟩, ⟨45, 0⟩, ⟨45, 0⟩], ⟨92580, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0168 w150MassD5Chunk0168_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨1, by decide⟩],
    14134774938542652530044114327399067255335640121466921115476363340414976000⟩,
  ⟨⟨⟨![4904, 5392, 5400, 5912, 7192], 8⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 676, 676, 692, 896], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 7, 4], ![0, 5, 6, 2, 4]], [
      ⟨⟨![⟨49, 0⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨47, 0⟩], ⟨97800, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨47, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨97800, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 47⟩], ⟨0, 128220⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨5, by decide⟩],
    14134774938542652530044114327399067255335640121466921410623142619860959232⟩,
  ⟨⟨⟨![7320, 8080, 8096, 8832, 10872], 12⟩, [⟨![660, 676, 676, 688, 900], 1⟩, ⟨![660, 676, 676, 676, 912], 1⟩, ⟨![660, 672, 676, 680, 912], 1⟩, ⟨![558, 672, 672, 786, 912], 1⟩, ⟨![554, 672, 676, 786, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![570, 672, 672, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩, ⟨![566, 672, 676, 786, 900], 1⟩, ⟨![660, 672, 676, 692, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 33156⟩⟩, [0, 6], [1, 7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨53, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨33156, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨49, 0⟩, ⟨55, 0⟩], ⟨136428, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨196, 0⟩, ⟨55, 0⟩], ⟨235800, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 49⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 34500⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨1, 0⟩], ⟨2700, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩, ⟨53, 0⟩], ⟨135084, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨672, 0⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨47, 0⟩, ⟨53, 0⟩, ⟨188, 0⟩, ⟨53, 0⟩], ⟨230400, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 47⟩, ⟨0, 2⟩], ⟨0, 34500⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨44580, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 10, 10], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0169 w150MassD5Chunk0169_checked ⟨17, by decide⟩],
    14134774938542652530044114327398718806191913080480334915025132489212428288⟩]

theorem w150D5Packet0239_fast : w150D5Packet0239.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0239_checked : w150D5Packet0239.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0239_fast

theorem w150D5Packet0239_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0239) 96745881600000000 6672384 = true := by decide +kernel


end Goldbach.DS7.Finite
