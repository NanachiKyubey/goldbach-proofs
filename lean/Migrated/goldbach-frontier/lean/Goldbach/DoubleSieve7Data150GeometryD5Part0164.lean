import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part019
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0164 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7082, 8478, 9440, 12668, 12732], 14⟩, [⟨![456, 648, 672, 912, 912], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 4, 6, 7], ![0, 1, 4, 7, 5], ![0, 1, 8, 2, 5], ![0, 1, 8, 7, 5], ![0, 9, 2, 3, 4], ![0, 9, 2, 4, 5], ![0, 9, 10, 2, 3], ![0, 11, 4, 6, 7], ![0, 11, 4, 7, 5], ![0, 11, 9, 4, 5], ![0, 11, 12, 7, 5], ![0, 11, 12, 9, 5], ![0, 13, 8, 2, 5], ![0, 13, 8, 7, 5], ![0, 13, 12, 7, 5], ![0, 13, 12, 9, 5], ![0, 13, 9, 2, 5], ![0, 13, 9, 10, 2]], [
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨84960, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨50688, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 2016⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [6, 7, 8, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 17856⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨912, 0⟩⟩, [0, 1, 2, 3, 4, 5, 9, 10], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 17⟩, ⟨34, 0⟩, ⟨0, 34⟩], ⟨0, 27840⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨33360, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨51, 0⟩, ⟨51, 0⟩, ⟨102, 0⟩], ⟨185424, 0⟩⟩, [4, 14], [5, 15]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨50, 0⟩, ⟨51, 0⟩, ⟨67, 0⟩], ⟨151488, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 26⟩, ⟨0, 25⟩, ⟨0, 0⟩, ⟨0, 25⟩], ⟨0, 50856⟩⟩, [6, 7], [8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨16, 0⟩], ⟨14400, 0⟩⟩, [6, 7, 8], [9, 10, 11, 12, 13]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨1, 0⟩], ⟨2928, 0⟩⟩, [6, 7, 8, 11], [12, 13, 14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 1344⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ⟨32448, 0⟩⟩, [9, 10, 11, 12, 13], [14, 15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 4⟩], ⟨0, 8976⟩⟩, [12, 14, 15, 16], [13, 17, 18, 19]⟩,
      ⟨⟨![⟨0, 43⟩, ⟨0, 51⟩, ⟨0, 51⟩, ⟨0, 0⟩], ⟨0, 86928⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 47⟩], ⟨0, 40272⟩⟩, [16, 17], [18, 19]⟩,
      ⟨⟨![⟨0, 78⟩, ⟨0, 75⟩, ⟨0, 75⟩, ⟨0, 100⟩], ⟨0, 225768⟩⟩, [18], [19]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 7, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [9, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12], [13, 3, 5, 5, 14, 14, 14, 14, 14, 14], [3, 5, 5, 14, 14, 14, 14, 14, 14], [12, 12, 14, 14, 14, 14, 14, 14], [15, 14, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14, 14], [8, 16, 16, 15, 15], [16, 16, 15, 15], [15, 17, 17], [17, 17], [18], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨26, by decide⟩],
    14134775254479527535715639345113505915535769307062404469364608791247585280⟩,
  ⟨⟨⟨![6114, 7318, 8088, 10820, 10860], 12⟩, [⟨![564, 564, 672, 900, 900], 1⟩, ⟨![468, 660, 672, 900, 900], 1⟩, ⟨![464, 660, 676, 900, 900], 1⟩, ⟨![456, 660, 676, 904, 904], 1⟩, ⟨![456, 660, 676, 900, 908], 1⟩, ⟨![456, 660, 672, 906, 906], 1⟩, ⟨![456, 660, 672, 900, 912], 1⟩, ⟨![562, 562, 676, 900, 900], 1⟩, ⟨![558, 558, 676, 904, 904], 1⟩, ⟨![558, 558, 676, 900, 908], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![558, 558, 672, 906, 906], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 4, 6], ![0, 7, 3, 8, 9], ![0, 7, 3, 4, 9], ![0, 7, 2, 3, 4], ![0, 5, 10, 8, 9], ![0, 5, 10, 11, 8], ![0, 5, 3, 8, 9], ![0, 5, 3, 4, 9], ![0, 5, 4, 6, 10], ![0, 5, 4, 10, 9]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 3144⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨24, 0⟩, ⟨0, 0⟩], ⟨15564, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 9⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨0, 9588⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4944⟩⟩, [1, 8, 9], [2, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 51⟩], ⟨0, 45900⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨53, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨91800, 0⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 34⟩, ⟨34, 0⟩], ⟨7752, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨53448, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 34⟩], ⟨0, 30600⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 15⟩, ⟨0, 51⟩, ⟨0, 102⟩], ⟨0, 145248⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨51, 0⟩, ⟨34, 0⟩], ⟨64872, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 5, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [6, 7, 7, 8, 8], [7, 7, 8, 8], [9, 3, 3], [3, 3], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0112 w150MassD5Chunk0112_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨7, by decide⟩],
    14134775254479527535715639345113505915533173158633137055550343543082975232⟩]

theorem w150D5Packet0164_fast : w150D5Packet0164.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0164_checked : w150D5Packet0164.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0164_fast

theorem w150D5Packet0164_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0164) 96745881600000000 16555008 = true := by decide +kernel

def w150D5Packet0165 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7876, 9036, 10784, 14496, 15408], 16⟩, [⟨![456, 660, 672, 900, 912], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![556, 556, 676, 900, 912], 1⟩, ⟨![558, 558, 672, 900, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![456, 656, 676, 900, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 5, 8, 7], ![0, 1, 5, 7, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 4], ![0, 9, 10, 5, 4], ![0, 9, 10, 11, 5], ![0, 9, 12, 2, 5], ![0, 9, 12, 11, 5], ![0, 13, 6, 3, 4], ![0, 13, 6, 7, 4], ![0, 13, 14, 7, 4], ![0, 13, 14, 10, 4], ![0, 13, 9, 3, 4], ![0, 13, 9, 10, 4], ![0, 14, 5, 8, 7], ![0, 14, 5, 7, 4], ![0, 14, 10, 5, 4], ![0, 14, 10, 11, 5], ![0, 14, 11, 5, 8], ![0, 14, 11, 15, 8]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 1⟩], ⟨1116, 0⟩⟩, [0, 2, 3, 12, 13, 14, 15, 16, 17], [1, 4, 5, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨10332, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨20676, 0⟩⟩, [0, 1, 2, 3, 4, 5], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨2, 0⟩], ⟨39648, 0⟩⟩, [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 16], [8, 9, 11, 14, 15, 17, 18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27072, 0⟩⟩, [2, 12], [3, 13]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 147⟩, ⟨49, 0⟩], ⟨0, 49212⟩⟩, [4, 18], [5, 19]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨53, 0⟩, ⟨0, 15⟩], ⟨24144, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10128⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨15504, 0⟩⟩, [6, 7, 8, 9, 10, 11], [12, 13, 14, 15, 16, 17]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨51, 0⟩, ⟨0, 0⟩], ⟨34476, 0⟩⟩, [6, 7, 8, 9, 10, 11], [18, 19, 20, 21, 22, 23]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 51⟩, ⟨0, 17⟩], ⟨0, 49776⟩⟩, [8, 9], [10, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨15, 0⟩], ⟨67248, 0⟩⟩, [12, 13], [16, 17]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩], ⟨162096, 0⟩⟩, [14], [15]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 48⟩, ⟨0, 1⟩], ⟨0, 33360⟩⟩, [14, 15], [16, 17]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨0, 110⟩, ⟨94, 0⟩], ⟨105180, 0⟩⟩, [18, 19], [20, 21]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨0, 15⟩], ⟨24348, 0⟩⟩, [18, 19, 20], [21, 22, 23]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨3, 0⟩, ⟨153, 0⟩, ⟨0, 47⟩], ⟨61128, 0⟩⟩, [20, 21], [22, 23]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨50, 0⟩, ⟨1325, 0⟩, ⟨0, 375⟩], ⟨585444, 0⟩⟩, [22], [23]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [6, 0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [0, 0, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [7, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5], [8, 5, 5, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [5, 5, 9, 9, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [9, 12, 12, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [12, 12, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [5, 10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [10, 10, 10, 10, 10, 10, 11, 11, 11, 11, 11, 11], [6, 5, 5, 13, 13, 0, 0, 0, 0, 0, 0], [5, 5, 13, 13, 0, 0, 0, 0, 0, 0], [14, 15, 15, 0, 0, 0, 0, 0, 0], [15, 15, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [7, 16, 16, 17, 17], [16, 16, 17, 17], [17, 18, 18], [18, 18], [19], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0113 w150MassD5Chunk0113_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨3, by decide⟩],
    14134775254479527535715639345113331690963905786569111221565603725923319808⟩]

theorem w150D5Packet0165_fast : w150D5Packet0165.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0165_checked : w150D5Packet0165.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0165_fast

theorem w150D5Packet0165_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0165) 96745881600000000 204456960 = true := by decide +kernel

def w150D5Packet0166 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5660, 6036, 8088, 10872, 12544], 12⟩, [⟨![456, 456, 672, 900, 1116], 1⟩, ⟨![456, 558, 672, 900, 1014], 1⟩, ⟨![505, 505, 676, 900, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 554, 676, 900, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![507, 507, 672, 900, 1014], 1⟩, ⟨![456, 456, 676, 900, 1112], 1⟩, ⟨![456, 456, 676, 912, 1100], 1⟩, ⟨![456, 456, 672, 912, 1104], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 6, 3, 4], ![0, 1, 6, 7, 4], ![0, 1, 8, 2, 4], ![0, 1, 8, 7, 4], ![0, 9, 10, 3, 4], ![0, 9, 2, 3, 4], ![0, 9, 2, 5, 3], ![0, 11, 10, 3, 4], ![0, 11, 6, 3, 4], ![0, 11, 6, 7, 4]], [
      ⟨⟨![⟨0, 12⟩, ⟨0, 0⟩, ⟨147, 0⟩, ⟨0, 49⟩], ⟨49212, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [0, 1, 4, 6, 7, 8], [2, 3, 5, 9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 49⟩, ⟨2, 0⟩], ⟨0, 29304⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨29304, 0⟩⟩, [0, 1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨15, 0⟩], ⟨10332, 0⟩⟩, [0, 1, 2, 3, 4, 5], [9, 10, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [2, 10], [3, 11]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩], ⟨0, 10332⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 33228⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 43⟩], ⟨0, 38700⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [1, 1, 2, 2, 3, 3, 3, 4, 4, 4], [5, 6, 6, 3, 3, 3, 4, 4, 4], [6, 6, 3, 3, 3, 4, 4, 4], [1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 4, 4, 4], [7, 7, 1, 1, 1], [8, 1, 1, 1], [1, 1, 1], [9, 9], [5], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨15, by decide⟩],
    14134775254479527535715639345113244578677974026322464597666101193261187072⟩,
  ⟨⟨⟨![5750, 6306, 8088, 11310, 11746], 12⟩, [⟨![456, 456, 672, 1008, 1008], 1⟩, ⟨![456, 456, 672, 1002, 1014], 1⟩, ⟨![456, 456, 676, 998, 1014], 1⟩, ⟨![456, 542, 676, 912, 1014], 1⟩, ⟨![499, 499, 676, 912, 1014], 1⟩, ⟨![456, 546, 672, 912, 1014], 1⟩, ⟨![501, 501, 672, 912, 1014], 1⟩, ⟨![456, 456, 676, 1006, 1006], 1⟩, ⟨![456, 644, 676, 912, 912], 1⟩, ⟨![550, 550, 676, 912, 912], 1⟩, ⟨![456, 648, 672, 912, 912], 1⟩, ⟨![552, 552, 672, 912, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 6, 4], ![0, 1, 5, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 6, 4], ![0, 10, 5, 3, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 27072⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨7200, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨16, 0⟩, ⟨16, 0⟩, ⟨15, 0⟩], ⟨40464, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨43, 0⟩, ⟨0, 0⟩], ⟨27072, 0⟩⟩, [1, 6], [2, 7]⟩,
      ⟨⟨![⟨94, 0⟩, ⟨94, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨201312, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 1⟩], ⟨0, 17136⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨145, 0⟩, ⟨43, 0⟩, ⟨43, 0⟩, ⟨86, 0⟩], ⟨201312, 0⟩⟩, [4, 10], [5, 11]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨15, 0⟩, ⟨32, 0⟩, ⟨30, 0⟩], ⟨80928, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩, ⟨4, 0⟩], ⟨41472, 0⟩⟩, [6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨48, 0⟩, ⟨2, 0⟩], ⟨34272, 0⟩⟩, [8, 9], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [3, 7, 7, 8, 8], [7, 7, 8, 8], [8, 9, 9], [9, 9], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0114 w150MassD5Chunk0114_checked ⟨27, by decide⟩],
    14134775254479527535715633499106782367352232971829780356433525102193147904⟩]

theorem w150D5Packet0166_fast : w150D5Packet0166.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0166_checked : w150D5Packet0166.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0166_fast

theorem w150D5Packet0166_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0166) 96745881600000000 588793344 = true := by decide +kernel


end Goldbach.DS7.Finite
