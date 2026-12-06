import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0026 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7842, 8542, 8892, 9440, 15684], 14⟩, [⟨![604, 604, 604, 672, 1116], 1⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![574, 574, 660, 676, 1116], 1⟩, ⟨![576, 576, 660, 672, 1116], 1⟩, ⟨![1808, 1808, 1808, 2028, 3348], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 3, 4], ![0, 7, 10, 9, 4], ![0, 11, 6, 5, 4], ![0, 11, 8, 5, 4], ![0, 11, 8, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨30240, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨45, 0⟩], ⟨30240, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨14, 0⟩, ⟨14, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27180, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 3, 4, 7], [5, 6, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨13, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨27180, 0⟩⟩, [3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨14, 0⟩], ⟨8804, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨41, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨111780, 0⟩⟩, [5, 10], [6, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 42⟩], ⟨0, 26412⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨43, 0⟩, ⟨43, 0⟩, ⟨49, 0⟩, ⟨45, 0⟩], ⟨111780, 0⟩⟩, [9], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [2, 2, 2, 2, 2, 2, 3, 3, 3], [0, 3, 3, 4, 4, 5, 5, 5], [3, 3, 4, 4, 5, 5, 5], [6, 7, 7, 5, 5, 5], [7, 7, 5, 5, 5], [3, 5, 5, 5], [5, 5, 5], [8, 8], [6], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨21, by decide⟩],
    14134775254479536951368324269226037306779966205716629025466271996617687040⟩,
  ⟨⟨⟨![6140, 6684, 6956, 7424, 12396], 11⟩, [⟨![1796, 1796, 1796, 2028, 3384], 3⟩, ⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![600, 600, 600, 676, 1124], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![570, 570, 660, 676, 1124], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 5, 3, 4], ![0, 7, 5, 6, 4], ![0, 7, 8, 6, 4]], [
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111240⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 46⟩, ⟨0, 46⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 80820⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 45⟩], ⟨0, 111240⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 47⟩, ⟨0, 43⟩, ⟨0, 0⟩], ⟨0, 80820⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 1, 1, 1], [1, 1, 1], [2, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨27, by decide⟩],
    14134775254479536951368324269226037306779966215620149339749314195777126400⟩,
  ⟨⟨⟨![3748, 5030, 5130, 5392, 9500], 8⟩, [⟨![456, 636, 636, 672, 1200], 1⟩, ⟨![456, 634, 634, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 6⟩], ⟨0, 2940⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 12⟩], ⟨0, 5880⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 13⟩], ⟨0, 8280⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨31, by decide⟩],
    14134775254479536951368324269226015528711089565192708629446612822777659392⟩]

theorem w150D5Packet0026_fast : w150D5Packet0026.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0026_checked : w150D5Packet0026.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0026_fast

theorem w150D5Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0026) 96745881600000000 95437824 = true := by decide +kernel

def w150D5Packet0027 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6194, 6998, 7720, 8088, 14200], 12⟩, [⟨![534, 534, 660, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![532, 532, 660, 676, 1200], 1⟩, ⟨![558, 558, 660, 676, 1148], 1⟩, ⟨![558, 558, 608, 676, 1200], 1⟩, ⟨![558, 558, 660, 672, 1152], 1⟩, ⟨![558, 558, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 5, 3, 4], ![0, 1, 5, 6, 4], ![0, 7, 2, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 5, 3, 4], ![0, 10, 5, 6, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 6, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [0, 3, 4, 5], [1, 2, 6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨35, 0⟩], ⟨25908, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨11, 0⟩, ⟨8, 0⟩, ⟨8, 0⟩], ⟨26676, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [1, 6, 8, 9], [2, 7, 10, 11]⟩,
      ⟨⟨![⟨60, 0⟩, ⟨34, 0⟩, ⟨26, 0⟩, ⟨47, 0⟩], ⟨98940, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨13, 0⟩, ⟨0, 13⟩, ⟨0, 21⟩, ⟨0, 0⟩], ⟨0, 13860⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨32904, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 7⟩, ⟨0, 7⟩], ⟨0, 9324⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨14112, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 0, 0, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [3, 6, 6, 7, 7], [6, 6, 7, 7], [5, 3, 3], [3, 3], [8], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0016 w150MassD5Chunk0016_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨10, by decide⟩],
    14134775254479536951368324269226015528711079423987906213316153440399785984⟩,
  ⟨⟨⟨![5732, 7460, 7720, 8088, 14200], 12⟩, [⟨![456, 612, 660, 672, 1200], 1⟩, ⟨![468, 600, 660, 672, 1200], 1⟩, ⟨![468, 648, 660, 672, 1152], 1⟩, ⟨![464, 652, 660, 676, 1148], 1⟩, ⟨![516, 600, 608, 676, 1200], 1⟩, ⟨![516, 600, 612, 672, 1200], 1⟩, ⟨![464, 600, 660, 676, 1200], 1⟩, ⟨![456, 608, 660, 676, 1200], 1⟩, ⟨![456, 660, 660, 676, 1148], 1⟩, ⟨![508, 608, 608, 676, 1200], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩, ⟨![504, 612, 612, 672, 1200], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 6, 3, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 4], ![0, 10, 8, 3, 4], ![0, 10, 8, 9, 4], ![0, 10, 11, 5, 4], ![0, 10, 11, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 9396⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨12, 0⟩], ⟨6996, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨228, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 4⟩, ⟨0, 4⟩], ⟨0, 6084⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 11⟩, ⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩], ⟨0, 11028⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩], ⟨0, 6996⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 0⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 15828⟩⟩, [4, 8], [5, 9]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨0, 5⟩], ⟨0, 8484⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [6, 0, 0], [0, 0], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨22, by decide⟩],
    14134775254479536951368324269226015528711079423987906803611400849152016384⟩]

theorem w150D5Packet0027_fast : w150D5Packet0027.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0027_checked : w150D5Packet0027.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0027_fast

theorem w150D5Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0027) 96745881600000000 221801472 = true := by decide +kernel

def w150D5Packet0028 : List (ChamberPacket 4) := [
  ⟨⟨⟨![11026, 11926, 12376, 13488, 23184], 20⟩, [⟨![600, 600, 600, 672, 1128], 1⟩, ⟨![576, 576, 576, 672, 1200], 1⟩, ⟨![528, 600, 600, 672, 1200], 1⟩, ⟨![564, 564, 600, 672, 1200], 1⟩, ⟨![562, 562, 600, 676, 1200], 1⟩, ⟨![524, 600, 600, 676, 1200], 1⟩, ⟨![1724, 1724, 1724, 2028, 3600], 3⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![564, 564, 660, 672, 1140], 1⟩, ⟨![562, 562, 660, 676, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![568, 568, 660, 676, 1128], 1⟩, ⟨![570, 570, 660, 672, 1128], 1⟩, ⟨![1796, 1796, 1796, 2028, 3384], 3⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 3, 4], ![0, 7, 8, 9, 4], ![0, 7, 10, 5, 4], ![0, 7, 10, 9, 4], ![0, 11, 7, 8, 9], ![0, 11, 7, 10, 9], ![0, 11, 12, 10, 9], ![0, 11, 12, 13, 9], ![0, 11, 14, 8, 9], ![0, 11, 14, 13, 9], ![0, 15, 6, 5, 4], ![0, 15, 10, 5, 4], ![0, 15, 10, 9, 4], ![0, 15, 12, 10, 9], ![0, 15, 12, 13, 9]], [
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨600, 0⟩⟩, [0, 1, 2], [3, 4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨11, 0⟩, ⟨5, 0⟩], ⟨15960, 0⟩⟩, [0, 1, 2], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨19, 0⟩], ⟨14568, 0⟩⟩, [0, 1, 2], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨0, 5⟩, ⟨16, 0⟩, ⟨0, 0⟩], ⟨9600, 0⟩⟩, [3, 4], [5, 6]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨95, 0⟩], ⟨73440, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨5, 0⟩], ⟨12960, 0⟩⟩, [3, 4, 5, 6, 7, 8], [9, 10, 11, 12, 13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨19, 0⟩], ⟨13968, 0⟩⟩, [3, 4, 5, 6, 7, 8], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨11, 0⟩, ⟨0, 0⟩, ⟨152, 0⟩], ⟨111744, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨95, 0⟩, ⟨0, 85⟩, ⟨294, 0⟩, ⟨95, 0⟩], ⟨246240, 0⟩⟩, [7], [8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 2⟩, ⟨49, 0⟩], ⟨32928, 0⟩⟩, [9], [10]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [9, 10, 13], [11, 12, 14]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨14, 0⟩, ⟨18, 0⟩, ⟨15, 0⟩], ⟨38880, 0⟩⟩, [9, 10], [13, 14]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨15, 0⟩], ⟨9480, 0⟩⟩, [9, 10, 11, 12, 13, 14], [15, 16, 17, 18, 19]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨43, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨121128, 0⟩⟩, [11, 18], [12, 19]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩, ⟨0, 45⟩], ⟨0, 28440⟩⟩, [11, 12], [13, 14]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨55, 0⟩, ⟨19, 0⟩], ⟨46968, 0⟩⟩, [15], [16, 17]⟩,
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨50, 0⟩, ⟨32, 0⟩], ⟨79104, 0⟩⟩, [15], [18, 19]⟩,
      ⟨⟨![⟨874, 0⟩, ⟨0, 776⟩, ⟨2695, 0⟩, ⟨931, 0⟩], ⟨2301432, 0⟩⟩, [16], [17]⟩,
      ⟨⟨![⟨46, 0⟩, ⟨46, 0⟩, ⟨55, 0⟩, ⟨49, 0⟩], ⟨121128, 0⟩⟩, [16, 17], [18, 19]⟩]⟩,
    [[0, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4], [0, 5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [5, 5, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [6, 9, 9, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [9, 9, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [10, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8], [11, 12, 12, 13, 13, 14, 14, 14, 14, 14], [12, 12, 13, 13, 14, 14, 14, 14, 14], [15, 16, 16, 14, 14, 14, 14, 14], [16, 16, 14, 14, 14, 14, 14], [12, 14, 14, 14, 14, 14], [14, 14, 14, 14, 14], [17, 17, 18, 18], [19, 20, 20], [20, 20], [15], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0017 w150MassD5Chunk0017_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0018 w150MassD5Chunk0018_checked ⟨3, by decide⟩],
    14134775254479536951368324269226015528708483275558487683774438562611593216⟩]

theorem w150D5Packet0028_fast : w150D5Packet0028.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0028_checked : w150D5Packet0028.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0028_fast

theorem w150D5Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0028) 96745881600000000 302155776 = true := by decide +kernel


end Goldbach.DS7.Finite
