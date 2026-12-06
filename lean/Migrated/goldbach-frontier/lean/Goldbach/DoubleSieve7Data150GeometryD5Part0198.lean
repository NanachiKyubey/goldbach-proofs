import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part025
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0198 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2328, 3312, 3336, 3348, 5676], 5⟩, [⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨36, by decide⟩],
    14134775043854947337152309022813985503364960465931325738161479199261458432⟩,
  ⟨⟨⟨![2772, 3972, 3984, 4008, 6864], 6⟩, [⟨![456, 660, 660, 660, 1164], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 660, 1140], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![456, 660, 660, 672, 1152], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨38, by decide⟩],
    14134775043854947337152309022813985503364960465931326328456726608013688832⟩,
  ⟨⟨⟨![7440, 7968, 8016, 8088, 11688], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨47, 0⟩], ⟨35592, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 13⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨6, 0⟩, ⟨41, 0⟩, ⟨141, 0⟩], ⟨130296, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 41⟩, ⟨41, 0⟩, ⟨0, 0⟩], ⟨3960, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨41, 0⟩], ⟨30216, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 11⟩, ⟨2, 0⟩], ⟨0, 4728⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨6, 0⟩, ⟨0, 0⟩, ⟨41, 0⟩, ⟨123, 0⟩], ⟨114168, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨35, 0⟩], ⟨24840, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0145 w150MassD5Chunk0145_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨6, by decide⟩],
    14134775043854947337152215486709348772078576000629992058438319575257841664⟩]

theorem w150D5Packet0198_fast : w150D5Packet0198.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0198_checked : w150D5Packet0198.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0198_fast

theorem w150D5Packet0198_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0198) 96745881600000000 15261696 = true := by decide +kernel

def w150D5Packet0199 : List (ChamberPacket 4) := [
  ⟨⟨⟨![6348, 7968, 8016, 8088, 12780], 12⟩, [⟨![570, 672, 672, 672, 1014], 1⟩, ⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![590, 660, 660, 676, 1014], 1⟩, ⟨![566, 672, 672, 676, 1014], 1⟩, ⟨![578, 660, 672, 676, 1014], 1⟩, ⟨![582, 660, 672, 672, 1014], 1⟩, ⟨![594, 660, 660, 672, 1014], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨53, 0⟩], ⟨39444, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨19, 0⟩, ⟨53, 0⟩], ⟨50868, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 15⟩, ⟨19, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨0, 15⟩, ⟨2, 0⟩], ⟨0, 6252⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 2, 2, 7, 7], [2, 2, 7, 7], [4, 0, 0], [0, 0], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨18, by decide⟩],
    14134775043854947337152215486709261659792644240383345434538817042595708928⟩,
  ⟨⟨⟨![5676, 7968, 8016, 8088, 13452], 12⟩, [⟨![468, 672, 672, 672, 1116], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![488, 660, 660, 676, 1116], 1⟩, ⟨![464, 672, 672, 676, 1116], 1⟩, ⟨![476, 660, 672, 676, 1116], 1⟩, ⟨![480, 660, 672, 672, 1116], 1⟩, ⟨![492, 660, 660, 672, 1116], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 5, 6], ![0, 1, 3, 4, 5], ![0, 7, 1, 5, 6], ![0, 7, 8, 1, 6], ![0, 7, 8, 9, 6], ![0, 10, 3, 5, 6], ![0, 10, 3, 4, 5], ![0, 10, 7, 5, 6], ![0, 10, 7, 9, 6], ![0, 10, 11, 4, 5], ![0, 10, 11, 7, 5]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3156, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3828, 0⟩⟩, [0, 1, 2, 6, 7, 10], [3, 4, 5, 8, 9, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 3828⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨5, 0⟩, ⟨9, 0⟩], ⟨12828, 0⟩⟩, [3, 8], [4, 5, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨3, 0⟩], ⟨7452, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [6, 8, 9], [7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ⟨1140, 0⟩⟩, [6, 7], [10, 11]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2, 2, 2, 2], [1, 1, 1, 2, 2, 2, 2, 2, 2], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [7, 1, 1, 8, 8], [1, 1, 8, 8], [4, 7, 7], [7, 7], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨19, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨30, by decide⟩],
    14134775043854947337152215486709218103649678360260022122012605023961219072⟩]

theorem w150D5Packet0199_fast : w150D5Packet0199.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0199_checked : w150D5Packet0199.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0199_fast

theorem w150D5Packet0199_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0199) 96745881600000000 18579456 = true := by decide +kernel

def w150D5Packet0200 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4660, 6642, 6682, 6748, 11268], 10⟩, [⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 672, 672, 676, 1124], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![480, 660, 660, 676, 1124], 1⟩, ⟨![468, 660, 672, 676, 1124], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 3, 4, 5], ![0, 1, 3, 5, 6], ![0, 7, 3, 4, 5], ![0, 7, 3, 5, 6], ![0, 7, 8, 3, 6], ![0, 9, 8, 3, 6], ![0, 9, 1, 2, 3], ![0, 9, 1, 3, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 7⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 10320⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨0, 456⟩⟩, [0, 1, 2], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1, 3], [2, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 4⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 5388⟩⟩, [3, 4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨4020, 0⟩⟩, [3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨4932, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2484, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 1, 1, 1, 2, 2, 2], [3, 1, 1, 1, 2, 2, 2], [1, 1, 1, 2, 2, 2], [3, 4, 5, 5, 5], [4, 5, 5, 5], [5, 5, 5], [6, 6], [7], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨39, by decide⟩],
    14134775043854947337152215486709218103649678370163542436295647223120658432⟩,
  ⟨⟨⟨![4644, 6638, 6666, 6744, 11308], 10⟩, [⟨![480, 660, 660, 672, 1128], 1⟩, ⟨![456, 670, 670, 676, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩, ⟨![476, 660, 660, 676, 1128], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 4, 5], ![0, 1, 2, 6, 5], ![0, 1, 7, 6, 5], ![0, 8, 3, 9, 5], ![0, 8, 3, 4, 5], ![0, 8, 2, 4, 5], ![0, 8, 2, 6, 5], ![0, 8, 2, 3, 4]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨4512, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 3144⟩⟩, [0], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨20, 0⟩], ⟨18480, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨5, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨20, 0⟩], ⟨18480, 0⟩⟩, [1, 2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 4⟩], ⟨0, 3828⟩⟩, [1, 2, 3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨4488, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨4, 0⟩], ⟨3828, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3144, 0⟩⟩, [4, 5], [8]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨8, 0⟩], ⟨6996, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 684⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 0, 0, 1, 1, 1, 1, 1], [2, 3, 4, 4, 4, 4, 4], [3, 4, 4, 4, 4, 4], [4, 4, 4, 4, 4], [5, 6, 6, 7], [6, 6, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨48, by decide⟩],
    14134775043854947337152215486709196325578195430101880780320771589955125248⟩,
  ⟨⟨⟨![4600, 6628, 6688, 6744, 11340], 10⟩, [⟨![456, 660, 672, 676, 1136], 1⟩, ⟨![456, 660, 672, 672, 1140], 1⟩, ⟨![456, 672, 672, 672, 1128], 1⟩, ⟨![468, 660, 660, 672, 1140], 1⟩, ⟨![464, 660, 660, 676, 1140], 1⟩, ⟨![456, 668, 668, 676, 1132], 1⟩, ⟨![456, 660, 668, 676, 1140], 1⟩, ⟨![468, 660, 672, 672, 1128], 1⟩, ⟨![456, 668, 672, 676, 1128], 1⟩, ⟨![464, 660, 672, 676, 1128], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 5, 4], ![0, 1, 7, 2, 3], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4], ![0, 7, 8, 9, 4], ![0, 7, 8, 2, 5]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 3372⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5400, 0⟩⟩, [0, 1, 2], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [3], [4, 5, 6, 7, 8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨10776, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨9456, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4488, 0⟩⟩, [4, 5], [8]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨9, 0⟩], ⟨8796, 0⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2484⟩⟩, [6, 7], [8]⟩]⟩,
    [[0, 1, 2, 3, 3, 3, 3, 3], [1, 2, 3, 3, 3, 3, 3], [2, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4], [5, 6, 6, 7], [6, 6, 7], [8, 9], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0146 w150MassD5Chunk0146_checked ⟨57, by decide⟩],
    14134775043854947337152215486709196325578195430102031896048221219578707968⟩]

theorem w150D5Packet0200_fast : w150D5Packet0200.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0200_checked : w150D5Packet0200.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0200_fast

theorem w150D5Packet0200_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0200) 96745881600000000 1591296 = true := by decide +kernel


end Goldbach.DS7.Finite
