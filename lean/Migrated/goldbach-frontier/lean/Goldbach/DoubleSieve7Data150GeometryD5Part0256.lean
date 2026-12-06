import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0256 : List (ChamberPacket 4) := [
  ⟨⟨⟨![5304, 5328, 5352, 5952, 6864], 8⟩, [⟨![660, 660, 660, 786, 834], 1⟩, ⟨![660, 660, 660, 720, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨13, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨31, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨32, by decide⟩],
    7067386784741410018818978715685802793590848456692673176853050505295822848⟩,
  ⟨⟨⟨![3312, 3324, 3336, 3516, 4512], 5⟩, [⟨![660, 660, 660, 720, 900], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨33, by decide⟩],
    7067386784741410018818978715685454344447121415706086681255040374647291904⟩,
  ⟨⟨⟨![3312, 3324, 3348, 3492, 4524], 5⟩, [⟨![660, 660, 672, 696, 912], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨34, by decide⟩],
    7067386784741410018818978715685454344447121415706162239118761890924199936⟩,
  ⟨⟨⟨![3312, 3336, 3348, 3468, 4536], 5⟩, [⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨35, by decide⟩],
    7067386784741410018818978715685454344447121415706162534265541170370183168⟩,
  ⟨⟨⟨![6674, 6690, 6704, 6828, 9104], 10⟩, [⟨![672, 672, 672, 676, 908], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨39, by decide⟩],
    7067386784741410018818978715685454344447121415706162552694270845570252800⟩]

theorem w150D5Packet0256_fast : w150D5Packet0256.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0256_checked : w150D5Packet0256.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0256_fast

theorem w150D5Packet0256_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0256) 96745881600000000 15924224 = true := by decide +kernel

def w150D5Packet0257 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7310, 7338, 7364, 7496, 10092], 11⟩, [⟨![660, 660, 660, 676, 944], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![660, 672, 672, 684, 912], 1⟩, ⟨![660, 660, 672, 696, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 660, 708, 912], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 4], ![0, 1, 6, 3, 4], ![0, 7, 2, 3, 4], ![0, 7, 2, 5, 4], ![0, 7, 8, 5, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [0, 3], [1, 4]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [3, 4], [5]⟩]⟩,
    [[0, 1, 2, 2, 2], [1, 2, 2, 2], [2, 2, 2], [0, 3], [3], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨45, by decide⟩],
    7067386784741410018818978715685280119875257895212869304895265780245987328⟩,
  ⟨⟨⟨![5304, 5328, 5352, 6348, 6468], 8⟩, [⟨![660, 660, 660, 810, 810], 1⟩, ⟨![660, 660, 660, 786, 834], 1⟩, ⟨![672, 672, 672, 786, 798], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩, ⟨![672, 672, 672, 792, 792], 1⟩, ⟨![660, 672, 672, 798, 798], 1⟩, ⟨![660, 660, 672, 804, 804], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨2130, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 2⟩, ⟨4, 0⟩, ⟨2, 0⟩], ⟨3600, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨49, by decide⟩],
    7067386784741410018818955331659605499144157197735349716324736010375135232⟩,
  ⟨⟨⟨![4686, 4698, 4716, 4728, 6372], 7⟩, [⟨![672, 672, 676, 676, 904], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![672, 672, 672, 676, 908], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 1, 3, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩], ⟨0, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨1344, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨52, by decide⟩],
    7067386784741406880268157790397467015445792329787601422573177603394371584⟩]

theorem w150D5Packet0257_fast : w150D5Packet0257.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0257_checked : w150D5Packet0257.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0257_fast

theorem w150D5Packet0257_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0257) 96745881600000000 4833280 = true := by decide +kernel

def w150D5Packet0258 : List (ChamberPacket 4) := [
  ⟨⟨⟨![7302, 7350, 7408, 7424, 10116], 11⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![668, 668, 676, 676, 912], 1⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![664, 672, 676, 676, 912], 1⟩, ⟨![660, 660, 676, 676, 928], 1⟩, ⟨![660, 672, 676, 676, 916], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 6, 2, 3, 4], ![0, 6, 2, 5, 3], ![0, 6, 7, 5, 3], ![0, 6, 7, 8, 3], ![0, 6, 8, 3, 4], ![0, 6, 8, 9, 4], ![0, 10, 1, 2, 4], ![0, 10, 6, 2, 4], ![0, 10, 6, 9, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1344, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0, 1], [2, 3, 4, 5, 6, 7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0, 1], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2028, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨1, 0⟩, ⟨0, 3⟩, ⟨6, 0⟩], ⟨708, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 5⟩, ⟨2, 0⟩], ⟨0, 3348⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩], ⟨0, 2028⟩⟩, [2, 3, 4, 5, 6, 7], [8, 9, 10]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 14100⟩⟩, [6], [7]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨1368, 0⟩⟩, [8], [9, 10]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 5⟩, ⟨5, 0⟩], ⟨0, 1320⟩⟩, [9], [10]⟩]⟩,
    [[0, 1, 1, 1, 1, 1, 1, 2, 2, 2], [1, 1, 1, 1, 1, 1, 2, 2, 2], [3, 4, 4, 5, 5, 6, 6, 6], [4, 4, 5, 5, 6, 6, 6], [7, 8, 8, 6, 6, 6], [8, 8, 6, 6, 6], [9, 6, 6, 6], [6, 6, 6], [10, 10], [11], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨63, by decide⟩],
    7067386784741406880268157790397292790873928809294308174774172538070106112⟩,
  ⟨⟨⟨![7968, 8016, 8088, 8892, 10236], 12⟩, [⟨![672, 672, 672, 786, 798], 1⟩, ⟨![672, 672, 672, 684, 900], 1⟩, ⟨![660, 672, 672, 696, 900], 1⟩, ⟨![660, 660, 676, 708, 896], 1⟩, ⟨![660, 672, 676, 696, 896], 1⟩, ⟨![660, 660, 672, 708, 900], 1⟩, ⟨![672, 672, 676, 684, 896], 1⟩, ⟨![660, 660, 676, 786, 818], 1⟩, ⟨![672, 672, 676, 786, 794], 1⟩, ⟨![660, 672, 676, 786, 806], 1⟩, ⟨![660, 672, 672, 786, 810], 1⟩, ⟨![660, 660, 672, 786, 822], 1⟩], [![0, 1, 2, 3, 4], ![0, 1, 2, 5, 3], ![0, 1, 3, 6, 4], ![0, 7, 3, 6, 4], ![0, 7, 8, 6, 4], ![0, 7, 8, 9, 4], ![0, 10, 2, 3, 4], ![0, 10, 2, 5, 3], ![0, 10, 7, 3, 4], ![0, 10, 7, 9, 4], ![0, 10, 11, 5, 3], ![0, 10, 11, 7, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [0, 6, 8, 9], [1, 7, 10, 11]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0, 1], [2]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨2, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨38532, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [0, 1, 2], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨51, 0⟩, ⟨2, 0⟩], ⟨47268, 0⟩⟩, [3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [3, 4, 5], [6, 7, 8, 9, 10, 11]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨1572, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨33156, 0⟩⟩, [6, 7], [8, 9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 13⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨0, 7164⟩⟩, [6, 7], [10, 11]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨15, 0⟩, ⟨45, 0⟩, ⟨2, 0⟩], ⟨41892, 0⟩⟩, [8], [9]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨39, 0⟩, ⟨2, 0⟩], ⟨27780, 0⟩⟩, [10], [11]⟩]⟩,
    [[0, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [1, 2, 2, 2, 3, 3, 3, 3, 3, 3], [2, 2, 2, 3, 3, 3, 3, 3, 3], [4, 4, 5, 5, 5, 5, 5, 5], [6, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5], [0, 7, 7, 8, 8], [7, 7, 8, 8], [9, 0, 0], [0, 0], [10], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0185 w150MassD5Chunk0185_checked ⟨8, by decide⟩],
    7067386784741406880268111022345420875696136852859465125675328273278566400⟩]

theorem w150D5Packet0258_fast : w150D5Packet0258.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0258_checked : w150D5Packet0258.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0258_fast

theorem w150D5Packet0258_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0258) 96745881600000000 15240192 = true := by decide +kernel


end Goldbach.DS7.Finite
