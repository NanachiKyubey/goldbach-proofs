import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0017 : List (ChamberPacket 3) := [
  ⟨⟨⟨![6088, 6660, 7252, 16000], 10⟩, [⟨![660, 660, 676, 1604], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 7, 6], ![0, 8, 4, 3], ![0, 8, 6, 3], ![0, 9, 7, 6], ![0, 9, 8, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3, 4], [1, 5, 6]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨37, 0⟩, ⟨12, 0⟩], ⟨40452, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨27, 0⟩], ⟨47292, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1996, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨147, 0⟩], ⟨171972, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1336, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨0, 5⟩, ⟨3, 0⟩], ⟨708, 0⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩], ⟨13344, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1265, 0⟩, ⟨156, 0⟩], ⟨1085556, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨39, 0⟩], ⟨98964, 0⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 0, 0, 6, 6], [7, 0, 0, 6, 6], [0, 0, 6, 6], [8, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨121, by decide⟩],
    22835960701318711056023699339494383075056418816⟩,
  ⟨⟨⟨![4364, 5328, 5848, 13260], 8⟩, [⟨![635, 660, 676, 1629], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨6, 0⟩], ⟨0, 32244⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨20424, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨110, 0⟩, ⟨167, 0⟩], ⟨255342, 0⟩⟩, [0, 1, 2], [3, 4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [2, 0, 0], [0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨5, by decide⟩],
    22835960701318711056023699302600894927637315584⟩,
  ⟨⟨⟨![4466, 5988, 6532, 15414], 9⟩, [⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 741, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 4, 3], ![0, 7, 6, 3], ![0, 5, 7, 6], ![0, 5, 7, 8]], [
      ⟨⟨![⟨12, 0⟩, ⟨0, 53⟩, ⟨0, 0⟩], ⟨0, 29508⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨17508, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨13, 0⟩], ⟨34770, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1902, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨110, 0⟩, ⟨0, 0⟩, ⟨53, 0⟩], ⟨91818, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 55⟩, ⟨0, 6⟩], ⟨0, 41016⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1242, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨220, 0⟩, ⟨1265, 0⟩, ⟨244, 0⟩], ⟨1127004, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨55, 0⟩, ⟨61, 0⟩], ⟨109326, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨0, 0⟩, ⟨61, 0⟩], ⟨73026, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨13, by decide⟩],
    22835960701318711056023699284154150853927763968⟩,
  ⟨⟨⟨![3818, 5328, 5578, 14076], 8⟩, [⟨![456, 660, 741, 1743], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![456, 672, 729, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 3⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨1932, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨65, 0⟩, ⟨65, 0⟩, ⟨32, 0⟩], ⟨96252, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨14688, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 15⟩, ⟨0, 4⟩], ⟨0, 14688⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨65, 0⟩, ⟨12, 0⟩], ⟨51792, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 20⟩, ⟨0, 20⟩], ⟨0, 52188⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨15, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨19, by decide⟩],
    22835960701318711056023699274930778817072988160⟩,
  ⟨⟨⟨![3708, 5324, 5468, 14300], 8⟩, [⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 660, 708, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![456, 672, 696, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨12876, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 3⟩], ⟨0, 7404⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨24, by decide⟩],
    22835960701318711056023699270319092798645600256⟩,
  ⟨⟨⟨![1832, 2648, 2712, 7208], 4⟩, [⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![456, 660, 684, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨25, by decide⟩],
    22835960701318711056023699268013249789935222784⟩]

theorem w150D4Packet0017_checked : w150D4Packet0017.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0017_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0017) 1679616000000 8167392 = true := by decide +kernel

def w150D4Packet0018 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4716, 5328, 6744, 12012], 8⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 900, 1380], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3], ![0, 5, 6, 1], ![0, 7, 1, 4], ![0, 7, 6, 1]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨2, 0⟩], ⟨0, 10968⟩⟩, [0, 2, 3], [1, 4, 5]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨15, 0⟩, ⟨2, 0⟩], ⟨12792, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨32, 0⟩], ⟨50232, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨34, 0⟩], ⟨39264, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨11880, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 0, 0], [0, 0], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨31, by decide⟩],
    22835960701318709788373099185051957872990093312⟩,
  ⟨⟨⟨![4482, 5988, 7542, 14388], 9⟩, [⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 4, 3], ![0, 7, 6, 3], ![0, 5, 7, 6], ![0, 5, 7, 8]], [
      ⟨⟨![⟨4, 0⟩, ⟨0, 19⟩, ⟨0, 0⟩], ⟨0, 10716⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨19, 0⟩, ⟨4, 0⟩], ⟨17964, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨23, 0⟩], ⟨63108, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2016, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 19⟩, ⟨0, 2⟩], ⟨0, 14340⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨1356, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨76, 0⟩, ⟨437, 0⟩, ⟨84, 0⟩], ⟨398676, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨40104, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 0⟩, ⟨21, 0⟩], ⟨27564, 0⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨39, by decide⟩],
    22835960701318709788373099111264981578353213440⟩,
  ⟨⟨⟨![3330, 4656, 5640, 11574], 7⟩, [⟨![456, 660, 855, 1629], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![513, 672, 786, 1629], 1⟩, ⟨![456, 672, 843, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨29088, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨20424, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨23, 0⟩, ⟨4, 0⟩], ⟨18600, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨43, by decide⟩],
    22835960701318709788373099074371493430934110208⟩,
  ⟨⟨⟨![1836, 2652, 3156, 6756], 4⟩, [⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 672, 786, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨44, by decide⟩],
    22835960701318709788373099055924749357224558592⟩,
  ⟨⟨⟨![2628, 2676, 3636, 5460], 4⟩, [⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![648, 672, 912, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨45, by decide⟩],
    22835960701318709154547799218511209697136082944⟩,
  ⟨⟨⟨![3336, 4008, 5448, 8808], 6⟩, [⟨![456, 672, 912, 1560], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![648, 672, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 1, 2]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15960⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27384, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨48, by decide⟩],
    22835960701318709154547799070937257107459670016⟩,
  ⟨⟨⟨![3360, 3984, 5424, 8832], 6⟩, [⟨![660, 660, 900, 1380], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨27180, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 15960⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨51, by decide⟩],
    22835960701318709154547799070937257124638490624⟩,
  ⟨⟨⟨![1836, 2652, 3612, 6300], 4⟩, [⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 672, 900, 1572], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨52, by decide⟩],
    22835960701318709154547798997150280830001610752⟩,
  ⟨⟨⟨![3780, 3996, 5904, 7920], 6⟩, [⟨![660, 660, 1014, 1266], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![564, 672, 1014, 1350], 1⟩, ⟨![660, 660, 930, 1350], 1⟩, ⟨![576, 660, 1014, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 1⟩], ⟨0, 6954⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 8⟩, ⟨0, 0⟩], ⟨0, 5940⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨53, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0006 w150MassD4Chunk0006_checked ⟨55, by decide⟩],
    22835960701318708837635149456601764227435266048⟩]

theorem w150D4Packet0018_checked : w150D4Packet0018.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0018_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0018) 1679616000000 12856320 = true := by decide +kernel


end Goldbach.DS7.Finite
