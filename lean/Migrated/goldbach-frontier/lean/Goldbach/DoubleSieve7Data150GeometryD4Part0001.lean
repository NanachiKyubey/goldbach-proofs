import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0001 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3279, 3288, 3297, 8136], 5⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![657, 657, 657, 1629], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨0, by decide⟩],
    22835961041601095724070565998080611460669505536⟩,
  ⟨⟨⟨![4478, 4553, 4595, 11574], 7⟩, [⟨![657, 657, 657, 1629], 1⟩, ⟨![638, 638, 638, 1686], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨20, 0⟩], ⟨14454, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 8⟩, ⟨30, 0⟩], ⟨21681, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨3, by decide⟩],
    22835961041601095724070565961187123313250402304⟩,
  ⟨⟨⟨![4212, 4401, 4557, 12030], 7⟩, [⟨![638, 638, 638, 1686], 1⟩, ⟨![619, 619, 619, 1743], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨22, 0⟩, ⟨22, 0⟩, ⟨79, 0⟩], ⟨78474, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨79, 0⟩], ⟨78474, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨6, by decide⟩],
    22835961041601095724070565942740379239540850688⟩,
  ⟨⟨⟨![4047, 4326, 4527, 12300], 7⟩, [⟨![619, 619, 619, 1743], 1⟩, ⟨![608, 608, 608, 1776], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨41, 0⟩, ⟨41, 0⟩, ⟨74, 0⟩], ⟨96564, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨26, 0⟩, ⟨15, 0⟩, ⟨37, 0⟩], ⟨48282, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨9, by decide⟩],
    22835961041601095724070565933517007202686074880⟩,
  ⟨⟨⟨![3344, 3680, 3848, 10728], 6⟩, [⟨![608, 608, 608, 1776], 1⟩, ⟨![600, 600, 600, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨13, 0⟩, ⟨13, 0⟩, ⟨19, 0⟩], ⟨27360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨19, 0⟩], ⟨27360, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨12, by decide⟩],
    22835961041601095724070565928905321184258686976⟩,
  ⟨⟨⟨![3256, 3640, 3832, 10872], 6⟩, [⟨![600, 600, 600, 1800], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![592, 592, 592, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨5, 0⟩, ⟨5, 0⟩, ⟨7, 0⟩], ⟨10200, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨21, 0⟩], ⟨30600, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨15, by decide⟩],
    22835961041601095724070565926599478175548309504⟩,
  ⟨⟨⟨![2313, 3201, 3234, 9252], 5⟩, [⟨![912, 1287, 1287, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![489, 627, 627, 1857], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨16, by decide⟩],
    22835961041601095724070565925446697958185631744⟩,
  ⟨⟨⟨![3600, 4113, 4554, 12933], 7⟩, [⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨22, 0⟩], ⟨88164, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 11⟩, ⟨0, 46⟩], ⟨0, 30360⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨19, by decide⟩],
    22835961041601095724070565925446697408429817856⟩,
  ⟨⟨⟨![3234, 3576, 3747, 11043], 6⟩, [⟨![592, 592, 592, 1824], 1⟩, ⟨![581, 581, 581, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 627, 1857], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨35, 0⟩, ⟨35, 0⟩, ⟨68, 0⟩], ⟨81696, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 23⟩, ⟨0, 12⟩, ⟨0, 34⟩], ⟨0, 40848⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨22, by decide⟩],
    22835961041601095724070565925446556670941462528⟩,
  ⟨⟨⟨![3315, 4296, 4419, 13170], 7⟩, [⟨![912, 1287, 1287, 3714], 2⟩, ⟨![456, 615, 615, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨49, 0⟩, ⟨11, 0⟩, ⟨49, 0⟩], ⟨60954, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨30, 0⟩, ⟨30, 0⟩], ⟨60954, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨25, by decide⟩],
    22835961041601095724070565924870237205882208256⟩]

theorem w150D4Packet0001_checked : w150D4Packet0001.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0001_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0001) 1679616000000 15283431 = true := by decide +kernel

def w150D4Packet0002 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4659, 5106, 5694, 16941], 9⟩, [⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨0, 30⟩, ⟨0, 30⟩, ⟨0, 11⟩], ⟨0, 39750⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2826⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨22, 0⟩], ⟨88164, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨15, 0⟩, ⟨4, 0⟩], ⟨2640, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨30, 0⟩, ⟨30, 0⟩, ⟨11, 0⟩], ⟨39750, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨11, 0⟩, ⟨0, 27⟩, ⟨0, 8⟩], ⟨0, 13944⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨28, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨29, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨30, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨31, by decide⟩],
    22835961041601095724070565924870236656126394368⟩,
  ⟨⟨⟨![3294, 3456, 3537, 11313], 6⟩, [⟨![581, 581, 581, 1857], 1⟩, ⟨![562, 562, 562, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![489, 627, 627, 1857], 1⟩, ⟨![558, 558, 627, 1857], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 11⟩, ⟨0, 11⟩, ⟨46, 0⟩], ⟨13944, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨15, 0⟩, ⟨0, 23⟩], ⟨0, 6972⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨32, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨34, by decide⟩],
    22835961041601095724070565924870095918638039040⟩,
  ⟨⟨⟨![4410, 5070, 5397, 17523], 9⟩, [⟨![456, 615, 615, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩, ⟨![912, 1173, 1173, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2], ![0, 6, 1, 2], ![0, 6, 7, 1], ![0, 6, 5, 2]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2142⟩⟩, [0, 3], [1, 2, 5]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨15, 0⟩, ⟨53, 0⟩], ⟨59148, 0⟩⟩, [0], [3, 4, 5]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 19⟩, ⟨19, 0⟩], ⟨0, 13680⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨45639, 0⟩⟩, [1, 2], [3, 4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨17, 0⟩, ⟨17, 0⟩], ⟨29574, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 68⟩, ⟨0, 49⟩, ⟨0, 49⟩], ⟨0, 91278⟩⟩, [4], [5]⟩]⟩,
    [[0, 0, 1, 1, 1], [2, 3, 3, 3], [3, 3, 3], [4, 0], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨38, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨40, by decide⟩],
    22835961041601095724070565924582006829730496512⟩,
  ⟨⟨⟨![2127, 2172, 2262, 7839], 4⟩, [⟨![543, 543, 543, 1971], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨41, by decide⟩],
    22835961041601095724070565924582006864090234880⟩,
  ⟨⟨⟨![4569, 4764, 5601, 17466], 9⟩, [⟨![513, 513, 660, 1914], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩, ⟨![558, 558, 570, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 5], ![0, 1, 3, 5], ![0, 6, 4, 5], ![0, 7, 2, 3]], [
      ⟨⟨![⟨0, 49⟩, ⟨0, 49⟩, ⟨0, 30⟩], ⟨0, 70074⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 17⟩, ⟨0, 15⟩], ⟨0, 27342⟩⟩, [0], [2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 513⟩⟩, [0, 1, 2], [3]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨19, 0⟩, ⟨30, 0⟩], ⟨54684, 0⟩⟩, [0, 1, 2], [4]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1026, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨49, 0⟩, ⟨49, 0⟩, ⟨30, 0⟩], ⟨70074, 0⟩⟩, [3], [4]⟩]⟩,
    [[0, 1, 2, 3], [4, 2, 3], [2, 3], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨44, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨46, by decide⟩],
    22835961041601095724070565924582006279974682624⟩,
  ⟨⟨⟨![2224, 2248, 2260, 7668], 4⟩, [⟨![562, 562, 562, 1914], 1⟩, ⟨![546, 570, 570, 1914], 1⟩, ⟨![558, 558, 570, 1914], 1⟩, ⟨![558, 558, 558, 1926], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨47, by decide⟩],
    22835961041601095724070565924581865542486327296⟩,
  ⟨⟨⟨![3306, 3771, 4212, 13911], 7⟩, [⟨![912, 1173, 1173, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![513, 558, 558, 1971], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 38⟩, ⟨0, 49⟩, ⟨0, 87⟩], ⟨0, 97092⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 30⟩, ⟨0, 19⟩, ⟨19, 0⟩], ⟨0, 13680⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨50, by decide⟩],
    22835961041601095724070565924437891641654640640⟩,
  ⟨⟨⟨![3005, 3152, 3446, 11997], 6⟩, [⟨![543, 543, 543, 1971], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩, ⟨![513, 558, 558, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![524, 524, 524, 2028], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨0, 15⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 55386⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 10⟩, ⟨0, 29⟩, ⟨0, 29⟩], ⟨0, 36924⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨53, by decide⟩],
    22835961041601095724070565924437891676014379008⟩,
  ⟨⟨⟨![2394, 2451, 3243, 9912], 5⟩, [⟨![969, 969, 1320, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![513, 513, 603, 1971], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨54, by decide⟩],
    22835961041601095724070565924437891091898826752⟩]

theorem w150D4Packet0002_checked : w150D4Packet0002.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0002_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0002) 1679616000000 27164889 = true := by decide +kernel


end Goldbach.DS7.Finite
