import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0003 : List (ChamberPacket 3) := [
  ⟨⟨⟨![1892, 1994, 2198, 8316], 4⟩, [⟨![456, 456, 456, 2232], 1⟩, ⟨![456, 456, 660, 2028], 1⟩, ⟨![456, 558, 558, 2028], 1⟩, ⟨![524, 524, 524, 2028], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨55, by decide⟩],
    22835961041601095724070565924365834083033415680⟩,
  ⟨⟨⟨![5220, 5250, 5328, 13002], 8⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![660, 660, 672, 1608], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 7⟩], ⟨0, 9900⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 7⟩], ⟨0, 9900⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨56, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨58, by decide⟩],
    22835961041601085582865764172245399487043862528⟩,
  ⟨⟨⟨![6324, 6498, 6660, 16518], 10⟩, [⟨![651, 660, 660, 1629], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![1311, 1311, 1320, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨13, 0⟩], ⟨11220, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20424, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨22, 0⟩, ⟨0, 16⟩, ⟨3, 0⟩], ⟨5742, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨28, 0⟩, ⟨180, 0⟩, ⟨161, 0⟩], ⟨243288, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 3⟩], ⟨0, 2016⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨64, by decide⟩],
    22835961041601085582865764135351911339624759296⟩,
  ⟨⟨⟨![5868, 6270, 6660, 17202], 10⟩, [⟨![594, 660, 660, 1686], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![627, 627, 660, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨8, 0⟩, ⟨45, 0⟩], ⟨34980, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20196, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨41, 0⟩, ⟨3, 0⟩, ⟨22, 0⟩], ⟨40854, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨128, 0⟩, ⟨299, 0⟩], ⟨312708, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨0, 11⟩], ⟨0, 7392⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨70, by decide⟩],
    22835961041601085582865764116905167265915207680⟩,
  ⟨⟨⟨![5598, 6180, 6660, 17562], 10⟩, [⟨![537, 660, 660, 1743], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![1185, 1185, 1344, 3486], 2⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![1197, 1197, 1320, 3486], 2⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨7, 0⟩], ⟨5280, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14688, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨52, 0⟩, ⟨30, 0⟩, ⟨41, 0⟩], ⟨74784, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨180, 0⟩, ⟨268, 0⟩, ⟨675, 0⟩], ⟨719040, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨0, 41⟩], ⟨0, 27552⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨74, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨76, by decide⟩],
    22835961041601085582865764107681795229060431872⟩,
  ⟨⟨⟨![4236, 4932, 5328, 14304], 8⟩, [⟨![504, 660, 660, 1776], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![576, 576, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![582, 582, 660, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨8, 0⟩], ⟨5940, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨15, 0⟩, ⟨11, 0⟩, ⟨13, 0⟩], ⟨23400, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨9, 0⟩, ⟨21, 0⟩], ⟨23328, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 13⟩], ⟨0, 8736⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨82, by decide⟩],
    22835961041601085582865764103070109210633043968⟩,
  ⟨⟨⟨![3036, 3636, 4008, 10920], 6⟩, [⟨![456, 648, 672, 1824], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 660, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨15, 0⟩, ⟨17, 0⟩, ⟨0, 0⟩], ⟨17856, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 12336⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨85, by decide⟩],
    22835961041601085582865764100764406939411021824⟩]

theorem w150D4Packet0003_checked : w150D4Packet0003.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0003_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0003) 1679616000000 12486528 = true := by decide +kernel

def w150D4Packet0004 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4110, 4890, 5328, 14472], 8⟩, [⟨![480, 660, 660, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 660, 1824], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![558, 558, 672, 1812], 1⟩, ⟨![564, 564, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![570, 570, 660, 1800], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 1, 4], ![0, 5, 6, 1], ![0, 7, 3, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨34, 0⟩], ⟨39180, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨2460, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨13, 0⟩, ⟨0, 0⟩], ⟨16740, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨16, 0⟩], ⟨20340, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 15⟩], ⟨0, 10080⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨86, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨91, by decide⟩],
    22835961041601085582865764100764266201922666496⟩,
  ⟨⟨⟨![5088, 5814, 6660, 18438], 10⟩, [⟨![456, 660, 660, 1824], 1⟩, ⟨![456, 627, 660, 1857], 1⟩, ⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![456, 615, 672, 1857], 1⟩, ⟨![558, 558, 660, 1824], 1⟩, ⟨![552, 552, 672, 1824], 1⟩, ⟨![456, 648, 672, 1824], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨53, 0⟩], ⟨31332, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨79, 0⟩, ⟨57, 0⟩, ⟨68, 0⟩], ⟨118524, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14364, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 15⟩], ⟨0, 14364⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨11424, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 75⟩, ⟨0, 53⟩, ⟨0, 53⟩], ⟨0, 104160⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨92, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨97, by decide⟩],
    22835961041601085582865764099611485434804174848⟩,
  ⟨⟨⟨![4998, 5544, 6660, 18798], 10⟩, [⟨![456, 627, 660, 1857], 1⟩, ⟨![456, 570, 660, 1914], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![456, 558, 672, 1914], 1⟩, ⟨![1083, 1083, 1320, 3714], 2⟩, ⟨![1071, 1071, 1344, 3714], 2⟩, ⟨![456, 615, 672, 1857], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨17, 0⟩], ⟨9396, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨5058, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨19512, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 19512⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨57, 0⟩], ⟨38304, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 36⟩, ⟨0, 17⟩, ⟨0, 17⟩], ⟨0, 38295⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨103, by decide⟩],
    22835961041601085582865764099035024682500751360⟩,
  ⟨⟨⟨![4770, 5088, 6660, 19482], 10⟩, [⟨![456, 570, 660, 1914], 1⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![513, 513, 660, 1914], 1⟩, ⟨![507, 507, 672, 1914], 1⟩, ⟨![456, 558, 672, 1914], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩], ⟨3258, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨19284, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 19284⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨19, 0⟩], ⟨12768, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 42618⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨109, by decide⟩],
    22835961041601085582865764098746794306349039616⟩,
  ⟨⟨⟨![3750, 3852, 5328, 15870], 8⟩, [⟨![456, 456, 660, 2028], 1⟩, ⟨![456, 456, 672, 2016], 1⟩, ⟨![456, 501, 672, 1971], 1⟩, ⟨![957, 957, 1344, 3942], 2⟩, ⟨![456, 513, 660, 1971], 1⟩, ⟨![969, 969, 1320, 3942], 2⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 6252⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨6252, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨112, by decide⟩],
    22835961041601085582865764098602679118273183744⟩,
  ⟨⟨⟨![5188, 5234, 5392, 12986], 8⟩, [⟨![660, 660, 672, 1608], 1⟩, ⟨![660, 660, 676, 1604], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 25⟩], ⟨0, 22080⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 4⟩, ⟨25, 0⟩], ⟨16800, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨114, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨115, by decide⟩],
    22835961041601080512263363259327793500231041024⟩,
  ⟨⟨⟨![6268, 6474, 6740, 16518], 10⟩, [⟨![1299, 1299, 1344, 3258], 2⟩, ⟨![621, 621, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![619, 619, 676, 1686], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![1295, 1295, 1352, 3258], 2⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 2⟩, ⟨41, 0⟩], ⟨27552, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨7, 0⟩, ⟨45, 0⟩, ⟨7, 0⟩], ⟨38478, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 61⟩], ⟨0, 46188⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 8⟩, ⟨21, 0⟩], ⟨8916, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 25⟩, ⟨0, 139⟩, ⟨0, 82⟩], ⟨0, 161622⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0001 w150MassD4Chunk0001_checked ⟨121, by decide⟩],
    22835961041601080512263363222434305352811937792⟩]

theorem w150D4Packet0004_checked : w150D4Packet0004.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0004_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0004) 1679616000000 5222640 = true := by decide +kernel


end Goldbach.DS7.Finite
