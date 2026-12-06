import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0015 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3126, 3738, 7284, 7452], 6⟩, [⟨![540, 660, 1200, 1200], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩, ⟨![456, 660, 1242, 1242], 1⟩, ⟨![456, 660, 1200, 1284], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 5⟩, ⟨2, 0⟩, ⟨7, 0⟩], ⟨7020, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨2, 0⟩, ⟨0, 10⟩], ⟨0, 13380⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨52, by decide⟩],
    22835961041601075461468003491485096878732804096⟩,
  ⟨⟨⟨![2232, 2316, 4842, 5010], 4⟩, [⟨![558, 558, 1200, 1284], 1⟩, ⟨![600, 600, 1200, 1200], 1⟩, ⟨![558, 558, 1242, 1242], 1⟩, ⟨![516, 600, 1200, 1284], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨53, by decide⟩],
    22835961041601075461468003491485096887320641536⟩,
  ⟨⟨⟨![2865, 3123, 7458, 8154], 6⟩, [⟨![456, 456, 1338, 1350], 1⟩, ⟨![456, 456, 1320, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩, ⟨![525, 525, 1200, 1350], 1⟩, ⟨![456, 594, 1200, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨23, 0⟩, ⟨23, 0⟩, ⟨20, 0⟩], ⟨47736, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨23, 0⟩, ⟨20, 0⟩], ⟨45000, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨56, by decide⟩],
    22835961041601075461468003196337332445456171008⟩,
  ⟨⟨⟨![1884, 2004, 4920, 5592], 4⟩, [⟨![456, 456, 1200, 1488], 1⟩, ⟨![456, 456, 1320, 1368], 1⟩, ⟨![516, 516, 1200, 1368], 1⟩, ⟨![456, 576, 1200, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨57, by decide⟩],
    22835961041601075461468003048763379855779758080⟩,
  ⟨⟨⟨![3897, 3984, 4008, 9711], 6⟩, [⟨![660, 660, 660, 1620], 1⟩, ⟨![651, 660, 660, 1629], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![660, 672, 672, 1596], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨7, 0⟩], ⟨9900, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨7, 0⟩], ⟨2640, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨60, by decide⟩],
    22835960701318718661927300708870792055275651072⟩,
  ⟨⟨⟨![3663, 3984, 4008, 9945], 6⟩, [⟨![651, 660, 660, 1629], 1⟩, ⟨![594, 660, 660, 1686], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20424, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨23, 0⟩], ⟨7884, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨62, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨63, by decide⟩],
    22835960701318718661927300671977303907856547840⟩,
  ⟨⟨⟨![3321, 3984, 4008, 10287], 6⟩, [⟨![594, 660, 660, 1686], 1⟩, ⟨![537, 660, 660, 1743], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨20196, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨23, 0⟩], ⟨7656, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨66, by decide⟩],
    22835960701318718661927300653530559834146996224⟩,
  ⟨⟨⟨![3051, 3984, 4008, 10557], 6⟩, [⟨![537, 660, 660, 1743], 1⟩, ⟨![504, 660, 660, 1776], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨14688, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨15, 0⟩], ⟨7428, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨67, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨69, by decide⟩],
    22835960701318718661927300644307187797292220416⟩,
  ⟨⟨⟨![2880, 3984, 4008, 10728], 6⟩, [⟨![504, 660, 660, 1776], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨3144, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨3, 0⟩], ⟨1824, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨70, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨72, by decide⟩],
    22835960701318718661927300639695501778864832512⟩,
  ⟨⟨⟨![2316, 3312, 3336, 9036], 5⟩, [⟨![456, 660, 660, 1824], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![480, 660, 660, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![456, 660, 672, 1812], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨73, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨74, by decide⟩],
    22835960701318718661927300637389658770154455040⟩]

theorem w150D4Packet0015_checked : w150D4Packet0015.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0015_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0015) 1679616000000 14001336 = true := by decide +kernel

def w150D4Packet0016 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5164, 5328, 5392, 12916], 8⟩, [⟨![660, 672, 672, 1596], 1⟩, ⟨![627, 672, 672, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![660, 660, 676, 1604], 1⟩, ⟨![660, 672, 676, 1592], 1⟩, ⟨![660, 660, 672, 1608], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨30192, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨4, 0⟩], ⟨624, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨12, 0⟩, ⟨37, 0⟩, ⟨111, 0⟩], ⟨107376, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 0⟩, ⟨25, 0⟩], ⟨19440, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨77, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨80, by decide⟩],
    22835960701318713591324899795953186068462829568⟩,
  ⟨⟨⟨![4820, 5328, 5392, 13260], 8⟩, [⟨![627, 672, 672, 1629], 1⟩, ⟨![570, 672, 672, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![635, 660, 676, 1629], 1⟩, ⟨![623, 672, 676, 1629], 1⟩, ⟨![639, 660, 672, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨46188, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 4884⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨61, 0⟩], ⟨58956, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨83, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨84, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨85, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨86, by decide⟩],
    22835960701318713591324899759059697921043726336⟩,
  ⟨⟨⟨![4364, 5328, 5392, 13716], 8⟩, [⟨![570, 672, 672, 1686], 1⟩, ⟨![513, 672, 672, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![578, 660, 676, 1686], 1⟩, ⟨![566, 672, 676, 1686], 1⟩, ⟨![582, 660, 672, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨61, 0⟩], ⟨45960, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 15⟩, ⟨4, 0⟩], ⟨0, 5112⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨23, 0⟩, ⟨61, 0⟩], ⟨58728, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨87, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨88, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨89, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨90, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨91, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨92, by decide⟩],
    22835960701318713591324899740612953847334174720⟩,
  ⟨⟨⟨![4004, 5328, 5392, 14076], 8⟩, [⟨![513, 672, 672, 1743], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩, ⟨![521, 660, 676, 1743], 1⟩, ⟨![509, 672, 676, 1743], 1⟩, ⟨![525, 660, 672, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨37, 0⟩], ⟨29604, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 7⟩, ⟨4, 0⟩], ⟨36, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨15, 0⟩, ⟨37, 0⟩], ⟨36996, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨93, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨96, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨98, by decide⟩],
    22835960701318713591324899731389581810479398912⟩,
  ⟨⟨⟨![4236, 5996, 6068, 16100], 9⟩, [⟨![456, 672, 676, 1796], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![492, 660, 672, 1776], 1⟩, ⟨![488, 660, 676, 1776], 1⟩, ⟨![480, 672, 672, 1776], 1⟩, ⟨![476, 672, 676, 1776], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 7, 1, 2], ![0, 7, 5, 2], ![0, 7, 6, 8], ![0, 7, 5, 6]], [
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 0⟩], ⟨0, 2712⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩], ⟨4740, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨1128, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1804, 0⟩⟩, [0, 1], [6, 7]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨2, 0⟩, ⟨21, 0⟩], ⟨16908, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 3⟩], ⟨0, 1356⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨3, 0⟩, ⟨8, 0⟩, ⟨3, 0⟩], ⟨8772, 0⟩⟩, [2, 3], [6, 7]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 1⟩, ⟨6, 0⟩], ⟨3840, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨6, 0⟩], ⟨5184, 0⟩⟩, [4, 5], [6, 7]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 8⟩, ⟨0, 18⟩], ⟨0, 18912⟩⟩, [6], [7]⟩]⟩,
    [[0, 1, 1, 2, 2, 3, 3], [1, 1, 2, 2, 3, 3], [4, 5, 5, 6, 6], [5, 5, 6, 6], [7, 8, 8], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨102, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨105, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨106, by decide⟩],
    22835960701318713591324899726777895792052011008⟩,
  ⟨⟨⟨![2756, 3980, 4044, 10820], 6⟩, [⟨![456, 660, 672, 1812], 1⟩, ⟨![456, 660, 676, 1808], 1⟩, ⟨![456, 668, 676, 1800], 1⟩, ⟨![464, 660, 676, 1800], 1⟩, ⟨![456, 672, 672, 1800], 1⟩, ⟨![468, 660, 672, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 228⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨888, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨108, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨109, by decide⟩],
    22835960701318713591324899724472052783341633536⟩,
  ⟨⟨⟨![3792, 3996, 4548, 9264], 6⟩, [⟨![660, 660, 786, 1494], 1⟩, ⟨![660, 672, 786, 1482], 1⟩, ⟨![660, 672, 696, 1572], 1⟩, ⟨![570, 672, 786, 1572], 1⟩, ⟨![660, 660, 708, 1572], 1⟩, ⟨![582, 660, 786, 1572], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 2⟩], ⟨0, 12792⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 15⟩, ⟨0, 0⟩], ⟨0, 11220⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0005 w150MassD4Chunk0005_checked ⟨112, by decide⟩],
    22835960701318711056023699413281359369693298688⟩]

theorem w150D4Packet0016_checked : w150D4Packet0016.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0016_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0016) 1679616000000 1879200 = true := by decide +kernel


end Goldbach.DS7.Finite
