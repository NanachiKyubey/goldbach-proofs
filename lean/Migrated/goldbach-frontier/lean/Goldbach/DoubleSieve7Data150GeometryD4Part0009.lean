import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part001

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0009 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4518, 5187, 7806, 14889], 9⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![456, 558, 900, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 53⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 75678⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 34⟩, ⟨0, 15⟩], ⟨0, 49914⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨34, 0⟩, ⟨34, 0⟩, ⟨15, 0⟩], ⟨49914, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 72⟩, ⟨0, 34⟩, ⟨0, 53⟩], ⟨0, 101442⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨0, 1356⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨33, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨34, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨35, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨36, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨37, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨38, by decide⟩],
    22835961041601076709311562537746241600190676992⟩,
  ⟨⟨⟨![4770, 5505, 7236, 14889], 9⟩, [⟨![1185, 1185, 1572, 3258], 2⟩, ⟨![456, 660, 855, 1629], 1⟩, ⟨![558, 558, 855, 1629], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![525, 660, 786, 1629], 1⟩, ⟨![468, 660, 786, 1686], 1⟩, ⟨![564, 564, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 4], ![0, 5, 1, 4], ![0, 7, 4, 3], ![0, 7, 6, 4]], [
      ⟨⟨![⟨0, 709⟩, ⟨165, 0⟩, ⟨0, 1564⟩], ⟨0, 1551624⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨45, 0⟩, ⟨91, 0⟩, ⟨0, 0⟩], ⟨80580, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 22818⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨22818, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 45⟩, ⟨0, 83⟩, ⟨0, 45⟩], ⟨0, 111210⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨39, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨40, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨41, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨42, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨43, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨44, by decide⟩],
    22835961041601076709311562537746100862702321664⟩,
  ⟨⟨⟨![5931, 6645, 10026, 20598], 12⟩, [⟨![456, 558, 900, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 501, 900, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 5, 6, 7], ![0, 8, 1, 4], ![0, 8, 6, 4], ![0, 8, 6, 7], ![0, 8, 9, 7]], [
      ⟨⟨![⟨0, 17⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 33654⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 558⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 19⟩, ⟨0, 17⟩], ⟨0, 34566⟩⟩, [0, 1, 2], [3, 5, 6]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 53⟩, ⟨0, 34⟩], ⟨0, 84342⟩⟩, [0, 1, 2], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨19, 0⟩, ⟨0, 17⟩], ⟨0, 13362⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 15⟩, ⟨0, 34⟩], ⟨0, 63138⟩⟩, [2, 3, 4], [7, 8]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 2928⟩⟩, [3, 5, 6], [4, 7, 8]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 17⟩], ⟨0, 42936⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨0, 106⟩, ⟨0, 30⟩, ⟨0, 15⟩], ⟨0, 78576⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [2, 3, 4, 4, 5, 5], [6, 4, 4, 5, 5], [4, 4, 5, 5], [7, 6, 6], [6, 6], [8], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨45, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨46, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨47, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨48, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨49, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨50, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨51, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨52, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨53, by decide⟩],
    22835961041601076709311562519299497526481125376⟩,
  ⟨⟨⟨![3060, 3660, 4740, 10140], 6⟩, [⟨![564, 564, 786, 1686], 1⟩, ⟨![456, 660, 786, 1698], 1⟩, ⟨![558, 558, 798, 1686], 1⟩, ⟨![558, 558, 786, 1698], 1⟩, ⟨![456, 660, 798, 1686], 1⟩, ⟨![468, 660, 786, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨32538, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨54, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨55, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨56, by decide⟩],
    22835961041601076709311562519299356788992770048⟩,
  ⟨⟨⟨![4833, 5175, 8430, 17562], 10⟩, [⟨![456, 615, 786, 1743], 1⟩, ⟨![456, 582, 786, 1776], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![1071, 1071, 1572, 3486], 2⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![456, 501, 900, 1743], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 19⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 7878⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨64, 0⟩, ⟨42, 0⟩, ⟨53, 0⟩], ⟨96672, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨38, 0⟩, ⟨38, 0⟩, ⟨49, 0⟩], ⟨79212, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨0, 38⟩, ⟨0, 49⟩], ⟨0, 79212⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 38⟩, ⟨38, 0⟩, ⟨53, 0⟩], ⟨47700, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 13⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 8730⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨57, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨58, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨59, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨60, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨61, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨62, by decide⟩],
    22835961041601076709311562510076125489626349568⟩,
  ⟨⟨⟨![3768, 4008, 6732, 14292], 8⟩, [⟨![456, 456, 900, 1788], 1⟩, ⟨![456, 456, 888, 1800], 1⟩, ⟨![456, 558, 786, 1800], 1⟩, ⟨![507, 507, 786, 1800], 1⟩, ⟨![456, 582, 786, 1776], 1⟩, ⟨![519, 519, 786, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3], ![0, 4, 6, 7], ![0, 4, 5, 7]], [
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨17, 0⟩], ⟨32628, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1812, 0⟩⟩, [0], [3, 4]⟩,
      ⟨⟨![⟨475, 0⟩, ⟨323, 0⟩, ⟨357, 0⟩], ⟨685188, 0⟩⟩, [1], [2]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨19, 0⟩, ⟨21, 0⟩], ⟨36228, 0⟩⟩, [1, 2], [3, 4]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨0, 19⟩, ⟨0, 21⟩], ⟨0, 18900⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 1, 1], [2, 3, 3], [3, 3], [4], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨63, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨64, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨65, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨66, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨67, by decide⟩],
    22835961041601076709311562505464439471198961664⟩,
  ⟨⟨⟨![2826, 3006, 4896, 10872], 6⟩, [⟨![456, 456, 888, 1800], 1⟩, ⟨![456, 456, 864, 1824], 1⟩, ⟨![456, 534, 786, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩, ⟨![456, 558, 786, 1800], 1⟩, ⟨![507, 507, 786, 1800], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨13, 0⟩], ⟨27048, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨21, 0⟩, ⟨13, 0⟩, ⟨13, 0⟩], ⟨27048, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨68, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨69, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨70, by decide⟩],
    22835961041601076709311562503158596462488584192⟩]

theorem w150D4Packet0009_checked : w150D4Packet0009.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0009_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0009) 1679616000000 45585504 = true := by decide +kernel

def w150D4Packet0010 : List (ChamberPacket 3) := [
  ⟨⟨⟨![3276, 3399, 5625, 12900], 7⟩, [⟨![456, 456, 864, 1824], 1⟩, ⟨![456, 456, 831, 1857], 1⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩, ⟨![456, 534, 786, 1824], 1⟩, ⟨![495, 495, 786, 1824], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨26, 0⟩, ⟨26, 0⟩, ⟨15, 0⟩], ⟨36672, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨37, 0⟩, ⟨15, 0⟩, ⟨15, 0⟩], ⟨36672, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨71, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨72, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨73, by decide⟩],
    22835961041601076709311562502005674957881737216⟩,
  ⟨⟨⟨![2325, 2370, 3975, 9330], 5⟩, [⟨![456, 456, 786, 1902], 1⟩, ⟨![456, 456, 831, 1857], 1⟩, ⟨![456, 501, 786, 1857], 1⟩, ⟨![957, 957, 1572, 3714], 2⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨74, by decide⟩],
    22835961041601076709311562501429214205578313728⟩,
  ⟨⟨⟨![3366, 3762, 5436, 9036], 6⟩, [⟨![660, 660, 900, 1380], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![564, 564, 900, 1572], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩, ⟨![660, 660, 912, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 5, 1, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 17⟩], ⟨0, 15300⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨17, 0⟩], ⟨16620, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨75, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨76, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨77, by decide⟩],
    22835961041601076075486262534311864556406702080⟩,
  ⟨⟨⟨![5070, 5784, 9060, 16086], 10⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![456, 603, 912, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 3], ![0, 5, 3, 4], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 17⟩], ⟨0, 14388⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 34⟩, ⟨0, 0⟩], ⟨0, 29574⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨15, 0⟩], ⟨9216, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 15⟩], ⟨0, 9216⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨53, 0⟩], ⟨48336, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 15⟩, ⟨0, 34⟩, ⟨0, 34⟩], ⟨0, 58350⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨78, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨79, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨80, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨81, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0003 w150MassD4Chunk0003_checked ⟨82, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨0, by decide⟩],
    22835961041601076075486262460525028999258177536⟩,
  ⟨⟨⟨![3060, 3660, 5424, 9456], 6⟩, [⟨![564, 564, 900, 1572], 1⟩, ⟨![456, 660, 900, 1584], 1⟩, ⟨![558, 558, 912, 1572], 1⟩, ⟨![558, 558, 900, 1584], 1⟩, ⟨![456, 660, 912, 1572], 1⟩, ⟨![468, 660, 900, 1572], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 2], ![0, 5, 1, 4]], [
      ⟨⟨![⟨16, 0⟩, ⟨18, 0⟩, ⟨17, 0⟩], ⟨34476, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨9, 0⟩, ⟨0, 0⟩], ⟨9588, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨3, by decide⟩],
    22835961041601076075486262460524888261769822208⟩,
  ⟨⟨⟨![4962, 5460, 9060, 16518], 10⟩, [⟨![456, 615, 900, 1629], 1⟩, ⟨![456, 558, 900, 1686], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩, ⟨![456, 546, 912, 1686], 1⟩, ⟨![1071, 1071, 1800, 3258], 2⟩, ⟨![1059, 1059, 1824, 3258], 2⟩, ⟨![456, 603, 912, 1629], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 4⟩, ⟨0, 0⟩, ⟨15, 0⟩], ⟨11676, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨72, 0⟩, ⟨34, 0⟩, ⟨53, 0⟩], ⟨101442, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨24984, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 24984⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨53, 0⟩], ⟨48336, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 34⟩, ⟨0, 15⟩, ⟨0, 15⟩], ⟨0, 38229⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨7, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨9, by decide⟩],
    22835961041601076075486262423631540851839074304⟩,
  ⟨⟨⟨![4734, 5004, 9060, 17202], 10⟩, [⟨![456, 558, 900, 1686], 1⟩, ⟨![456, 501, 900, 1743], 1⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![945, 945, 1824, 3486], 2⟩, ⟨![456, 489, 912, 1743], 1⟩, ⟨![507, 507, 900, 1686], 1⟩, ⟨![501, 501, 912, 1686], 1⟩, ⟨![456, 546, 912, 1686], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 2, 3], ![0, 7, 6, 3], ![0, 7, 4, 3]], [
      ⟨⟨![⟨0, 8⟩, ⟨0, 0⟩, ⟨11, 0⟩], ⟨6252, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨15, 0⟩, ⟨34, 0⟩], ⟨63138, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨23, 0⟩], ⟨24756, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨0, 4⟩, ⟨0, 23⟩], ⟨0, 24756⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨2, 0⟩, ⟨17, 0⟩], ⟨15504, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 11⟩, ⟨0, 11⟩], ⟨0, 38382⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨11, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨15, by decide⟩],
    22835961041601076075486262405184796778129522688⟩,
  ⟨⟨⟨![4188, 4278, 8148, 15786], 9⟩, [⟨![456, 501, 900, 1743], 1⟩, ⟨![456, 456, 912, 1776], 1⟩, ⟨![456, 468, 900, 1776], 1⟩, ⟨![462, 462, 900, 1776], 1⟩, ⟨![957, 957, 1800, 3486], 2⟩, ⟨![945, 945, 1824, 3486], 2⟩, ⟨![456, 489, 912, 1743], 1⟩], [![0, 1, 2, 3], ![0, 4, 1, 3], ![0, 4, 5, 1], ![0, 6, 5, 1]], [
      ⟨⟨![⟨26, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨27360, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨17328, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨4, 0⟩, ⟨15, 0⟩], ⟨13680, 0⟩⟩, [1, 2], [3]⟩]⟩,
    [[0, 0, 1], [1, 2], [2], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨16, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨17, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨18, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0004 w150MassD4Chunk0004_checked ⟨19, by decide⟩],
    22835961041601076075486262395961424741274746880⟩]

theorem w150D4Packet0010_checked : w150D4Packet0010.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0010_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0010) 1679616000000 10407528 = true := by decide +kernel


end Goldbach.DS7.Finite
