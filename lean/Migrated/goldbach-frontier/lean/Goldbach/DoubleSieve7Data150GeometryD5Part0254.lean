import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD5Part031
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D5Packet0254 : List (ChamberPacket 4) := [
  ⟨⟨⟨![4684, 5526, 5652, 6406, 6532], 8⟩, [⟨![660, 676, 676, 794, 794], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![660, 684, 684, 786, 786], 1⟩, ⟨![660, 676, 692, 786, 786], 1⟩, ⟨![660, 676, 676, 786, 802], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 1]], [
      ⟨⟨![⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 31974⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨4, 0⟩, ⟨0, 47⟩, ⟨0, 0⟩, ⟨0, 47⟩], ⟨0, 66450⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨8, 0⟩, ⟨0, 47⟩, ⟨0, 47⟩, ⟨0, 94⟩], ⟨0, 132900⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨5, by decide⟩],
    14134774885886505126490063747743665160106376901145370371220910586053263360⟩,
  ⟨⟨⟨![2500, 3490, 3710, 4040, 4260], 5⟩, [⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨6, by decide⟩],
    14134774885886505126490063747743665160106376901145445929084632102330171392⟩,
  ⟨⟨⟨![2390, 3490, 3820, 4095, 4205], 5⟩, [⟨![456, 676, 786, 841, 841], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨7, by decide⟩],
    14134774885886505126490063747743665160106376901145427039618718215935361024⟩,
  ⟨⟨⟨![3864, 5571, 5787, 6504, 7074], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 896, 896], 1⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 676, 786, 896], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨0, 53⟩, ⟨0, 0⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 109056⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 57⟩, ⟨0, 53⟩, ⟨0, 55⟩], ⟨0, 147588⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 53⟩, ⟨0, 55⟩, ⟨0, 55⟩, ⟨0, 55⟩], ⟨0, 147588⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨8, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨9, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨10, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨11, by decide⟩],
    14134774885886505126490063747743665160106376901145446224231411381776154624⟩,
  ⟨⟨⟨![3848, 5508, 5708, 6488, 7248], 8⟩, [⟨![456, 676, 676, 892, 900], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩, ⟨![456, 729, 729, 786, 900], 1⟩, ⟨![456, 676, 782, 786, 900], 1⟩, ⟨![562, 676, 676, 786, 900], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 2, 3, 4], ![0, 5, 6, 3, 4], ![0, 5, 6, 7, 4]], [
      ⟨⟨![⟨53, 0⟩, ⟨53, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨137748, 0⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨41, 0⟩, ⟨53, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩, ⟨47, 0⟩], ⟨129636, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨12, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨13, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨14, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨15, by decide⟩],
    14134774885886505126490063747743316710962649860158859728633401251127623680⟩]

theorem w150D5Packet0254_fast : w150D5Packet0254.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0254_checked : w150D5Packet0254.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0254_fast

theorem w150D5Packet0254_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0254) 96745881600000000 11361148032 = true := by decide +kernel

def w150D5Packet0255 : List (ChamberPacket 4) := [
  ⟨⟨⟨![2374, 3427, 3521, 4024, 4654], 5⟩, [⟨![456, 676, 676, 786, 1006], 1⟩, ⟨![456, 676, 676, 880, 912], 1⟩, ⟨![456, 723, 723, 786, 912], 1⟩, ⟨![456, 676, 770, 786, 912], 1⟩, ⟨![550, 676, 676, 786, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨16, by decide⟩],
    14134774885886505126490063747743142486390786339665566480834396185803358208⟩,
  ⟨⟨⟨![3302, 4842, 5612, 5667, 5777], 7⟩, [⟨![1368, 2028, 2468, 2468, 2468], 3⟩, ⟨![456, 786, 786, 786, 786], 1⟩, ⟨![456, 676, 786, 841, 841], 1⟩, ⟨![456, 676, 786, 786, 896], 1⟩, ⟨![566, 676, 786, 786, 786], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨17, by decide⟩],
    14134774885886504341852346824408569680632699000187125026824287657931046912⟩,
  ⟨⟨⟨![3312, 3324, 3336, 3348, 4680], 5⟩, [⟨![660, 660, 660, 660, 960], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![660, 672, 672, 672, 924], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨18, by decide⟩],
    7067386784741410018819119019842463886555405448956810068065152749770113024⟩,
  ⟨⟨⟨![4694, 4698, 4700, 4728, 6380], 7⟩, [⟨![672, 672, 672, 676, 908], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩], [![0, 1, 2, 3, 4]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨19, by decide⟩],
    7067386784741410018819025483737848933340503933620809473750899835411628032⟩,
  ⟨⟨⟨![7982, 8010, 8036, 8096, 11076], 12⟩, [⟨![660, 672, 672, 672, 924], 1⟩, ⟨![672, 672, 672, 672, 912], 1⟩, ⟨![2012, 2012, 2012, 2028, 2736], 3⟩, ⟨![668, 672, 672, 676, 912], 1⟩, ⟨![670, 670, 672, 676, 912], 1⟩, ⟨![660, 660, 672, 672, 936], 1⟩, ⟨![660, 660, 660, 672, 948], 1⟩, ⟨![660, 660, 660, 676, 944], 1⟩, ⟨![660, 660, 672, 676, 932], 1⟩, ⟨![660, 672, 672, 676, 920], 1⟩], [![0, 1, 2, 3, 4], ![0, 5, 1, 2, 4], ![0, 5, 6, 1, 2], ![0, 5, 6, 7, 2], ![0, 5, 7, 2, 4], ![0, 5, 7, 8, 4], ![0, 7, 2, 3, 4], ![0, 7, 9, 3, 4], ![0, 7, 9, 8, 4]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [0], [1, 2, 3, 4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨0, 660⟩⟩, [0], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 1⟩], ⟨0, 2688⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨5, 0⟩], ⟨1368, 0⟩⟩, [1], [4, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [1, 2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨8, 0⟩], ⟨3396, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨3, 0⟩], ⟨2028, 0⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 6⟩, ⟨0, 0⟩, ⟨5, 0⟩, ⟨15, 0⟩], ⟨9480, 0⟩⟩, [4], [5]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 3⟩, ⟨5, 0⟩, ⟨6, 0⟩], ⟨3396, 0⟩⟩, [6], [7, 8]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 5⟩, ⟨5, 0⟩, ⟨0, 0⟩], ⟨0, 660⟩⟩, [7], [8]⟩]⟩,
    [[0, 0, 0, 0, 0, 1, 1, 1], [2, 2, 3, 3, 4, 4, 4], [5, 6, 6, 4, 4, 4], [6, 6, 4, 4, 4], [7, 4, 4, 4], [4, 4, 4], [8, 8], [9], []],
    [VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨20, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨21, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨22, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨23, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨24, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨25, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨26, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨27, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD5Chunk0184 w150MassD5Chunk0184_checked ⟨28, by decide⟩],
    7067386784741410018819025483737674708768640413127516225951894770087362560⟩]

theorem w150D5Packet0255_fast : w150D5Packet0255.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D5Packet0255_checked : w150D5Packet0255.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D5Packet0255_fast

theorem w150D5Packet0255_volume :
    volumeSumCheck (packetsToGeometry w150D5Packet0255) 96745881600000000 1523699968 = true := by decide +kernel


end Goldbach.DS7.Finite
