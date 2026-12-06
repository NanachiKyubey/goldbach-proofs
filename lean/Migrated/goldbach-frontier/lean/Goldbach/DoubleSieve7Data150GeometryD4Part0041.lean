import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD4Part003

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D4Packet0041 : List (ChamberPacket 3) := [
  ⟨⟨⟨![4008, 4044, 5364, 8184], 6⟩, [⟨![672, 672, 888, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![672, 676, 896, 1356], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 672, 900, 1368], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 2]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨94, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨95, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨96, by decide⟩],
    11417978989529847279437579845342645655720427520⟩,
  ⟨⟨⟨![5328, 5392, 6712, 11368], 8⟩, [⟨![672, 672, 786, 1470], 1⟩, ⟨![660, 672, 900, 1368], 1⟩, ⟨![672, 672, 888, 1368], 1⟩, ⟨![672, 676, 884, 1368], 1⟩, ⟨![660, 676, 896, 1368], 1⟩, ⟨![660, 676, 786, 1478], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![660, 672, 786, 1482], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 1, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨0, 19⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨18588, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨49, 0⟩, ⟨0, 2⟩], ⟨30012, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 19⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 15684⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨0, 147⟩, ⟨6, 0⟩], ⟨0, 126996⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨55, 0⟩, ⟨0, 2⟩], ⟨35388, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨97, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨98, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨99, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨100, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨101, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨102, by decide⟩],
    11417978989529847279437579697768693066044014592⟩,
  ⟨⟨⟨![4016, 4044, 5456, 8084], 6⟩, [⟨![672, 672, 912, 1344], 1⟩, ⟨![672, 676, 912, 1340], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![672, 672, 906, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 2⟩], ⟨0, 6528⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 5⟩, ⟨0, 0⟩], ⟨0, 4704⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨103, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨104, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨105, by decide⟩],
    11417978989529846645612280026375849794664988672⟩,
  ⟨⟨⟨![3984, 4044, 5424, 8148], 6⟩, [⟨![660, 672, 900, 1368], 1⟩, ⟨![660, 676, 900, 1364], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 672, 912, 1356], 1⟩], [![0, 1, 2, 3], ![0, 4, 2, 3], ![0, 4, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨1, 0⟩], ⟨0, 1116⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨106, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨107, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨108, by decide⟩],
    11417978989529846645612279731227944890190004224⟩,
  ⟨⟨⟨![5336, 5392, 7256, 10816], 8⟩, [⟨![672, 672, 906, 1350], 1⟩, ⟨![672, 672, 900, 1356], 1⟩, ⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![672, 676, 900, 1352], 1⟩, ⟨![672, 676, 902, 1350], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 6, 3], ![0, 5, 4, 3], ![0, 7, 2, 3], ![0, 7, 6, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨5172, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2484, 0⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 6⟩, ⟨0, 6⟩], ⟨0, 12828⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨2, 0⟩], ⟨0, 204⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨109, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨110, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨111, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨112, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨113, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨114, by decide⟩],
    11417978989529846645612279731227944615312162816⟩,
  ⟨⟨⟨![6656, 6740, 9536, 13068], 10⟩, [⟨![672, 672, 912, 1344], 1⟩, ⟨![666, 672, 912, 1350], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩, ⟨![672, 676, 912, 1340], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![672, 672, 1014, 1242], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 2, 3], ![0, 5, 6, 3], ![0, 5, 6, 7], ![0, 8, 6, 7], ![0, 8, 9, 6], ![0, 9, 4, 3], ![0, 9, 6, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨1152, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨2, 0⟩, ⟨5, 0⟩, ⟨2, 0⟩], ⟨6528, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨17, 0⟩, ⟨18, 0⟩], ⟨39264, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩], ⟨3840, 0⟩⟩, [0, 1], [7, 8]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ⟨6144, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨51, 0⟩, ⟨0, 0⟩, ⟨56, 0⟩], ⟨85344, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨0, 51⟩, ⟨2, 0⟩], ⟨0, 32448⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3, 4, 5], [6, 7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨13248, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨0, 17⟩, ⟨0, 0⟩, ⟨0, 2⟩], ⟨0, 13248⟩⟩, [5, 6], [7, 8]⟩,
      ⟨⟨![⟨17, 0⟩, ⟨50, 0⟩, ⟨2, 0⟩], ⟨46848, 0⟩⟩, [7], [8]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3, 3], [1, 1, 1, 2, 2, 3, 3], [4, 5, 6, 6, 7, 7], [8, 6, 6, 7, 7], [6, 6, 7, 7], [7, 9, 9], [9, 9], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨115, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨116, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨117, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨118, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨119, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨120, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨121, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨122, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨123, by decide⟩],
    11417978989529846328699629969318499420489187328⟩,
  ⟨⟨⟨![3968, 4044, 5480, 8108], 6⟩, [⟨![660, 672, 912, 1356], 1⟩, ⟨![660, 676, 912, 1352], 1⟩, ⟨![662, 676, 912, 1350], 1⟩, ⟨![660, 676, 914, 1350], 1⟩, ⟨![666, 672, 912, 1350], 1⟩, ⟨![660, 672, 918, 1350], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨2, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩], ⟨2472, 0⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 2⟩], ⟨0, 1152⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨124, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨125, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨126, by decide⟩],
    11417978989529846328699629674170594241136361472⟩]

theorem w150D4Packet0041_checked : w150D4Packet0041.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0041_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0041) 1679616000000 390528 = true := by decide +kernel

def w150D4Packet0042 : List (ChamberPacket 3) := [
  ⟨⟨⟨![5328, 5392, 8704, 9376], 8⟩, [⟨![672, 672, 1116, 1140], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨16, 0⟩, ⟨1, 0⟩], ⟨12540, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 4⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨0, 900⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨16, 0⟩, ⟨48, 0⟩, ⟨3, 0⟩], ⟨46356, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨13, 0⟩, ⟨1, 0⟩], ⟨9852, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨127, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨128, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨129, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨130, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨131, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨132, by decide⟩],
    11417978989529846170243305531085634592106938368⟩,
  ⟨⟨⟨![5328, 5392, 8296, 9784], 8⟩, [⟨![672, 672, 1014, 1242], 1⟩, ⟨![672, 672, 1056, 1200], 1⟩, ⟨![660, 672, 1068, 1200], 1⟩, ⟨![660, 676, 1064, 1200], 1⟩, ⟨![672, 676, 1052, 1200], 1⟩, ⟨![660, 676, 1014, 1250], 1⟩, ⟨![672, 676, 1014, 1238], 1⟩, ⟨![660, 672, 1014, 1254], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 3, 4], ![0, 5, 6, 4], ![0, 7, 2, 3], ![0, 7, 5, 3]], [
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨0, 0⟩], ⟨2688, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨19, 0⟩, ⟨0, 2⟩], ⟨9396, 0⟩⟩, [0, 1], [2, 3]⟩,
      ⟨⟨![⟨0, 9⟩, ⟨0, 2⟩, ⟨0, 2⟩], ⟨0, 9420⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨19, 0⟩, ⟨57, 0⟩, ⟨0, 6⟩], ⟨44988, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨25, 0⟩, ⟨0, 2⟩], ⟨14772, 0⟩⟩, [4], [5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [5], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨133, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨134, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨135, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨136, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨137, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨138, by decide⟩],
    11417978989529846170243304940789824233401286656⟩,
  ⟨⟨⟨![2684, 2700, 4506, 4510], 4⟩, [⟨![672, 676, 1126, 1126], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨139, by decide⟩],
    11417978989529846091015144197412908911293431808⟩,
  ⟨⟨⟨![3992, 4048, 6760, 6800], 6⟩, [⟨![660, 676, 1128, 1136], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 3, 5], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 3⟩], ⟨0, 6072⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨3, 0⟩], ⟨4044, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨140, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨141, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨142, by decide⟩],
    11417978989529846091015143016821288193882128384⟩,
  ⟨⟨⟨![5328, 5392, 8968, 9112], 8⟩, [⟨![672, 672, 1116, 1140], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![672, 676, 1124, 1128], 1⟩, ⟨![660, 676, 1124, 1140], 1⟩, ⟨![660, 676, 1116, 1148], 1⟩, ⟨![672, 676, 1116, 1136], 1⟩, ⟨![660, 672, 1116, 1152], 1⟩], [![0, 1, 2, 3], ![0, 1, 3, 4], ![0, 5, 6, 3], ![0, 5, 3, 4], ![0, 7, 1, 4], ![0, 7, 5, 4]], [
      ⟨⟨![⟨0, 1⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨0, 444⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 1⟩], ⟨228, 0⟩⟩, [0, 1, 4], [2, 3, 5]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 2460⟩⟩, [0, 1], [4, 5]⟩,
      ⟨⟨![⟨0, 2⟩, ⟨0, 6⟩, ⟨3, 0⟩], ⟨0, 2028⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 3⟩, ⟨0, 0⟩], ⟨0, 2688⟩⟩, [2, 3], [4, 5]⟩]⟩,
    [[0, 1, 1, 2, 2], [1, 1, 2, 2], [3, 4, 4], [4, 4], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨143, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨144, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨145, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨146, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨147, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨148, by decide⟩],
    11417978989529846091015143016821288202469965824⟩,
  ⟨⟨⟨![3980, 4044, 6778, 6798], 6⟩, [⟨![660, 672, 1134, 1134], 1⟩, ⟨![660, 676, 1132, 1132], 1⟩, ⟨![668, 676, 1128, 1128], 1⟩, ⟨![660, 676, 1128, 1136], 1⟩, ⟨![672, 672, 1128, 1128], 1⟩, ⟨![660, 672, 1128, 1140], 1⟩], [![0, 1, 2, 3], ![0, 4, 5, 3], ![0, 4, 2, 3]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 3⟩, ⟨0, 2⟩], ⟨0, 4284⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨3, 0⟩, ⟨2, 0⟩], ⟨4944, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨149, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨150, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨151, by decide⟩],
    11417978989529846051401061759689119397110153216⟩,
  ⟨⟨⟨![2676, 3126, 3138, 5460], 4⟩, [⟨![672, 786, 786, 1356], 1⟩, ⟨![660, 786, 786, 1368], 1⟩, ⟨![672, 780, 780, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩], [![0, 1, 2, 3]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨152, by decide⟩],
    11417978904459256816853564207728395294481580032⟩,
  ⟨⟨⟨![6000, 6406, 6658, 13336], 9⟩, [⟨![660, 676, 786, 1478], 1⟩, ⟨![660, 676, 692, 1572], 1⟩, ⟨![660, 684, 684, 1572], 1⟩, ⟨![672, 678, 678, 1572], 1⟩, ⟨![672, 676, 680, 1572], 1⟩, ⟨![672, 676, 786, 1466], 1⟩, ⟨![672, 780, 780, 1368], 1⟩, ⟨![672, 774, 786, 1368], 1⟩, ⟨![660, 786, 786, 1368], 1⟩], [![0, 1, 2, 3], ![0, 1, 4, 3], ![0, 5, 4, 3], ![0, 5, 6, 3], ![0, 5, 6, 7], ![0, 8, 2, 3], ![0, 8, 6, 3], ![0, 8, 6, 7]], [
      ⟨⟨![⟨1, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩], ⟨0, 3396⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨53, 0⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨43752, 0⟩⟩, [0, 1], [2, 3, 4]⟩,
      ⟨⟨![⟨55, 0⟩, ⟨102, 0⟩, ⟨8, 0⟩], ⟨111540, 0⟩⟩, [0, 1], [5, 6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨2122, 0⟩⟩, [0, 1], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨54, 0⟩, ⟨1, 0⟩], ⟨37290, 0⟩⟩, [2], [3]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩], ⟨1462, 0⟩⟩, [2], [4]⟩,
      ⟨⟨![⟨0, 55⟩, ⟨6, 0⟩, ⟨0, 6⟩], ⟨0, 36960⟩⟩, [2, 3, 4], [5, 6]⟩,
      ⟨⟨![⟨0, 49⟩, ⟨6, 0⟩, ⟨6, 0⟩], ⟨0, 23568⟩⟩, [2, 3, 4], [7]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨3, 0⟩, ⟨52, 0⟩], ⟨42900, 0⟩⟩, [3], [4]⟩,
      ⟨⟨![⟨9, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨6726, 0⟩⟩, [5], [6]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ⟨2232, 0⟩⟩, [5, 6], [7]⟩]⟩,
    [[0, 1, 1, 1, 2, 2, 3], [1, 1, 1, 2, 2, 3], [4, 5, 6, 6, 7], [8, 6, 6, 7], [6, 6, 7], [9, 10], [10], []],
    [VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨153, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨154, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨155, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨156, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨157, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨158, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨159, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD4Chunk0013 w150MassD4Chunk0013_checked ⟨160, by decide⟩],
    11417978904459256816853564060154442704805167104⟩]

theorem w150D4Packet0042_checked : w150D4Packet0042.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D4Packet0042_volume :
    volumeSumCheck (packetsToGeometry w150D4Packet0042) 1679616000000 2801952 = true := by decide +kernel


end Goldbach.DS7.Finite
