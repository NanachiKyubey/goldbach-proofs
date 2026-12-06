import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0029 : List (ChamberPacket 6) := [
  ⟨⟨⟨![14986, 15241, 15360, 15598, 16159, 16720, 17536], 31⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 2, 3, 4, 5, 6], ![0, 7, 3, 4, 8, 9, 6], ![0, 7, 3, 4, 8, 5, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩], ⟨0, 456⟩⟩, [0], [1, 2, 3]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩], ⟨0, 2484⟩⟩, [1], [2, 3]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [2], [3]⟩]⟩,
    [[0, 0, 0], [1, 1], [2], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨4, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606566051805686156058840230383506455929433111275792272714504933323364529578497904524592467148800⟩]

theorem w150D7Packet0029_fast : w150D7Packet0029.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0029_checked : w150D7Packet0029.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0029_fast

theorem w150D7Packet0029_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0029) 431982454579200000000000000000 509119260375600 = true := by decide +kernel

def w150D7Packet0030 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12451, 12706, 12825, 13165, 13726, 14083, 14644], 26⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 1, 8, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨6, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨7, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606566051797915480489937314101513604968835950636389333801235102155459601465951073163840608796672⟩]

theorem w150D7Packet0030_fast : w150D7Packet0030.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0030_checked : w150D7Packet0030.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0030_fast

theorem w150D7Packet0030_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0030) 431982454579200000000000000000 755467289589600 = true := by decide +kernel

def w150D7Packet0031 : List (ChamberPacket 6) := [
  ⟨⟨⟨![9021, 9276, 9446, 9548, 10160, 10313, 10636], 19⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 7, 2, 3, 4, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606565542538921396868415746990091528335304395913135325988565920578948903225874032854349427769344⟩]

theorem w150D7Packet0031_fast : w150D7Packet0031.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0031_checked : w150D7Packet0031.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0031_fast

theorem w150D7Packet0031_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0031) 431982454579200000000000000000 804736895432400 = true := by decide +kernel


end Goldbach.DS7.Finite
