import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0035 : List (ChamberPacket 6) := [
  ⟨⟨⟨![10525, 10814, 10882, 11154, 11358, 11817, 12650], 22⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 7, 1, 2, 3, 4, 6]], [
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨3, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096798834273101512773315309183724418106109481094271288121796082121425672011350797969260544⟩]

theorem w150D7Packet0035_fast : w150D7Packet0035.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0035_checked : w150D7Packet0035.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0035_fast

theorem w150D7Packet0035_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0035) 431982454579200000000000000000 722620885694400 = true := by decide +kernel

def w150D7Packet0036 : List (ChamberPacket 6) := [
  ⟨⟨⟨![7990, 8279, 8347, 8721, 8925, 9180, 9758], 17⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨4, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096791063597532609857033316332763820945470078155358018290628177193313125179990046110908416⟩,
  ⟨⟨⟨![7095, 7435, 7503, 7537, 7741, 7996, 8693], 15⟩, [⟨![456, 507, 507, 507, 507, 507, 609], 1⟩, ⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 490, 490, 524, 524, 524, 592], 1⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨5, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568096798955689907276881274401863424992016862478184350650357821611782011118402944208853794816⟩]

theorem w150D7Packet0036_fast : w150D7Packet0036.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0036_checked : w150D7Packet0036.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0036_fast

theorem w150D7Packet0036_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0036) 431982454579200000000000000000 1346702559703200 = true := by decide +kernel


end Goldbach.DS7.Finite
