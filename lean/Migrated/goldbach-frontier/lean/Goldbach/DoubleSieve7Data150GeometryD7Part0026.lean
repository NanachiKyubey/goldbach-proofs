import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0026 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12012, 12063, 12505, 12845, 12964, 13593, 14018], 25⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 7, 8, 6], ![0, 1, 2, 3, 7, 5, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0], [1, 2]⟩,
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩], ⟨4056, 0⟩⟩, [1], [2]⟩]⟩,
    [[0, 0], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0010 w150MassD7Chunk0010_checked ⟨0, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0010 w150MassD7Chunk0010_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0010 w150MassD7Chunk0010_checked ⟨2, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430775514099330496655676283834368174275972850486262794889186233362499720845485965686762605903872⟩]

theorem w150D7Packet0026_fast : w150D7Packet0026.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0026_checked : w150D7Packet0026.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0026_fast

theorem w150D7Packet0026_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0026) 431982454579200000000000000000 821160097380000 = true := by decide +kernel

def w150D7Packet0027 : List (ChamberPacket 6) := [
  ⟨⟨⟨![8582, 8633, 9126, 9228, 9398, 9823, 10010], 18⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0010 w150MassD7Chunk0010_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0010 w150MassD7Chunk0010_checked ⟨4, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543511430775004840336413034154716722946097642441295763008787076517051785989022605408925377271424876544⟩]

theorem w150D7Packet0027_fast : w150D7Packet0027.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0027_checked : w150D7Packet0027.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0027_fast

theorem w150D7Packet0027_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0027) 431982454579200000000000000000 821160097380000 = true := by decide +kernel

def w150D7Packet0028 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6639, 6690, 7132, 7234, 7285, 7676, 7744], 14⟩, [⟨![456, 456, 524, 524, 524, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1014, 1116, 1116], 2⟩, ⟨![3396, 3396, 3600, 3600, 3600, 3804, 3804], 7⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0011 w150MassD7Chunk0011_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307541324180050221828412040531927599101580744473010408536883067813288994795282898035380950374794097852416⟩]

theorem w150D7Packet0028_fast : w150D7Packet0028.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0028_checked : w150D7Packet0028.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0028_fast

theorem w150D7Packet0028_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0028) 431982454579200000000000000000 615870073035000 = true := by decide +kernel


end Goldbach.DS7.Finite
