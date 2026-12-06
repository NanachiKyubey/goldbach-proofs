import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD7Part002
import Goldbach.DoubleSieve7Data150MassD7Part003
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D7Packet0032 : List (ChamberPacket 6) := [
  ⟨⟨⟨![12468, 12723, 12910, 13148, 13471, 13998, 14882], 26⟩, [⟨![2484, 2484, 2484, 2484, 2484, 2688, 2892], 5⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![507, 507, 507, 507, 507, 507, 558], 1⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6], ![0, 8, 1, 2, 3, 7, 6]], [
      ⟨⟨![⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩], ⟨2484, 0⟩⟩, [0], [1]⟩,
      ⟨⟨![⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩], ⟨456, 0⟩⟩, [0, 1], [2]⟩]⟩,
    [[0, 1], [1], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨4, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568088841662490544926498829194858879841985708224836482907200099163473870985692730127309340672⟩]

theorem w150D7Packet0032_fast : w150D7Packet0032.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0032_checked : w150D7Packet0032.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0032_fast

theorem w150D7Packet0032_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0032) 431982454579200000000000000000 673351279851600 = true := by decide +kernel

def w150D7Packet0033 : List (ChamberPacket 6) := [
  ⟨⟨⟨![9933, 10188, 10375, 10715, 11038, 11361, 11990], 21⟩, [⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩, ⟨![490, 490, 490, 524, 524, 524, 558], 1⟩, ⟨![3396, 3396, 3396, 3600, 3600, 3804, 4008], 7⟩], [![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 3, 4, 7, 6]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 1⟩], ⟨0, 4056⟩⟩, [0], [1]⟩]⟩,
    [[0], []],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD7Chunk0012 w150MassD7Chunk0012_checked ⟨6, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606568088833891814976023582547202007919244825068821897569637368931258545758438861369375450988544⟩]

theorem w150D7Packet0033_fast : w150D7Packet0033.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0033_checked : w150D7Packet0033.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0033_fast

theorem w150D7Packet0033_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0033) 431982454579200000000000000000 821160097380000 = true := by decide +kernel

def w150D7Packet0034 : List (ChamberPacket 6) := [
  ⟨⟨⟨![6503, 6758, 6996, 7098, 7472, 7591, 7982], 14⟩, [⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![456, 456, 524, 524, 524, 524, 592], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![1436, 1436, 1504, 1504, 1572, 1640, 1708], 3⟩, ⟨![963, 963, 1014, 1014, 1065, 1065, 1116], 2⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨0, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606567579574897731354502015435779931285713270345567889756968187354747847518361821059884269961216⟩,
  ⟨⟨⟨![7078, 7367, 7418, 7520, 8081, 8166, 8370], 15⟩, [⟨![456, 490, 490, 490, 558, 558, 558], 1⟩, ⟨![490, 490, 490, 490, 524, 558, 558], 1⟩, ⟨![456, 456, 507, 507, 558, 558, 558], 1⟩, ⟨![2484, 2484, 2484, 2484, 2688, 2688, 2688], 5⟩, ⟨![456, 456, 456, 558, 558, 558, 558], 1⟩, ⟨![456, 507, 507, 507, 507, 558, 558], 1⟩, ⟨![2280, 2484, 2484, 2484, 2688, 2688, 2892], 5⟩], [![0, 1, 2, 3, 4, 5, 6]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD7Chunk0013 w150MassD7Chunk0013_checked ⟨1, by decide⟩],
    627057007700867851772084343025250797564169146420930936174684345885423022404957214980197347280744775307543545606435172236435989758894566466033328233430729702127598289897838361512885480326866416578242543616⟩]

theorem w150D7Packet0034_fast : w150D7Packet0034.all (fun row => fastPacketCheck row witness150Geometry [3, 4, 5]) = true := by
  decide +kernel

theorem w150D7Packet0034_checked : w150D7Packet0034.all (fun row => row.check witness150Geometry [3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D7Packet0034_fast

theorem w150D7Packet0034_volume :
    volumeSumCheck (packetsToGeometry w150D7Packet0034) 431982454579200000000000000000 1264586549965200 = true := by decide +kernel


end Goldbach.DS7.Finite
