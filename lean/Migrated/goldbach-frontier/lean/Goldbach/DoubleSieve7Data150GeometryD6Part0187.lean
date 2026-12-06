import Goldbach.DoubleSieve6ChambersAssembly
import Goldbach.DoubleSieve7Data150Tables
import Goldbach.DoubleSieve7Data150MassD6Part042
import Goldbach.DoubleSieve7Data150MassD6Part043
import Goldbach.DoubleSieve7FiniteCutCheck

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def w150D6Packet0187 : List (ChamberPacket 5) := [
  ⟨⟨⟨![2855, 2991, 3093, 3297, 3773, 5591], 6⟩, [⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨1, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771453973149171124547661139974428640648855952442861759234048⟩,
  ⟨⟨⟨![4645, 4866, 5019, 5325, 6396, 9749], 10⟩, [⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 524, 524, 524, 592, 980], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩, ⟨![456, 507, 507, 507, 609, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 4⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 5376⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 3⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 3⟩], ⟨0, 6288⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨5, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0252 w150MassD6Chunk0252_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771846292007632792095400876813379119799862061427764609679360⟩,
  ⟨⟨⟨![2906, 2974, 3076, 3280, 3841, 5523], 6⟩, [⟨![524, 524, 524, 524, 592, 912], 1⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨0, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771441713184844197436794273198211438175387002529884290416640⟩]

theorem w150D6Packet0187_fast : w150D6Packet0187.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0187_checked : w150D6Packet0187.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0187_fast

theorem w150D6Packet0187_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0187) 32651735040000000000000 3358245776400 = true := by decide +kernel

def w150D6Packet0188 : List (ChamberPacket 5) := [
  ⟨⟨⟨![5203, 5305, 5458, 5764, 7175, 10695], 11⟩, [⟨![963, 963, 963, 963, 1320, 2028], 2⟩, ⟨![507, 507, 507, 507, 660, 912], 1⟩, ⟨![456, 456, 456, 660, 660, 912], 1⟩, ⟨![456, 456, 558, 558, 660, 912], 1⟩, ⟨![456, 524, 524, 524, 660, 912], 1⟩, ⟨![507, 507, 507, 507, 609, 963], 1⟩, ⟨![456, 456, 456, 558, 660, 1014], 1⟩, ⟨![456, 456, 507, 507, 660, 1014], 1⟩, ⟨![456, 490, 490, 490, 660, 1014], 1⟩, ⟨![490, 490, 490, 490, 626, 1014], 1⟩], [![0, 1, 2, 3, 4, 5], ![0, 6, 2, 3, 4, 5], ![0, 6, 7, 3, 4, 5], ![0, 6, 7, 8, 4, 5], ![0, 6, 7, 8, 9, 5]], [
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [0], [1, 2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [1], [2, 3, 4]⟩,
      ⟨⟨![⟨0, 5⟩, ⟨1, 0⟩, ⟨0, 2⟩, ⟨0, 2⟩, ⟨0, 4⟩], ⟨0, 6492⟩⟩, [2], [3, 4]⟩,
      ⟨⟨![⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 2⟩], ⟨0, 3246⟩⟩, [3], [4]⟩]⟩,
    [[0, 0, 0, 0], [1, 1, 1], [2, 2], [3], []],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨1, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨2, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨3, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨4, by decide⟩,
      VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨5, by decide⟩],
    161390602950985728260060282036213558721827145272095122869317771834032043305864984534010037161917326393111514787140861952⟩,
  ⟨⟨⟨![3226, 3600, 3702, 3753, 3787, 7132], 7⟩, [⟨![912, 1065, 1065, 1065, 1065, 2028], 2⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨6, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289312174197263271807245870758822477516019096952972941734182912⟩,
  ⟨⟨⟨![2821, 3042, 3144, 3195, 3280, 6118], 6⟩, [⟨![507, 507, 507, 507, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 558, 1014], 1⟩, ⟨![456, 524, 524, 524, 524, 1048], 1⟩, ⟨![490, 524, 524, 524, 524, 1014], 1⟩, ⟨![456, 507, 507, 558, 558, 1014], 1⟩, ⟨![456, 456, 558, 558, 558, 1014], 1⟩], [![0, 1, 2, 3, 4, 5]], []⟩,
    [[]],
    [VerifiedMassRow.fromChunk w150MassD6Chunk0253 w150MassD6Chunk0253_checked ⟨7, by decide⟩],
    161390602950985728260060282036213558721797502497250369923289337282604204818530301213916515308181683506370247198244864000⟩]

theorem w150D6Packet0188_fast : w150D6Packet0188.all (fun row => fastPacketCheck row witness150Geometry [1, 2, 3, 4, 5]) = true := by
  decide +kernel

theorem w150D6Packet0188_checked : w150D6Packet0188.all (fun row => row.check witness150Geometry [1, 2, 3, 4, 5]) = true := by
  simpa only [fastPacketCheck_eq] using w150D6Packet0188_fast

theorem w150D6Packet0188_volume :
    volumeSumCheck (packetsToGeometry w150D6Packet0188) 32651735040000000000000 1656121204800 = true := by decide +kernel


end Goldbach.DS7.Finite
