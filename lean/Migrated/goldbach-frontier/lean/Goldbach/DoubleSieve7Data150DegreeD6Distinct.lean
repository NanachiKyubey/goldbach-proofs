import Goldbach.DoubleSieve7Data150DegreeD6Packets
import Goldbach.DoubleSieve7FinitePageAssembly
import Goldbach.DoubleSieve7Data150DegreeD6Signatures

namespace Goldbach.DS7.Finite

open DS6 DS6.Finite

set_option maxRecDepth 16000
set_option maxHeartbeats 0

attribute [local irreducible] ChamberPacket.check volumeSumCheck w150D6Group001 w150D6Group002 w150D6Group003 w150D6Group004 w150D6Group005 w150D6Group006 w150D6Group007 w150D6Group008 w150D6Group009

theorem w150D6Packets_signatures : (List.map ChamberPacket.signature w150D6Packets).Nodup := by
  have he : List.map ChamberPacket.signature w150D6Packets = w150D6SignatureList :=
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007 ++ w150D6Group008) (B := w150D6Group009)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006 ++ w150D6Group007) (B := w150D6Group008)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005 ++ w150D6Group006) (B := w150D6Group007)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004 ++ w150D6Group005) (B := w150D6Group006)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003 ++ w150D6Group004) (B := w150D6Group005)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002 ++ w150D6Group003) (B := w150D6Group004)
    (packetSignatures_append (A := w150D6Group001 ++ w150D6Group002) (B := w150D6Group003)
    (packetSignatures_append (A := w150D6Group001) (B := w150D6Group002)
    w150D6Group001_signatures w150D6Group002_signatures) w150D6Group003_signatures) w150D6Group004_signatures) w150D6Group005_signatures) w150D6Group006_signatures) w150D6Group007_signatures) w150D6Group008_signatures) w150D6Group009_signatures)
  rw [he]
  exact w150D6SignatureList_nodup

end Goldbach.DS7.Finite
