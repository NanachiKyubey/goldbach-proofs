import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_01_AB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨457, 64⟩, ⟨605, 64⟩, ⟨261, 16⟩, ⟨2503, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨725, 48⟩, ⟨33, 2⟩, ⟨147, 8⟩, ⟨1831, 96⟩, ⟨67, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨329, 24⟩, ⟨263, 16⟩, ⟨41, 2⟩, ⟨2171, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok0 : qr_01_AB_t0.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 129 128 = true := by decide +kernel
private def qr_01_AB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨783, 64⟩, ⟨865, 64⟩, ⟨139, 8⟩, ⟨2369, 128⟩, ⟨145, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨163, 12⟩, ⟨163, 8⟩, ⟨3393, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok1 : qr_01_AB_t1.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 193 128 = true := by decide +kernel
private def qr_01_AB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨351, 32⟩, ⟨775, 64⟩, ⟨125, 8⟩, ⟨1065, 64⟩, ⟨65, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t0 qr_01_AB_t1
private theorem qr_01_AB_nok2 : qr_01_AB_n2.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 65 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok0 qr_01_AB_ok1
private def qr_01_AB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨59, 8⟩, ⟨313, 32⟩, ⟨269, 16⟩, ⟨323, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨79, 6⟩, ⟨379, 24⟩, ⟨155, 8⟩, ⟨257, 12⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok3 : qr_01_AB_t3.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 161 128 = true := by decide +kernel
private def qr_01_AB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨141, 8⟩, ⟨439, 24⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨197, 12⟩, ⟨1147, 64⟩, ⟨163, 8⟩, ⟨8113, 384⟩, ⟨289, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok4 : qr_01_AB_t4.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 225 128 = true := by decide +kernel
private def qr_01_AB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨127, 8⟩, ⟨2089, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t3 qr_01_AB_t4
private theorem qr_01_AB_nok5 : qr_01_AB_n5.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 97 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok3 qr_01_AB_ok4
private def qr_01_AB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨429, 64⟩, ⟨567, 64⟩, ⟨247, 16⟩, ⟨2363, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n2 qr_01_AB_n5
private theorem qr_01_AB_nok6 : qr_01_AB_n6.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 33 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok2 qr_01_AB_nok5
private def qr_01_AB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨71, 16⟩, ⟨465, 64⟩, ⟨265, 16⟩, ⟨681, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨311, 24⟩, ⟨151, 8⟩, ⟨397, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨265, 16⟩, ⟨579, 32⟩, ⟨41, 2⟩, ⟨1361, 64⟩, ⟨49, 128⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok7 : qr_01_AB_t7.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 145 128 = true := by decide +kernel
private def qr_01_AB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨55, 4⟩, ⟨59, 4⟩, ⟨141, 8⟩, ⟨145, 8⟩, ⟨1, 4⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨655, 48⟩, ⟨785, 48⟩, ⟨163, 8⟩, ⟨4315, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok8 : qr_01_AB_t8.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 209 128 = true := by decide +kernel
private def qr_01_AB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨221, 32⟩, ⟨73, 8⟩, ⟨63, 4⟩, ⟨1207, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t7 qr_01_AB_t8
private theorem qr_01_AB_nok9 : qr_01_AB_n9.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 81 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok7 qr_01_AB_ok8
private def qr_01_AB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨317, 32⟩, ⟨385, 32⟩, ⟨137, 8⟩, ⟨1235, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨71, 4⟩, ⟨79, 4⟩, ⟨41, 2⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok10 : qr_01_AB_t10.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 177 128 = true := by decide +kernel
private def qr_01_AB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨18, 1⟩, ⟨1793, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨163, 8⟩, ⟨1705, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok11 : qr_01_AB_t11.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 241 128 = true := by decide +kernel
private def qr_01_AB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨361, 32⟩, ⟨399, 32⟩, ⟨257, 16⟩, ⟨1095, 64⟩, ⟨67, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t10 qr_01_AB_t11
private theorem qr_01_AB_nok12 : qr_01_AB_n12.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 113 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok10 qr_01_AB_ok11
private def qr_01_AB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨31, 2⟩, ⟨255, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n9 qr_01_AB_n12
private theorem qr_01_AB_nok13 : qr_01_AB_n13.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 49 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok9 qr_01_AB_nok12
private def qr_01_AB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨689, 64⟩, ⟨95, 8⟩, ⟨61, 4⟩, ⟨2079, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n6 qr_01_AB_n13
private theorem qr_01_AB_nok14 : qr_01_AB_n14.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 17 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok6 qr_01_AB_nok13
private def qr_01_AB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨371, 32⟩, ⟨205, 16⟩, ⟨131, 8⟩, ⟨1117, 64⟩, ⟨69, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨51, 4⟩, ⟨46, 3⟩, ⟨149, 8⟩, ⟨165, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨41, 2⟩, ⟨1713, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok15 : qr_01_AB_t15.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 137 128 = true := by decide +kernel
private def qr_01_AB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨493, 64⟩, ⟨651, 64⟩, ⟨281, 16⟩, ⟨2691, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨261, 16⟩, ⟨1139, 64⟩, ⟨163, 8⟩, ⟨2703, 128⟩, ⟨95, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok16 : qr_01_AB_t16.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 201 128 = true := by decide +kernel
private def qr_01_AB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨251, 16⟩, ⟨2065, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t15 qr_01_AB_t16
private theorem qr_01_AB_nok17 : qr_01_AB_n17.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 73 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok15 qr_01_AB_ok16
private def qr_01_AB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨421, 32⟩, ⟨113, 8⟩, ⟨271, 16⟩, ⟨1115, 64⟩, ⟨31, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨21, 4⟩, ⟨40, 3⟩, ⟨157, 8⟩, ⟨103, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok18 : qr_01_AB_t18.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 169 128 = true := by decide +kernel
private def qr_01_AB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨71, 4⟩, ⟨1769, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨659, 48⟩, ⟨395, 24⟩, ⟨163, 8⟩, ⟨4319, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok19 : qr_01_AB_t19.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 233 128 = true := by decide +kernel
private def qr_01_AB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨225, 32⟩, ⟨595, 64⟩, ⟨255, 16⟩, ⟨1223, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t18 qr_01_AB_t19
private theorem qr_01_AB_nok20 : qr_01_AB_n20.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 105 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok18 qr_01_AB_ok19
private def qr_01_AB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨87, 8⟩, ⟨12, 1⟩, ⟨247, 16⟩, ⟨263, 16⟩, ⟨1, 2⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n17 qr_01_AB_n20
private theorem qr_01_AB_nok21 : qr_01_AB_n21.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 41 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok17 qr_01_AB_nok20
private def qr_01_AB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨189, 16⟩, ⟨835, 64⟩, ⟨133, 8⟩, ⟨567, 32⟩, ⟨35, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨17, 1⟩, ⟨153, 8⟩, ⟨635, 32⟩, ⟨23, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨665, 48⟩, ⟨799, 48⟩, ⟨41, 2⟩, ⟨68, 3⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok22 : qr_01_AB_t22.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 153 128 = true := by decide +kernel
private def qr_01_AB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨227, 16⟩, ⟨31, 2⟩, ⟨35, 2⟩, ⟨581, 32⟩, ⟨21, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨41, 3⟩, ⟨163, 8⟩, ⟨3401, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok23 : qr_01_AB_t23.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 217 128 = true := by decide +kernel
private def qr_01_AB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨709, 64⟩, ⟨783, 64⟩, ⟨253, 16⟩, ⟨2155, 128⟩, ⟨131, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t22 qr_01_AB_t23
private theorem qr_01_AB_nok24 : qr_01_AB_n24.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 89 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok22 qr_01_AB_ok23
private def qr_01_AB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 8⟩, ⟨485, 64⟩, ⟨69, 4⟩, ⟨355, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨325, 24⟩, ⟨65, 4⟩, ⟨161, 8⟩, ⟨1067, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok25 : qr_01_AB_t25.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 185 128 = true := by decide +kernel
private def qr_01_AB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨39, 8⟩, ⟨99, 8⟩, ⟨73, 4⟩, ⟨383, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨265, 16⟩, ⟨579, 32⟩, ⟨163, 8⟩, ⟨1353, 64⟩, ⟨49, 128⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok26 : qr_01_AB_t26.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 249 128 = true := by decide +kernel
private def qr_01_AB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨805, 64⟩, ⟨27, 2⟩, ⟨129, 8⟩, ⟨2123, 128⟩, ⟨59, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t25 qr_01_AB_t26
private theorem qr_01_AB_nok27 : qr_01_AB_n27.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 121 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok25 qr_01_AB_ok26
private def qr_01_AB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨437, 64⟩, ⟨289, 32⟩, ⟨249, 16⟩, ⟨2387, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n24 qr_01_AB_n27
private theorem qr_01_AB_nok28 : qr_01_AB_n28.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 57 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok24 qr_01_AB_nok27
private def qr_01_AB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨245, 16⟩, ⟨63, 4⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n21 qr_01_AB_n28
private theorem qr_01_AB_nok29 : qr_01_AB_n29.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 25 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok21 qr_01_AB_nok28
private def qr_01_AB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨341, 32⟩, ⟨753, 64⟩, ⟨61, 4⟩, ⟨1039, 64⟩, ⟨63, 128⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_AB_n14 qr_01_AB_n29
private theorem qr_01_AB_nok30 : qr_01_AB_n30.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 9 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok14 qr_01_AB_nok29
private def qr_01_AB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨203, 16⟩, ⟨109, 8⟩, ⟨261, 16⟩, ⟨537, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨5, 1⟩, ⟨151, 12⟩, ⟨149, 8⟩, ⟨195, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨395, 24⟩, ⟨575, 32⟩, ⟨41, 2⟩, ⟨4081, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok31 : qr_01_AB_t31.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 133 128 = true := by decide +kernel
private def qr_01_AB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨649, 64⟩, ⟨789, 64⟩, ⟨279, 16⟩, ⟨2519, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨653, 48⟩, ⟨391, 24⟩, ⟨163, 8⟩, ⟨4313, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok32 : qr_01_AB_t32.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 197 128 = true := by decide +kernel
private def qr_01_AB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨437, 64⟩, ⟨289, 32⟩, ⟨251, 16⟩, ⟨2403, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t31 qr_01_AB_t32
private theorem qr_01_AB_nok33 : qr_01_AB_n33.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 69 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok31 qr_01_AB_ok32
private def qr_01_AB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨73, 16⟩, ⟨475, 64⟩, ⟨271, 16⟩, ⟨695, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨379, 24⟩, ⟨69, 4⟩, ⟨39, 2⟩, ⟨971, 48⟩, ⟨35, 96⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok34 : qr_01_AB_t34.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 165 128 = true := by decide +kernel
private def qr_01_AB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨71, 4⟩, ⟨221, 12⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨329, 24⟩, ⟨163, 8⟩, ⟨3405, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok35 : qr_01_AB_t35.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 229 128 = true := by decide +kernel
private def qr_01_AB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨715, 64⟩, ⟨395, 32⟩, ⟨127, 8⟩, ⟨2165, 128⟩, ⟨133, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t34 qr_01_AB_t35
private theorem qr_01_AB_nok36 : qr_01_AB_n36.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 101 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok34 qr_01_AB_ok35
private def qr_01_AB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨247, 16⟩, ⟨127, 8⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n33 qr_01_AB_n36
private theorem qr_01_AB_nok37 : qr_01_AB_n37.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 37 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok33 qr_01_AB_nok36
private def qr_01_AB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨827, 64⟩, ⟨111, 8⟩, ⟨265, 16⟩, ⟨2181, 128⟩, ⟨61, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨311, 24⟩, ⟨249, 16⟩, ⟨19, 1⟩, ⟨1009, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨83, 6⟩, ⟨41, 2⟩, ⟨1717, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok38 : qr_01_AB_t38.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 149 128 = true := by decide +kernel
private def qr_01_AB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨227, 16⟩, ⟨31, 2⟩, ⟨139, 8⟩, ⟨577, 32⟩, ⟨21, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨131, 8⟩, ⟨1143, 64⟩, ⟨163, 8⟩, ⟨2703, 128⟩, ⟨95, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok39 : qr_01_AB_t39.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 213 128 = true := by decide +kernel
private def qr_01_AB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨63, 4⟩, ⟨2073, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t38 qr_01_AB_t39
private theorem qr_01_AB_nok40 : qr_01_AB_n40.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 85 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok38 qr_01_AB_ok39
private def qr_01_AB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨483, 64⟩, ⟨639, 64⟩, ⟨275, 16⟩, ⟨2637, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨43, 8⟩, ⟨325, 24⟩, ⟨20, 1⟩, ⟨419, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok41 : qr_01_AB_t41.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 181 128 = true := by decide +kernel
private def qr_01_AB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨119, 8⟩, ⟨65, 4⟩, ⟨18, 1⟩, ⟨299, 16⟩, ⟨11, 32⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨163, 8⟩, ⟨1081, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok42 : qr_01_AB_t42.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 245 128 = true := by decide +kernel
private def qr_01_AB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨113, 16⟩, ⟨599, 64⟩, ⟨129, 8⟩, ⟨619, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t41 qr_01_AB_t42
private theorem qr_01_AB_nok43 : qr_01_AB_n43.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 117 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok41 qr_01_AB_ok42
private def qr_01_AB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨87, 8⟩, ⟨12, 1⟩, ⟨249, 16⟩, ⟨265, 16⟩, ⟨1, 2⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n40 qr_01_AB_n43
private theorem qr_01_AB_nok44 : qr_01_AB_n44.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 53 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok40 qr_01_AB_nok43
private def qr_01_AB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨429, 64⟩, ⟨567, 64⟩, ⟨245, 16⟩, ⟨2347, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n37 qr_01_AB_n44
private theorem qr_01_AB_nok45 : qr_01_AB_n45.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 21 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok37 qr_01_AB_nok44
private def qr_01_AB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨231, 32⟩, ⟨611, 64⟩, ⟨33, 2⟩, ⟨1265, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨46, 3⟩, ⟨67, 4⟩, ⟨75, 4⟩, ⟨467, 24⟩, ⟨17, 48⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨41, 2⟩, ⟨1087, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok46 : qr_01_AB_t46.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 141 128 = true := by decide +kernel
private def qr_01_AB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨31, 4⟩, ⟨141, 8⟩, ⟨181, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨109, 8⟩, ⟨163, 8⟩, ⟨3397, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok47 : qr_01_AB_t47.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 205 128 = true := by decide +kernel
private def qr_01_AB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨703, 64⟩, ⟨97, 8⟩, ⟨63, 4⟩, ⟨2145, 128⟩, ⟨129, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t46 qr_01_AB_t47
private theorem qr_01_AB_nok48 : qr_01_AB_n48.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 77 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok46 qr_01_AB_ok47
private def qr_01_AB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨769, 64⟩, ⟨425, 32⟩, ⟨17, 1⟩, ⟨2319, 128⟩, ⟨143, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨40, 3⟩, ⟨769, 48⟩, ⟨79, 4⟩, ⟨131, 6⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok49 : qr_01_AB_t49.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 173 128 = true := by decide +kernel
private def qr_01_AB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨143, 8⟩, ⟨1781, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨791, 48⟩, ⟨1151, 64⟩, ⟨163, 8⟩, ⟨8113, 384⟩, ⟨289, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok50 : qr_01_AB_t50.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 237 128 = true := by decide +kernel
private def qr_01_AB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨399, 32⟩, ⟨107, 8⟩, ⟨255, 16⟩, ⟨1049, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t49 qr_01_AB_t50
private theorem qr_01_AB_nok51 : qr_01_AB_n51.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 109 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok49 qr_01_AB_ok50
private def qr_01_AB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨217, 32⟩, ⟨573, 64⟩, ⟨31, 2⟩, ⟨1187, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n48 qr_01_AB_n51
private theorem qr_01_AB_nok52 : qr_01_AB_n52.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 45 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok48 qr_01_AB_nok51
private def qr_01_AB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨311, 32⟩, ⟨189, 16⟩, ⟨67, 4⟩, ⟨1209, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨105, 8⟩, ⟨77, 4⟩, ⟨405, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨395, 24⟩, ⟨575, 32⟩, ⟨165, 8⟩, ⟨4105, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_AB_ok53 : qr_01_AB_t53.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 157 128 = true := by decide +kernel
private def qr_01_AB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨35, 2⟩, ⟨109, 6⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨219, 16⟩, ⟨197, 12⟩, ⟨163, 8⟩, ⟨1439, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok54 : qr_01_AB_t54.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 221 128 = true := by decide +kernel
private def qr_01_AB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨221, 32⟩, ⟨73, 8⟩, ⟨127, 8⟩, ⟨1215, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t53 qr_01_AB_t54
private theorem qr_01_AB_nok55 : qr_01_AB_n55.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 93 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok53 qr_01_AB_ok54
private def qr_01_AB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨27, 2⟩, ⟨29, 2⟩, ⟨69, 4⟩, ⟨71, 4⟩, ⟨1, 4⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨791, 48⟩, ⟨18, 1⟩, ⟨161, 8⟩, ⟨2005, 96⟩, ⟨73, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok56 : qr_01_AB_t56.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 189 128 = true := by decide +kernel
private def qr_01_AB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨99, 8⟩, ⟨119, 8⟩, ⟨147, 8⟩, ⟨325, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨219, 16⟩, ⟨41, 2⟩, ⟨1709, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_AB_ok57 : qr_01_AB_t57.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 253 128 = true := by decide +kernel
private def qr_01_AB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨735, 64⟩, ⟨203, 16⟩, ⟨259, 16⟩, ⟨2209, 128⟩, ⟨137, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_t56 qr_01_AB_t57
private theorem qr_01_AB_nok58 : qr_01_AB_n58.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 125 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_ok56 qr_01_AB_ok57
private def qr_01_AB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨249, 16⟩, ⟨2049, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n55 qr_01_AB_n58
private theorem qr_01_AB_nok59 : qr_01_AB_n59.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 61 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok55 qr_01_AB_nok58
private def qr_01_AB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨689, 64⟩, ⟨95, 8⟩, ⟨123, 8⟩, ⟨2095, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n52 qr_01_AB_n59
private theorem qr_01_AB_nok60 : qr_01_AB_n60.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 29 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok52 qr_01_AB_nok59
private def qr_01_AB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 8⟩, ⟨429, 64⟩, ⟨61, 4⟩, ⟨313, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n45 qr_01_AB_n60
private theorem qr_01_AB_nok61 : qr_01_AB_n61.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 13 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok45 qr_01_AB_nok60
private def qr_01_AB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨753, 64⟩, ⟨101, 8⟩, ⟨243, 16⟩, ⟨1999, 128⟩, ⟨55, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_AB_n30 qr_01_AB_n61
private theorem qr_01_AB_nok62 : qr_01_AB_n62.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := MapTree.allAt_node (by decide +kernel) qr_01_AB_nok30 qr_01_AB_nok61

def qrTree_01_AB : MapTree (QrCertSpec × Nat) := qr_01_AB_n62
theorem qrTree_01_AB_ok : qrTree_01_AB.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := qr_01_AB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
