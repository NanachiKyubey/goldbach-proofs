import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_01_BA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨35, 8⟩, ⟨457, 64⟩, ⟨261, 16⟩, ⟨335, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨151, 12⟩, ⟨725, 48⟩, ⟨147, 8⟩, ⟨61, 3⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨329, 24⟩, ⟨41, 2⟩, ⟨855, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok0 : qr_01_BA_t0.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 128 128 = true := by decide +kernel
private def qr_01_BA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨645, 64⟩, ⟨783, 64⟩, ⟨139, 8⟩, ⟨2507, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨33, 2⟩, ⟨18, 1⟩, ⟨81, 4⟩, ⟨21, 1⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok1 : qr_01_BA_t1.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 192 128 = true := by decide +kernel
private def qr_01_BA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨289, 32⟩, ⟨351, 32⟩, ⟨125, 8⟩, ⟨1127, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t0 qr_01_BA_t1
private theorem qr_01_BA_nok2 : qr_01_BA_n2.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 64 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok0 qr_01_BA_ok1
private def qr_01_BA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨9, 2⟩, ⟨59, 8⟩, ⟨269, 16⟩, ⟨173, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨21, 4⟩, ⟨79, 6⟩, ⟨155, 8⟩, ⟨203, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok3 : qr_01_BA_t3.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 160 128 = true := by decide +kernel
private def qr_01_BA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨141, 8⟩, ⟨439, 24⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨219, 16⟩, ⟨197, 12⟩, ⟨163, 8⟩, ⟨2879, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok4 : qr_01_BA_t4.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 224 128 = true := by decide +kernel
private def qr_01_BA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨127, 8⟩, ⟨2089, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_t3 qr_01_BA_t4
private theorem qr_01_BA_nok5 : qr_01_BA_n5.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 96 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok3 qr_01_BA_ok4
private def qr_01_BA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 8⟩, ⟨429, 64⟩, ⟨247, 16⟩, ⟨79, 4⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n2 qr_01_BA_n5
private theorem qr_01_BA_nok6 : qr_01_BA_n6.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 32 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok2 qr_01_BA_nok5
private def qr_01_BA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨205, 16⟩, ⟨55, 4⟩, ⟨33, 2⟩, ⟨543, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨737, 48⟩, ⟨67, 4⟩, ⟨151, 8⟩, ⟨1879, 96⟩, ⟨67, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨331, 24⟩, ⟨265, 16⟩, ⟨41, 2⟩, ⟨4349, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok7 : qr_01_BA_t7.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 144 128 = true := by decide +kernel
private def qr_01_BA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨199, 16⟩, ⟨55, 4⟩, ⟨141, 8⟩, ⟨601, 32⟩, ⟨37, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨655, 48⟩, ⟨163, 8⟩, ⟨1699, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok8 : qr_01_BA_t8.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 208 128 = true := by decide +kernel
private def qr_01_BA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 4⟩, ⟨221, 32⟩, ⟨63, 4⟩, ⟨323, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t7 qr_01_BA_t8
private theorem qr_01_BA_nok9 : qr_01_BA_n9.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 80 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok7 qr_01_BA_ok8
private def qr_01_BA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨15, 2⟩, ⟨317, 32⟩, ⟨137, 8⟩, ⟨41, 2⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨325, 24⟩, ⟨65, 4⟩, ⟨79, 4⟩, ⟨1049, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok10 : qr_01_BA_t10.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 176 128 = true := by decide +kernel
private def qr_01_BA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨18, 1⟩, ⟨1793, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨33, 2⟩, ⟨18, 1⟩, ⟨163, 8⟩, ⟨169, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok11 : qr_01_BA_t11.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 240 128 = true := by decide +kernel
private def qr_01_BA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 64⟩, ⟨361, 32⟩, ⟨257, 16⟩, ⟨2317, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t10 qr_01_BA_t11
private theorem qr_01_BA_nok12 : qr_01_BA_n12.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 112 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok10 qr_01_BA_ok11
private def qr_01_BA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨31, 2⟩, ⟨255, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n9 qr_01_BA_n12
private theorem qr_01_BA_nok13 : qr_01_BA_n13.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 48 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok9 qr_01_BA_nok12
private def qr_01_BA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨689, 64⟩, ⟨95, 8⟩, ⟨61, 4⟩, ⟨2079, 128⟩, ⟨127, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n6 qr_01_BA_n13
private theorem qr_01_BA_nok14 : qr_01_BA_n14.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 16 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok6 qr_01_BA_nok13
private def qr_01_BA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨611, 64⟩, ⟨371, 32⟩, ⟨131, 8⟩, ⟨2365, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨5, 1⟩, ⟨51, 4⟩, ⟨149, 8⟩, ⟨49, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨33, 2⟩, ⟨18, 1⟩, ⟨41, 2⟩, ⟨85, 4⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok15 : qr_01_BA_t15.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 136 128 = true := by decide +kernel
private def qr_01_BA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨493, 64⟩, ⟨281, 16⟩, ⟨45, 2⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨653, 48⟩, ⟨261, 16⟩, ⟨163, 8⟩, ⟨8629, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok16 : qr_01_BA_t16.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 200 128 = true := by decide +kernel
private def qr_01_BA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨251, 16⟩, ⟨2065, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_t15 qr_01_BA_t16
private theorem qr_01_BA_nok17 : qr_01_BA_n17.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 72 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok15 qr_01_BA_ok16
private def qr_01_BA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨763, 64⟩, ⟨421, 32⟩, ⟨271, 16⟩, ⟨2309, 128⟩, ⟨141, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨769, 48⟩, ⟨35, 2⟩, ⟨39, 2⟩, ⟨1943, 96⟩, ⟨71, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok18 : qr_01_BA_t18.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 168 128 = true := by decide +kernel
private def qr_01_BA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨71, 4⟩, ⟨1769, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨659, 48⟩, ⟨163, 8⟩, ⟨1703, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok19 : qr_01_BA_t19.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 232 128 = true := by decide +kernel
private def qr_01_BA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨69, 16⟩, ⟨225, 32⟩, ⟨255, 16⟩, ⟨655, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t18 qr_01_BA_t19
private theorem qr_01_BA_nok20 : qr_01_BA_n20.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 104 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok18 qr_01_BA_ok19
private def qr_01_BA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨573, 64⟩, ⟨87, 8⟩, ⟨247, 16⟩, ⟨2227, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n17 qr_01_BA_n20
private theorem qr_01_BA_nok21 : qr_01_BA_n21.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 40 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok17 qr_01_BA_nok20
private def qr_01_BA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨311, 32⟩, ⟨189, 16⟩, ⟨133, 8⟩, ⟨1201, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨311, 24⟩, ⟨249, 16⟩, ⟨153, 8⟩, ⟨1015, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨665, 48⟩, ⟨41, 2⟩, ⟨859, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok22 : qr_01_BA_t22.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 152 128 = true := by decide +kernel
private def qr_01_BA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨227, 16⟩, ⟨31, 2⟩, ⟨35, 2⟩, ⟨581, 32⟩, ⟨21, 64⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨131, 8⟩, ⟨143, 8⟩, ⟨163, 8⟩, ⟨169, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok23 : qr_01_BA_t23.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 216 128 = true := by decide +kernel
private def qr_01_BA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨709, 64⟩, ⟨253, 16⟩, ⟨285, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t22 qr_01_BA_t23
private theorem qr_01_BA_nok24 : qr_01_BA_n24.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 88 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok22 qr_01_BA_ok23
private def qr_01_BA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨857, 64⟩, ⟨115, 8⟩, ⟨275, 16⟩, ⟨2263, 128⟩, ⟨63, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨43, 8⟩, ⟨325, 24⟩, ⟨161, 8⟩, ⟨421, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok25 : qr_01_BA_t25.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 184 128 = true := by decide +kernel
private def qr_01_BA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨119, 8⟩, ⟨65, 4⟩, ⟨145, 8⟩, ⟨301, 16⟩, ⟨11, 32⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨331, 24⟩, ⟨265, 16⟩, ⟨163, 8⟩, ⟨4325, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok26 : qr_01_BA_t26.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 248 128 = true := by decide +kernel
private def qr_01_BA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨805, 64⟩, ⟨27, 2⟩, ⟨129, 8⟩, ⟨2123, 128⟩, ⟨59, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_t25 qr_01_BA_t26
private theorem qr_01_BA_nok27 : qr_01_BA_n27.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 120 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok25 qr_01_BA_ok26
private def qr_01_BA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨437, 64⟩, ⟨249, 16⟩, ⟨639, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n24 qr_01_BA_n27
private theorem qr_01_BA_nok28 : qr_01_BA_n28.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 56 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok24 qr_01_BA_nok27
private def qr_01_BA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨245, 16⟩, ⟨63, 4⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n21 qr_01_BA_n28
private theorem qr_01_BA_nok29 : qr_01_BA_n29.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 24 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok21 qr_01_BA_nok28
private def qr_01_BA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨563, 64⟩, ⟨341, 32⟩, ⟨61, 4⟩, ⟨2197, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n14 qr_01_BA_n29
private theorem qr_01_BA_nok30 : qr_01_BA_n30.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 8 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok14 qr_01_BA_nok29
private def qr_01_BA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨203, 16⟩, ⟨109, 8⟩, ⟨261, 16⟩, ⟨537, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨725, 48⟩, ⟨33, 2⟩, ⟨37, 2⟩, ⟨1843, 96⟩, ⟨67, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨659, 48⟩, ⟨395, 24⟩, ⟨41, 2⟩, ⟨4343, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok31 : qr_01_BA_t31.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 132 128 = true := by decide +kernel
private def qr_01_BA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨245, 32⟩, ⟨649, 64⟩, ⟨279, 16⟩, ⟨1339, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨653, 48⟩, ⟨163, 8⟩, ⟨1697, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok32 : qr_01_BA_t32.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 196 128 = true := by decide +kernel
private def qr_01_BA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨437, 64⟩, ⟨251, 16⟩, ⟨643, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t31 qr_01_BA_t32
private theorem qr_01_BA_nok33 : qr_01_BA_n33.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 68 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok31 qr_01_BA_ok32
private def qr_01_BA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨421, 32⟩, ⟨113, 8⟩, ⟨269, 16⟩, ⟨1107, 64⟩, ⟨31, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨79, 6⟩, ⟨379, 24⟩, ⟨39, 2⟩, ⟨517, 24⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok34 : qr_01_BA_t34.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 164 128 = true := by decide +kernel
private def qr_01_BA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨71, 4⟩, ⟨221, 12⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨263, 16⟩, ⟨287, 16⟩, ⟨163, 8⟩, ⟨169, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok35 : qr_01_BA_t35.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 228 128 = true := by decide +kernel
private def qr_01_BA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨147, 16⟩, ⟨715, 64⟩, ⟨127, 8⟩, ⟨573, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t34 qr_01_BA_t35
private theorem qr_01_BA_nok36 : qr_01_BA_n36.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 100 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok34 qr_01_BA_ok35
private def qr_01_BA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨247, 16⟩, ⟨127, 8⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n33 qr_01_BA_n36
private theorem qr_01_BA_nok37 : qr_01_BA_n37.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 36 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok33 qr_01_BA_nok36
private def qr_01_BA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 64⟩, ⟨827, 64⟩, ⟨265, 16⟩, ⟨2259, 128⟩, ⟨139, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨311, 24⟩, ⟨19, 1⟩, ⟨399, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨797, 48⟩, ⟨145, 8⟩, ⟨41, 2⟩, ⟨2041, 96⟩, ⟨73, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok38 : qr_01_BA_t38.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 148 128 = true := by decide +kernel
private def qr_01_BA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨227, 16⟩, ⟨31, 2⟩, ⟨139, 8⟩, ⟨577, 32⟩, ⟨21, 64⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨655, 48⟩, ⟨131, 8⟩, ⟨163, 8⟩, ⟨8633, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok39 : qr_01_BA_t39.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 212 128 = true := by decide +kernel
private def qr_01_BA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨63, 4⟩, ⟨2073, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_t38 qr_01_BA_t39
private theorem qr_01_BA_nok40 : qr_01_BA_n40.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 84 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok38 qr_01_BA_ok39
private def qr_01_BA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 8⟩, ⟨483, 64⟩, ⟨275, 16⟩, ⟨353, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨71, 4⟩, ⟨159, 8⟩, ⟨165, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok41 : qr_01_BA_t41.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 180 128 = true := by decide +kernel
private def qr_01_BA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨119, 8⟩, ⟨65, 4⟩, ⟨18, 1⟩, ⟨299, 16⟩, ⟨11, 32⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨163, 8⟩, ⟨853, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok42 : qr_01_BA_t42.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 244 128 = true := by decide +kernel
private def qr_01_BA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨69, 16⟩, ⟨113, 16⟩, ⟨129, 8⟩, ⟨663, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t41 qr_01_BA_t42
private theorem qr_01_BA_nok43 : qr_01_BA_n43.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 116 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok41 qr_01_BA_ok42
private def qr_01_BA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨573, 64⟩, ⟨87, 8⟩, ⟨249, 16⟩, ⟨2243, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n40 qr_01_BA_n43
private theorem qr_01_BA_nok44 : qr_01_BA_n44.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 52 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok40 qr_01_BA_nok43
private def qr_01_BA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 8⟩, ⟨429, 64⟩, ⟨245, 16⟩, ⟨157, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n37 qr_01_BA_n44
private theorem qr_01_BA_nok45 : qr_01_BA_n45.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 20 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok37 qr_01_BA_nok44
private def qr_01_BA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨71, 16⟩, ⟨231, 32⟩, ⟨33, 2⟩, ⟨677, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨51, 4⟩, ⟨46, 3⟩, ⟨75, 4⟩, ⟨83, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨41, 2⟩, ⟨857, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok46 : qr_01_BA_t46.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 140 128 = true := by decide +kernel
private def qr_01_BA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨109, 8⟩, ⟨117, 8⟩, ⟨281, 16⟩, ⟨289, 16⟩, ⟨1, 4⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨49, 3⟩, ⟨285, 16⟩, ⟨163, 8⟩, ⟨2027, 96⟩, ⟨71, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok47 : qr_01_BA_t47.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 204 128 = true := by decide +kernel
private def qr_01_BA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨145, 16⟩, ⟨703, 64⟩, ⟨63, 4⟩, ⟨567, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t46 qr_01_BA_t47
private theorem qr_01_BA_nok48 : qr_01_BA_n48.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 76 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok46 qr_01_BA_ok47
private def qr_01_BA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨633, 64⟩, ⟨769, 64⟩, ⟨17, 1⟩, ⟨2455, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨21, 4⟩, ⟨40, 3⟩, ⟨79, 4⟩, ⟨207, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok49 : qr_01_BA_t49.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 172 128 = true := by decide +kernel
private def qr_01_BA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨703, 48⟩, ⟨16, 1⟩, ⟨143, 8⟩, ⟨1781, 96⟩, ⟨65, 192⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨659, 48⟩, ⟨791, 48⟩, ⟨163, 8⟩, ⟨8641, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok50 : qr_01_BA_t50.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 236 128 = true := by decide +kernel
private def qr_01_BA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨399, 32⟩, ⟨107, 8⟩, ⟨255, 16⟩, ⟨1049, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_t49 qr_01_BA_t50
private theorem qr_01_BA_nok51 : qr_01_BA_n51.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 108 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok49 qr_01_BA_ok50
private def qr_01_BA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨217, 32⟩, ⟨31, 2⟩, ⟨635, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n48 qr_01_BA_n51
private theorem qr_01_BA_nok52 : qr_01_BA_n52.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 44 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok48 qr_01_BA_nok51
private def qr_01_BA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨235, 32⟩, ⟨311, 32⟩, ⟨67, 4⟩, ⟨1285, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨17, 1⟩, ⟨77, 4⟩, ⟨639, 32⟩, ⟨23, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨659, 48⟩, ⟨395, 24⟩, ⟨165, 8⟩, ⟨4367, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BA_ok53 : qr_01_BA_t53.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 156 128 = true := by decide +kernel
private def qr_01_BA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨173, 12⟩, ⟨63, 4⟩, ⟨35, 2⟩, ⟨109, 6⟩, ⟨1, 3⟩, ⟨1, 40⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨219, 16⟩, ⟨163, 8⟩, ⟨1701, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok54 : qr_01_BA_t54.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 220 128 = true := by decide +kernel
private def qr_01_BA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 4⟩, ⟨221, 32⟩, ⟨127, 8⟩, ⟨325, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t53 qr_01_BA_t54
private theorem qr_01_BA_nok55 : qr_01_BA_n55.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 92 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok53 qr_01_BA_ok54
private def qr_01_BA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨391, 32⟩, ⟨27, 2⟩, ⟨69, 4⟩, ⟨1177, 64⟩, ⟨73, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨219, 16⟩, ⟨791, 48⟩, ⟨161, 8⟩, ⟨713, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok56 : qr_01_BA_t56.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 188 128 = true := by decide +kernel
private def qr_01_BA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨39, 8⟩, ⟨99, 8⟩, ⟨147, 8⟩, ⟨385, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨131, 8⟩, ⟨143, 8⟩, ⟨41, 2⟩, ⟨85, 4⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BA_ok57 : qr_01_BA_t57.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 252 128 = true := by decide +kernel
private def qr_01_BA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨605, 64⟩, ⟨735, 64⟩, ⟨259, 16⟩, ⟨2339, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_t56 qr_01_BA_t57
private theorem qr_01_BA_nok58 : qr_01_BA_n58.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 124 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_ok56 qr_01_BA_ok57
private def qr_01_BA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨249, 16⟩, ⟨2049, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n55 qr_01_BA_n58
private theorem qr_01_BA_nok59 : qr_01_BA_n59.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 60 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok55 qr_01_BA_nok58
private def qr_01_BA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨567, 64⟩, ⟨689, 64⟩, ⟨123, 8⟩, ⟨2217, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n52 qr_01_BA_n59
private theorem qr_01_BA_nok60 : qr_01_BA_n60.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 28 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok52 qr_01_BA_nok59
private def qr_01_BA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨753, 64⟩, ⟨101, 8⟩, ⟨61, 4⟩, ⟨2007, 128⟩, ⟨55, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BA_n45 qr_01_BA_n60
private theorem qr_01_BA_nok61 : qr_01_BA_n61.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 12 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok45 qr_01_BA_nok60
private def qr_01_BA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨753, 64⟩, ⟨101, 8⟩, ⟨243, 16⟩, ⟨1999, 128⟩, ⟨55, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BA_n30 qr_01_BA_n61
private theorem qr_01_BA_nok62 : qr_01_BA_n62.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := MapTree.allAt_node (by decide +kernel) qr_01_BA_nok30 qr_01_BA_nok61

def qrTree_01_BA : MapTree (QrCertSpec × Nat) := qr_01_BA_n62
theorem qrTree_01_BA_ok : qrTree_01_BA.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := qr_01_BA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
