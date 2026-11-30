import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_01_BB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨605, 64⟩, ⟨735, 64⟩, ⟨261, 16⟩, ⟨2355, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨5, 1⟩, ⟨151, 12⟩, ⟨37, 2⟩, ⟨97, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨263, 16⟩, ⟨287, 16⟩, ⟨41, 2⟩, ⟨85, 4⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok0 : qr_01_BB_t0.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 130 128 = true := by decide +kernel
private def qr_01_BB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨865, 64⟩, ⟨29, 2⟩, ⟨139, 8⟩, ⟨2287, 128⟩, ⟨63, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨163, 12⟩, ⟨391, 24⟩, ⟨163, 8⟩, ⟨8627, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok1 : qr_01_BB_t1.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 194 128 = true := by decide +kernel
private def qr_01_BB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨775, 64⟩, ⟨13, 1⟩, ⟨125, 8⟩, ⟨2057, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t0 qr_01_BB_t1
private theorem qr_01_BB_nok2 : qr_01_BB_n2.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 66 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok0 qr_01_BB_ok1
private def qr_01_BB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨313, 32⟩, ⟨381, 32⟩, ⟨269, 16⟩, ⟨1215, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨379, 24⟩, ⟨69, 4⟩, ⟨155, 8⟩, ⟨965, 48⟩, ⟨35, 96⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok3 : qr_01_BB_t3.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 162 128 = true := by decide +kernel
private def qr_01_BB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨12, 1⟩, ⟨71, 4⟩, ⟨93, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨329, 24⟩, ⟨163, 8⟩, ⟨851, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok4 : qr_01_BB_t4.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 226 128 = true := by decide +kernel
private def qr_01_BB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 4⟩, ⟨111, 16⟩, ⟨127, 8⟩, ⟨163, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t3 qr_01_BB_t4
private theorem qr_01_BB_nok5 : qr_01_BB_n5.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 98 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok3 qr_01_BB_ok4
private def qr_01_BB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨567, 64⟩, ⟨689, 64⟩, ⟨247, 16⟩, ⟨2225, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n2 qr_01_BB_n5
private theorem qr_01_BB_nok6 : qr_01_BB_n6.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 34 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok2 qr_01_BB_nok5
private def qr_01_BB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨465, 64⟩, ⟨77, 8⟩, ⟨265, 16⟩, ⟨2543, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨311, 24⟩, ⟨249, 16⟩, ⟨151, 8⟩, ⟨1003, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨221, 16⟩, ⟨41, 2⟩, ⟨429, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok7 : qr_01_BB_t7.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 146 128 = true := by decide +kernel
private def qr_01_BB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 8⟩, ⟨283, 24⟩, ⟨139, 8⟩, ⟨365, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨785, 48⟩, ⟨571, 32⟩, ⟨163, 8⟩, ⟨4055, 192⟩, ⟨143, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok8 : qr_01_BB_t8.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 210 128 = true := by decide +kernel
private def qr_01_BB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨709, 64⟩, ⟨63, 4⟩, ⟨71, 4⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t7 qr_01_BB_t8
private theorem qr_01_BB_nok9 : qr_01_BB_n9.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 82 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok7 qr_01_BB_ok8
private def qr_01_BB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨385, 32⟩, ⟨425, 32⟩, ⟨137, 8⟩, ⟨1167, 64⟩, ⟨71, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨43, 8⟩, ⟨325, 24⟩, ⟨159, 8⟩, ⟨417, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok10 : qr_01_BB_t10.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 178 128 = true := by decide +kernel
private def qr_01_BB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨39, 8⟩, ⟨99, 8⟩, ⟨18, 1⟩, ⟨379, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨55, 4⟩, ⟨793, 48⟩, ⟨163, 8⟩, ⟨1441, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok11 : qr_01_BB_t11.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 242 128 = true := by decide +kernel
private def qr_01_BB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨399, 32⟩, ⟨107, 8⟩, ⟨257, 16⟩, ⟨1057, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t10 qr_01_BB_t11
private theorem qr_01_BB_nok12 : qr_01_BB_n12.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 114 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok10 qr_01_BB_ok11
private def qr_01_BB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨217, 32⟩, ⟨249, 16⟩, ⟨637, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n9 qr_01_BB_n12
private theorem qr_01_BB_nok13 : qr_01_BB_n13.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 50 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok9 qr_01_BB_nok12
private def qr_01_BB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨61, 4⟩, ⟨251, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_n6 qr_01_BB_n13
private theorem qr_01_BB_nok14 : qr_01_BB_n14.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 18 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok6 qr_01_BB_nok13
private def qr_01_BB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨205, 16⟩, ⟨55, 4⟩, ⟨131, 8⟩, ⟨539, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, false, false⟩, 25)) (MapTree.node (some (⟨⟨46, 3⟩, ⟨67, 4⟩, ⟨149, 8⟩, ⟨58, 3⟩, ⟨17, 48⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨55, 4⟩, ⟨793, 48⟩, ⟨41, 2⟩, ⟨1449, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok15 : qr_01_BB_t15.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 138 128 = true := by decide +kernel
private def qr_01_BB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨651, 64⟩, ⟨395, 32⟩, ⟨281, 16⟩, ⟨2533, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨109, 8⟩, ⟨163, 8⟩, ⟨849, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok16 : qr_01_BB_t16.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 202 128 = true := by decide +kernel
private def qr_01_BB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 4⟩, ⟨55, 8⟩, ⟨63, 4⟩, ⟨161, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t15 qr_01_BB_t16
private theorem qr_01_BB_nok17 : qr_01_BB_n17.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 74 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok15 qr_01_BB_ok16
private def qr_01_BB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨73, 16⟩, ⟨239, 32⟩, ⟨17, 1⟩, ⟨699, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨40, 3⟩, ⟨769, 48⟩, ⟨157, 8⟩, ⟨521, 24⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok18 : qr_01_BB_t18.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 170 128 = true := by decide +kernel
private def qr_01_BB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨73, 6⟩, ⟨143, 8⟩, ⟨47, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨395, 24⟩, ⟨575, 32⟩, ⟨163, 8⟩, ⟨4057, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok19 : qr_01_BB_t19.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 234 128 = true := by decide +kernel
private def qr_01_BB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 64⟩, ⟨361, 32⟩, ⟨255, 16⟩, ⟨2301, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t18 qr_01_BB_t19
private theorem qr_01_BB_nok20 : qr_01_BB_n20.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 106 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok18 qr_01_BB_ok19
private def qr_01_BB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨247, 16⟩, ⟨127, 8⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_n17 qr_01_BB_n20
private theorem qr_01_BB_nok21 : qr_01_BB_n21.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 42 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok17 qr_01_BB_nok20
private def qr_01_BB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨835, 64⟩, ⟨14, 1⟩, ⟨133, 8⟩, ⟨2189, 128⟩, ⟨61, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨311, 24⟩, ⟨77, 4⟩, ⟨403, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨799, 48⟩, ⟨291, 16⟩, ⟨41, 2⟩, ⟨1021, 48⟩, ⟨37, 96⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok22 : qr_01_BB_t22.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 154 128 = true := by decide +kernel
private def qr_01_BB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨12, 1⟩, ⟨35, 2⟩, ⟨23, 1⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨41, 3⟩, ⟨787, 48⟩, ⟨163, 8⟩, ⟨8635, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok23 : qr_01_BB_t23.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 218 128 = true := by decide +kernel
private def qr_01_BB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨783, 64⟩, ⟨105, 8⟩, ⟨253, 16⟩, ⟨2081, 128⟩, ⟨57, 256⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t22 qr_01_BB_t23
private theorem qr_01_BB_nok24 : qr_01_BB_n24.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 90 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok22 qr_01_BB_ok23
private def qr_01_BB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨485, 64⟩, ⟨643, 64⟩, ⟨69, 4⟩, ⟨2651, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨71, 4⟩, ⟨161, 8⟩, ⟨167, 8⟩, ⟨3, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok25 : qr_01_BB_t25.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 186 128 = true := by decide +kernel
private def qr_01_BB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨99, 8⟩, ⟨119, 8⟩, ⟨73, 4⟩, ⟨323, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨41, 3⟩, ⟨41, 2⟩, ⟨427, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok26 : qr_01_BB_t26.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 250 128 = true := by decide +kernel
private def qr_01_BB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨35, 8⟩, ⟨457, 64⟩, ⟨259, 16⟩, ⟨333, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t25 qr_01_BB_t26
private theorem qr_01_BB_nok27 : qr_01_BB_n27.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 122 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok25 qr_01_BB_ok26
private def qr_01_BB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨289, 32⟩, ⟨351, 32⟩, ⟨249, 16⟩, ⟨1123, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n24 qr_01_BB_n27
private theorem qr_01_BB_nok28 : qr_01_BB_n28.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 58 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok24 qr_01_BB_nok27
private def qr_01_BB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 8⟩, ⟨429, 64⟩, ⟨123, 8⟩, ⟨315, 16⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n21 qr_01_BB_n28
private theorem qr_01_BB_nok29 : qr_01_BB_n29.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 26 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok21 qr_01_BB_nok28
private def qr_01_BB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨341, 32⟩, ⟨753, 64⟩, ⟨61, 4⟩, ⟨1039, 64⟩, ⟨63, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n14 qr_01_BB_n29
private theorem qr_01_BB_nok30 : qr_01_BB_n30.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 10 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok14 qr_01_BB_nok29
private def qr_01_BB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨71, 16⟩, ⟨231, 32⟩, ⟨131, 8⟩, ⟨673, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨151, 12⟩, ⟨725, 48⟩, ⟨149, 8⟩, ⟨247, 12⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨41, 2⟩, ⟨107, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok31 : qr_01_BB_t31.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 134 128 = true := by decide +kernel
private def qr_01_BB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨789, 64⟩, ⟨109, 8⟩, ⟨279, 16⟩, ⟨2379, 128⟩, ⟨147, 256⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨391, 24⟩, ⟨569, 32⟩, ⟨163, 8⟩, ⟨4055, 192⟩, ⟨143, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok32 : qr_01_BB_t32.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 198 128 = true := by decide +kernel
private def qr_01_BB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨289, 32⟩, ⟨351, 32⟩, ⟨251, 16⟩, ⟨1131, 64⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t31 qr_01_BB_t32
private theorem qr_01_BB_nok33 : qr_01_BB_n33.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 70 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok31 qr_01_BB_ok32
private def qr_01_BB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨475, 64⟩, ⟨157, 16⟩, ⟨271, 16⟩, ⟨2597, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨21, 4⟩, ⟨40, 3⟩, ⟨39, 2⟩, ⟨205, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok34 : qr_01_BB_t34.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 166 128 = true := by decide +kernel
private def qr_01_BB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨73, 6⟩, ⟨71, 4⟩, ⟨187, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨329, 24⟩, ⟨395, 24⟩, ⟨163, 8⟩, ⟨8639, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok35 : qr_01_BB_t35.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 230 128 = true := by decide +kernel
private def qr_01_BB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨395, 32⟩, ⟨53, 4⟩, ⟨127, 8⟩, ⟨1045, 64⟩, ⟨29, 128⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t34 qr_01_BB_t35
private theorem qr_01_BB_nok36 : qr_01_BB_n36.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 102 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok34 qr_01_BB_ok35
private def qr_01_BB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨217, 32⟩, ⟨247, 16⟩, ⟨633, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n33 qr_01_BB_n36
private theorem qr_01_BB_nok37 : qr_01_BB_n37.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 38 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok33 qr_01_BB_nok36
private def qr_01_BB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨9, 2⟩, ⟨235, 32⟩, ⟨133, 8⟩, ⟨171, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨17, 1⟩, ⟨19, 1⟩, ⟨631, 32⟩, ⟨23, 64⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨83, 6⟩, ⟨133, 8⟩, ⟨41, 2⟩, ⟨4351, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok38 : qr_01_BB_t38.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 150 128 = true := by decide +kernel
private def qr_01_BB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 8⟩, ⟨283, 24⟩, ⟨35, 2⟩, ⟨367, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨41, 3⟩, ⟨163, 8⟩, ⟨425, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok39 : qr_01_BB_t39.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 214 128 = true := by decide +kernel
private def qr_01_BB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨17, 4⟩, ⟨221, 32⟩, ⟨253, 16⟩, ⟨81, 4⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t38 qr_01_BB_t39
private theorem qr_01_BB_nok40 : qr_01_BB_n40.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 86 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok38 qr_01_BB_ok39
private def qr_01_BB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨639, 64⟩, ⟨97, 8⟩, ⟨275, 16⟩, ⟨2481, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨325, 24⟩, ⟨65, 4⟩, ⟨20, 1⟩, ⟨1061, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok41 : qr_01_BB_t41.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 182 128 = true := by decide +kernel
private def qr_01_BB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨39, 8⟩, ⟨99, 8⟩, ⟨145, 8⟩, ⟨381, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨397, 24⟩, ⟨289, 16⟩, ⟨163, 8⟩, ⟨2029, 96⟩, ⟨73, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok42 : qr_01_BB_t42.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 246 128 = true := by decide +kernel
private def qr_01_BB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨599, 64⟩, ⟨91, 8⟩, ⟨129, 8⟩, ⟨2329, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t41 qr_01_BB_t42
private theorem qr_01_BB_nok43 : qr_01_BB_n43.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 118 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok41 qr_01_BB_ok42
private def qr_01_BB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨12, 1⟩, ⟨103, 8⟩, ⟨249, 16⟩, ⟨16, 1⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_n40 qr_01_BB_n43
private theorem qr_01_BB_nok44 : qr_01_BB_n44.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 54 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok40 qr_01_BB_nok43
private def qr_01_BB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨567, 64⟩, ⟨689, 64⟩, ⟨245, 16⟩, ⟨2209, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n37 qr_01_BB_n44
private theorem qr_01_BB_nok45 : qr_01_BB_n45.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 22 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok37 qr_01_BB_nok44
private def qr_01_BB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨611, 64⟩, ⟨371, 32⟩, ⟨33, 2⟩, ⟨2381, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨41, 8⟩, ⟨307, 24⟩, ⟨151, 8⟩, ⟨395, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨397, 24⟩, ⟨289, 16⟩, ⟨41, 2⟩, ⟨2041, 96⟩, ⟨73, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_01_BB_ok46 : qr_01_BB_t46.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 142 128 = true := by decide +kernel
private def qr_01_BB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 4⟩, ⟨41, 4⟩, ⟨141, 8⟩, ⟨169, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨109, 8⟩, ⟨49, 3⟩, ⟨163, 8⟩, ⟨2877, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok47 : qr_01_BB_t47.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 206 128 = true := by decide +kernel
private def qr_01_BB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨97, 8⟩, ⟨13, 1⟩, ⟨63, 4⟩, ⟨259, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t46 qr_01_BB_t47
private theorem qr_01_BB_nok48 : qr_01_BB_n48.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 78 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok46 qr_01_BB_ok47
private def qr_01_BB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨425, 32⟩, ⟨57, 4⟩, ⟨17, 1⟩, ⟨1119, 64⟩, ⟨31, 128⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨769, 48⟩, ⟨35, 2⟩, ⟨79, 4⟩, ⟨1967, 96⟩, ⟨71, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok49 : qr_01_BB_t49.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 174 128 = true := by decide +kernel
private def qr_01_BB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨39, 8⟩, ⟨293, 24⟩, ⟨18, 1⟩, ⟨377, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨163, 8⟩, ⟨213, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok50 : qr_01_BB_t50.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 238 128 = true := by decide +kernel
private def qr_01_BB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨69, 16⟩, ⟨225, 32⟩, ⟨257, 16⟩, ⟨659, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t49 qr_01_BB_t50
private theorem qr_01_BB_nok51 : qr_01_BB_n51.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 110 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok49 qr_01_BB_ok50
private def qr_01_BB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨573, 64⟩, ⟨87, 8⟩, ⟨31, 2⟩, ⟨2235, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n48 qr_01_BB_n51
private theorem qr_01_BB_nok52 : qr_01_BB_n52.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 46 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok48 qr_01_BB_nok51
private def qr_01_BB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨189, 16⟩, ⟨835, 64⟩, ⟨67, 4⟩, ⟨571, 32⟩, ⟨35, 64⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨105, 8⟩, ⟨379, 24⟩, ⟨77, 4⟩, ⟨341, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok53 : qr_01_BB_t53.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 158 128 = true := by decide +kernel
private def qr_01_BB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 4⟩, ⟨12, 1⟩, ⟨141, 8⟩, ⟨185, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨197, 12⟩, ⟨573, 32⟩, ⟨163, 8⟩, ⟨4055, 192⟩, ⟨143, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok54 : qr_01_BB_t54.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 222 128 = true := by decide +kernel
private def qr_01_BB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨709, 64⟩, ⟨127, 8⟩, ⟨143, 8⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_t53 qr_01_BB_t54
private theorem qr_01_BB_nok55 : qr_01_BB_n55.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 94 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok53 qr_01_BB_ok54
private def qr_01_BB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 16⟩, ⟨61, 8⟩, ⟨139, 8⟩, ⟨713, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨81, 4⟩, ⟨53, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok56 : qr_01_BB_t56.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 190 128 = true := by decide +kernel
private def qr_01_BB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨119, 8⟩, ⟨65, 4⟩, ⟨147, 8⟩, ⟨305, 16⟩, ⟨11, 32⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨219, 16⟩, ⟨197, 12⟩, ⟨41, 2⟩, ⟨1447, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_01_BB_ok57 : qr_01_BB_t57.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 254 128 = true := by decide +kernel
private def qr_01_BB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨203, 16⟩, ⟨109, 8⟩, ⟨259, 16⟩, ⟨533, 32⟩, ⟨15, 64⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_t56 qr_01_BB_t57
private theorem qr_01_BB_nok58 : qr_01_BB_n58.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 126 64 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_ok56 qr_01_BB_ok57
private def qr_01_BB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨67, 16⟩, ⟨437, 64⟩, ⟨125, 8⟩, ⟨641, 32⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n55 qr_01_BB_n58
private theorem qr_01_BB_nok59 : qr_01_BB_n59.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 62 32 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok55 qr_01_BB_nok58
private def qr_01_BB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨95, 8⟩, ⟨51, 4⟩, ⟨123, 8⟩, ⟨253, 16⟩, ⟨7, 32⟩, ⟨1, 100⟩, true, false, false⟩, 25)) qr_01_BB_n52 qr_01_BB_n59
private theorem qr_01_BB_nok60 : qr_01_BB_n60.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 30 16 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok52 qr_01_BB_nok59
private def qr_01_BB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨429, 64⟩, ⟨567, 64⟩, ⟨61, 4⟩, ⟨2339, 128⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n45 qr_01_BB_n60
private theorem qr_01_BB_nok61 : qr_01_BB_n61.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 14 8 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok45 qr_01_BB_nok60
private def qr_01_BB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 8⟩, ⟨427, 64⟩, ⟨61, 4⟩, ⟨39, 2⟩, ⟨4, 5⟩, ⟨1, 100⟩, true, true, true⟩, 217)) qr_01_BB_n30 qr_01_BB_n61
private theorem qr_01_BB_nok62 : qr_01_BB_n62.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := MapTree.allAt_node (by decide +kernel) qr_01_BB_nok30 qr_01_BB_nok61

def qrTree_01_BB : MapTree (QrCertSpec × Nat) := qr_01_BB_n62
theorem qrTree_01_BB_ok : qrTree_01_BB.allAt (fun idx p => match chunk01.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := qr_01_BB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
