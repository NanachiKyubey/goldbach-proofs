import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_03_BB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨151, 12⟩, ⟨255, 16⟩, ⟨21, 1⟩, ⟨4603, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨20313, 1600⟩, ⟨85, 4⟩, ⟨1779, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨163, 10⟩, ⟨303, 16⟩, ⟨87, 4⟩, ⟨3691, 160⟩, ⟨211, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BB_ok0 : qr_03_BB_t0.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 130 128 = true := by decide +kernel
private def qr_03_BB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1277, 80⟩, ⟨1187, 64⟩, ⟨85, 4⟩, ⟨14427, 640⟩, ⟨827, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨613, 48⟩, ⟨97, 6⟩, ⟨43, 2⟩, ⟨4705, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok1 : qr_03_BB_t1.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 194 128 = true := by decide +kernel
private def qr_03_BB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨299, 24⟩, ⟨167, 8⟩, ⟨1749, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t0 qr_03_BB_t1
private theorem qr_03_BB_nok2 : qr_03_BB_n2.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 66 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok0 qr_03_BB_ok1
private def qr_03_BB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨101, 8⟩, ⟨169, 8⟩, ⟨221, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨257, 16⟩, ⟨299, 16⟩, ⟨171, 8⟩, ⟨363, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok3 : qr_03_BB_t3.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 162 128 = true := by decide +kernel
private def qr_03_BB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨16191, 1280⟩, ⟨513, 32⟩, ⟨85, 4⟩, ⟨62059, 2560⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨1027, 80⟩, ⟨173, 8⟩, ⟨451, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok4 : qr_03_BB_t4.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 226 128 = true := by decide +kernel
private def qr_03_BB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨1167, 64⟩, ⟨21, 1⟩, ⟨8549, 384⟩, ⟨485, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t3 qr_03_BB_t4
private theorem qr_03_BB_nok5 : qr_03_BB_n5.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 98 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok3 qr_03_BB_ok4
private def qr_03_BB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨167, 8⟩, ⟨18299, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n2 qr_03_BB_n5
private theorem qr_03_BB_nok6 : qr_03_BB_n6.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 34 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok2 qr_03_BB_nok5
private def qr_03_BB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨127, 8⟩, ⟨295, 16⟩, ⟨169, 8⟩, ⟨717, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨151, 12⟩, ⟨255, 16⟩, ⟨171, 8⟩, ⟨4675, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok7 : qr_03_BB_t7.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 146 128 = true := by decide +kernel
private def qr_03_BB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨4041, 320⟩, ⟨85, 4⟩, ⟨1775, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨391, 24⟩, ⟨303, 16⟩, ⟨43, 2⟩, ⟨2191, 96⟩, ⟨127, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok8 : qr_03_BB_t8.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 210 128 = true := by decide +kernel
private def qr_03_BB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨47, 3⟩, ⟨21, 1⟩, ⟨18355, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t7 qr_03_BB_t8
private theorem qr_03_BB_nok9 : qr_03_BB_n9.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 82 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok7 qr_03_BB_ok8
private def qr_03_BB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80523, 6400⟩, ⟨2549, 160⟩, ⟨85, 4⟩, ⟨309927, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨77, 6⟩, ⟨171, 8⟩, ⟨447, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok10 : qr_03_BB_t10.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 178 128 = true := by decide +kernel
private def qr_03_BB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨257, 16⟩, ⟨1195, 64⟩, ⟨85, 4⟩, ⟨2887, 128⟩, ⟨167, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨827, 64⟩, ⟨131, 8⟩, ⟨173, 8⟩, ⟨3159, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok11 : qr_03_BB_t11.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 242 128 = true := by decide +kernel
private def qr_03_BB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨25, 2⟩, ⟨21, 1⟩, ⟨219, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t10 qr_03_BB_t11
private theorem qr_03_BB_nok12 : qr_03_BB_n12.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 114 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok10 qr_03_BB_ok11
private def qr_03_BB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨757, 48⟩, ⟨1175, 64⟩, ⟨167, 8⟩, ⟨8513, 384⟩, ⟨497, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n9 qr_03_BB_n12
private theorem qr_03_BB_nok13 : qr_03_BB_n13.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 50 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok9 qr_03_BB_nok12
private def qr_03_BB_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨167, 8⟩, ⟨1745, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n6 qr_03_BB_n13
private theorem qr_03_BB_nok14 : qr_03_BB_n14.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 18 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok6 qr_03_BB_nok13
private def qr_03_BB_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨25, 2⟩, ⟨169, 8⟩, ⟨55, 2⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨1289, 80⟩, ⟨1199, 64⟩, ⟨85, 4⟩, ⟨14439, 640⟩, ⟨839, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨827, 64⟩, ⟨131, 8⟩, ⟨87, 4⟩, ⟨3175, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BB_ok15 : qr_03_BB_t15.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 138 128 = true := by decide +kernel
private def qr_03_BB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80739, 6400⟩, ⟨2557, 160⟩, ⟨85, 4⟩, ⟨310111, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨77, 6⟩, ⟨43, 2⟩, ⟨449, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok16 : qr_03_BB_t16.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 202 128 = true := by decide +kernel
private def qr_03_BB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨761, 48⟩, ⟨1179, 64⟩, ⟨167, 8⟩, ⟨8509, 384⟩, ⟨493, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t15 qr_03_BB_t16
private theorem qr_03_BB_nok17 : qr_03_BB_n17.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 74 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok15 qr_03_BB_ok16
private def qr_03_BB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨127, 8⟩, ⟨295, 16⟩, ⟨85, 4⟩, ⟨721, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨613, 48⟩, ⟨97, 6⟩, ⟨171, 8⟩, ⟨4681, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok18 : qr_03_BB_t18.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 170 128 = true := by decide +kernel
private def qr_03_BB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨20259, 1600⟩, ⟨85, 4⟩, ⟨1777, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨163, 10⟩, ⟨303, 16⟩, ⟨173, 8⟩, ⟨3671, 160⟩, ⟨211, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok19 : qr_03_BB_t19.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 234 128 = true := by decide +kernel
private def qr_03_BB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨63, 4⟩, ⟨21, 1⟩, ⟨4591, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t18 qr_03_BB_t19
private theorem qr_03_BB_nok20 : qr_03_BB_n20.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 106 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok18 qr_03_BB_ok19
private def qr_03_BB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨167, 8⟩, ⟨1747, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n17 qr_03_BB_n20
private theorem qr_03_BB_nok21 : qr_03_BB_n21.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 42 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok17 qr_03_BB_nok20
private def qr_03_BB_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨151, 12⟩, ⟨255, 16⟩, ⟨169, 8⟩, ⟨4627, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨101, 8⟩, ⟨171, 8⟩, ⟨223, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok22 : qr_03_BB_t22.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 154 128 = true := by decide +kernel
private def qr_03_BB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1281, 80⟩, ⟨1191, 64⟩, ⟨85, 4⟩, ⟨14431, 640⟩, ⟨831, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20459, 1600⟩, ⟨647, 40⟩, ⟨173, 8⟩, ⟨78791, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok23 : qr_03_BB_t23.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 218 128 = true := by decide +kernel
private def qr_03_BB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨149, 12⟩, ⟨21, 1⟩, ⟨1747, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t22 qr_03_BB_t23
private theorem qr_03_BB_nok24 : qr_03_BB_n24.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 90 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok22 qr_03_BB_ok23
private def qr_03_BB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨20151, 1600⟩, ⟨85, 4⟩, ⟨1773, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨193, 12⟩, ⟨299, 16⟩, ⟨43, 2⟩, ⟨2189, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok25 : qr_03_BB_t25.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 186 128 = true := by decide +kernel
private def qr_03_BB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨81171, 6400⟩, ⟨2573, 160⟩, ⟨85, 4⟩, ⟨310479, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨1027, 80⟩, ⟨87, 4⟩, ⟨453, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok26 : qr_03_BB_t26.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 250 128 = true := by decide +kernel
private def qr_03_BB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨127, 8⟩, ⟨295, 16⟩, ⟨21, 1⟩, ⟨713, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t25 qr_03_BB_t26
private theorem qr_03_BB_nok27 : qr_03_BB_n27.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 122 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok25 qr_03_BB_ok26
private def qr_03_BB_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨379, 24⟩, ⟨167, 8⟩, ⟨6105, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n24 qr_03_BB_n27
private theorem qr_03_BB_nok28 : qr_03_BB_n28.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 58 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok24 qr_03_BB_nok27
private def qr_03_BB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨755, 48⟩, ⟨1171, 64⟩, ⟨167, 8⟩, ⟨8509, 384⟩, ⟨493, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n21 qr_03_BB_n28
private theorem qr_03_BB_nok29 : qr_03_BB_n29.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 26 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok21 qr_03_BB_nok28
private def qr_03_BB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨99, 8⟩, ⟨251, 16⟩, ⟨167, 8⟩, ⟨6097, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n14 qr_03_BB_n29
private theorem qr_03_BB_nok30 : qr_03_BB_n30.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 10 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok14 qr_03_BB_nok29
private def qr_03_BB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨757, 48⟩, ⟨293, 16⟩, ⟨169, 8⟩, ⟨1075, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨81279, 6400⟩, ⟨2577, 160⟩, ⟨85, 4⟩, ⟨310571, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨23, 4⟩, ⟨2581, 200⟩, ⟨87, 4⟩, ⟨227, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BB_ok31 : qr_03_BB_t31.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 134 128 = true := by decide +kernel
private def qr_03_BB_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨10089, 800⟩, ⟨85, 4⟩, ⟨887, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨259, 16⟩, ⟨301, 16⟩, ⟨43, 2⟩, ⟨365, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok32 : qr_03_BB_t32.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 198 128 = true := by decide +kernel
private def qr_03_BB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨253, 16⟩, ⟨167, 8⟩, ⟨18319, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t31 qr_03_BB_t32
private theorem qr_03_BB_nok33 : qr_03_BB_n33.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 70 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok31 qr_03_BB_ok32
private def qr_03_BB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨607, 48⟩, ⟨385, 24⟩, ⟨169, 8⟩, ⟨4633, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨305, 24⟩, ⟨171, 8⟩, ⟨447, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok34 : qr_03_BB_t34.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 166 128 = true := by decide +kernel
private def qr_03_BB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1283, 80⟩, ⟨1193, 64⟩, ⟨85, 4⟩, ⟨14433, 640⟩, ⟨833, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20567, 1600⟩, ⟨651, 40⟩, ⟨173, 8⟩, ⟨78883, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok35 : qr_03_BB_t35.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 230 128 = true := by decide +kernel
private def qr_03_BB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨199, 16⟩, ⟨21, 1⟩, ⟨437, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t34 qr_03_BB_t35
private theorem qr_03_BB_nok36 : qr_03_BB_n36.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 102 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok34 qr_03_BB_ok35
private def qr_03_BB_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨63, 4⟩, ⟨1173, 64⟩, ⟨167, 8⟩, ⟨2837, 128⟩, ⟨165, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n33 qr_03_BB_n36
private theorem qr_03_BB_nok37 : qr_03_BB_n37.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 38 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok33 qr_03_BB_nok36
private def qr_03_BB_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨201, 16⟩, ⟨169, 8⟩, ⟨441, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨383, 24⟩, ⟨297, 16⟩, ⟨171, 8⟩, ⟨2177, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok38 : qr_03_BB_t38.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 150 128 = true := by decide +kernel
private def qr_03_BB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80847, 6400⟩, ⟨2561, 160⟩, ⟨85, 4⟩, ⟨310203, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨51, 4⟩, ⟨173, 8⟩, ⟨225, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok39 : qr_03_BB_t39.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 214 128 = true := by decide +kernel
private def qr_03_BB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨1165, 64⟩, ⟨21, 1⟩, ⟨2849, 128⟩, ⟨161, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_03_BB_t38 qr_03_BB_t39
private theorem qr_03_BB_nok40 : qr_03_BB_n40.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 86 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok38 qr_03_BB_ok39
private def qr_03_BB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨255, 16⟩, ⟨1185, 64⟩, ⟨85, 4⟩, ⟨2885, 128⟩, ⟨165, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨305, 24⟩, ⟨257, 16⟩, ⟨43, 2⟩, ⟨4699, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok41 : qr_03_BB_t41.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 182 128 = true := by decide +kernel
private def qr_03_BB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨10143, 800⟩, ⟨85, 4⟩, ⟨889, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨82, 5⟩, ⟨305, 16⟩, ⟨173, 8⟩, ⟨3673, 160⟩, ⟨213, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok42 : qr_03_BB_t42.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 246 128 = true := by decide +kernel
private def qr_03_BB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨601, 48⟩, ⟨95, 6⟩, ⟨21, 1⟩, ⟨4597, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t41 qr_03_BB_t42
private theorem qr_03_BB_nok43 : qr_03_BB_n43.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 118 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok41 qr_03_BB_ok42
private def qr_03_BB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨199, 16⟩, ⟨167, 8⟩, ⟨437, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n40 qr_03_BB_n43
private theorem qr_03_BB_nok44 : qr_03_BB_n44.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 54 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok40 qr_03_BB_nok43
private def qr_03_BB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨755, 48⟩, ⟨167, 8⟩, ⟨18295, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n37 qr_03_BB_n44
private theorem qr_03_BB_nok45 : qr_03_BB_n45.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 22 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok37 qr_03_BB_nok44
private def qr_03_BB_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨601, 48⟩, ⟨95, 6⟩, ⟨169, 8⟩, ⟨4621, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨1017, 80⟩, ⟨85, 4⟩, ⟨445, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok46 : qr_03_BB_t46.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 142 128 = true := by decide +kernel
private def qr_03_BB_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1279, 80⟩, ⟨1189, 64⟩, ⟨85, 4⟩, ⟨14429, 640⟩, ⟨829, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨617, 48⟩, ⟨781, 48⟩, ⟨43, 2⟩, ⟨4709, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok47 : qr_03_BB_t47.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 206 128 = true := by decide +kernel
private def qr_03_BB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨595, 48⟩, ⟨21, 1⟩, ⟨873, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t46 qr_03_BB_t47
private theorem qr_03_BB_nok48 : qr_03_BB_n48.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 78 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok46 qr_03_BB_ok47
private def qr_03_BB_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨201, 16⟩, ⟨85, 4⟩, ⟨443, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨259, 16⟩, ⟨301, 16⟩, ⟨171, 8⟩, ⟨363, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok49 : qr_03_BB_t49.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 174 128 = true := by decide +kernel
private def qr_03_BB_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨81063, 6400⟩, ⟨2569, 160⟩, ⟨85, 4⟩, ⟨310387, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨2581, 200⟩, ⟨173, 8⟩, ⟨113, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok50 : qr_03_BB_t50.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 238 128 = true := by decide +kernel
private def qr_03_BB_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨757, 48⟩, ⟨293, 16⟩, ⟨21, 1⟩, ⟨1069, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t49 qr_03_BB_t50
private theorem qr_03_BB_nok51 : qr_03_BB_n51.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 110 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok49 qr_03_BB_ok50
private def qr_03_BB_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨757, 48⟩, ⟨167, 8⟩, ⟨6101, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n48 qr_03_BB_n51
private theorem qr_03_BB_nok52 : qr_03_BB_n52.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 46 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok48 qr_03_BB_nok51
private def qr_03_BB_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨383, 24⟩, ⟨297, 16⟩, ⟨169, 8⟩, ⟨2153, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨607, 48⟩, ⟨385, 24⟩, ⟨171, 8⟩, ⟨4681, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok53 : qr_03_BB_t53.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 158 128 = true := by decide +kernel
private def qr_03_BB_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨2529, 200⟩, ⟨85, 4⟩, ⟨111, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨81, 5⟩, ⟨301, 16⟩, ⟨173, 8⟩, ⟨3669, 160⟩, ⟨209, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok54 : qr_03_BB_t54.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 222 128 = true := by decide +kernel
private def qr_03_BB_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨251, 16⟩, ⟨21, 1⟩, ⟨18359, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t53 qr_03_BB_t54
private theorem qr_03_BB_nok55 : qr_03_BB_n55.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 94 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok53 qr_03_BB_ok54
private def qr_03_BB_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80631, 6400⟩, ⟨2553, 160⟩, ⟨85, 4⟩, ⟨310019, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨51, 4⟩, ⟨43, 2⟩, ⟨28, 1⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok56 : qr_03_BB_t56.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 190 128 = true := by decide +kernel
private def qr_03_BB_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1287, 80⟩, ⟨1197, 64⟩, ⟨85, 4⟩, ⟨14437, 640⟩, ⟨837, 1280⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20567, 1600⟩, ⟨651, 40⟩, ⟨87, 4⟩, ⟨79283, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BB_ok57 : qr_03_BB_t57.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 254 128 = true := by decide +kernel
private def qr_03_BB_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨201, 16⟩, ⟨21, 1⟩, ⟨439, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_t56 qr_03_BB_t57
private theorem qr_03_BB_nok58 : qr_03_BB_n58.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 126 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_ok56 qr_03_BB_ok57
private def qr_03_BB_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨253, 16⟩, ⟨1177, 64⟩, ⟨167, 8⟩, ⟨2837, 128⟩, ⟨165, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n55 qr_03_BB_n58
private theorem qr_03_BB_nok59 : qr_03_BB_n59.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 62 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok55 qr_03_BB_nok58
private def qr_03_BB_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨167, 8⟩, ⟨873, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n52 qr_03_BB_n59
private theorem qr_03_BB_nok60 : qr_03_BB_n60.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 30 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok52 qr_03_BB_nok59
private def qr_03_BB_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨1169, 64⟩, ⟨167, 8⟩, ⟨8507, 384⟩, ⟨491, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n45 qr_03_BB_n60
private theorem qr_03_BB_nok61 : qr_03_BB_n61.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 14 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok45 qr_03_BB_nok60
private def qr_03_BB_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨167, 8⟩, ⟨109, 4⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BB_n30 qr_03_BB_n61
private theorem qr_03_BB_nok62 : qr_03_BB_n62.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := MapTree.allAt_node (by decide +kernel) qr_03_BB_nok30 qr_03_BB_nok61

def qrTree_03_BB : MapTree (QrCertSpec × Nat) := qr_03_BB_n62
theorem qrTree_03_BB_ok : qrTree_03_BB.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := qr_03_BB_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
