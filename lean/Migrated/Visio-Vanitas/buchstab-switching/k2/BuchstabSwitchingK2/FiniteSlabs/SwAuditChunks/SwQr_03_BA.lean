import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_03_BA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨191, 12⟩, ⟨37, 2⟩, ⟨21, 1⟩, ⟨535, 24⟩, ⟨31, 48⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨3249, 256⟩, ⟨515, 32⟩, ⟨85, 4⟩, ⟨12421, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨23, 4⟩, ⟨10297, 800⟩, ⟨87, 4⟩, ⟨907, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BA_ok0 : qr_03_BA_t0.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 128 128 = true := by decide +kernel
private def qr_03_BA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨40329, 3200⟩, ⟨85, 4⟩, ⟨3547, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨775, 48⟩, ⟨75, 4⟩, ⟨43, 2⟩, ⟨2189, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok1 : qr_03_BA_t1.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 192 128 = true := by decide +kernel
private def qr_03_BA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨299, 24⟩, ⟨253, 16⟩, ⟨167, 8⟩, ⟨18313, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t0 qr_03_BA_t1
private theorem qr_03_BA_nok2 : qr_03_BA_n2.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 64 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok0 qr_03_BA_ok1
private def qr_03_BA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨101, 8⟩, ⟨16, 1⟩, ⟨169, 8⟩, ⟨1543, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨38, 3⟩, ⟨171, 8⟩, ⟨893, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok3 : qr_03_BA_t3.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 160 128 = true := by decide +kernel
private def qr_03_BA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨641, 40⟩, ⟨149, 8⟩, ⟨85, 4⟩, ⟨451, 20⟩, ⟨13, 20⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20513, 1600⟩, ⟨649, 40⟩, ⟨173, 8⟩, ⟨78837, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok4 : qr_03_BA_t4.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 224 128 = true := by decide +kernel
private def qr_03_BA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨149, 12⟩, ⟨21, 1⟩, ⟨3495, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t3 qr_03_BA_t4
private theorem qr_03_BA_nok5 : qr_03_BA_n5.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 96 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok3 qr_03_BA_ok4
private def qr_03_BA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨63, 4⟩, ⟨293, 16⟩, ⟨167, 8⟩, ⟨709, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n2 qr_03_BA_n5
private theorem qr_03_BA_nok6 : qr_03_BA_n6.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 32 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok2 qr_03_BA_nok5
private def qr_03_BA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨169, 8⟩, ⟨881, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨129, 8⟩, ⟨75, 4⟩, ⟨85, 4⟩, ⟨361, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok7 : qr_03_BA_t7.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 144 128 = true := by decide +kernel
private def qr_03_BA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80793, 6400⟩, ⟨2559, 160⟩, ⟨85, 4⟩, ⟨310157, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨617, 48⟩, ⟨43, 2⟩, ⟨899, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok8 : qr_03_BA_t8.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 208 128 = true := by decide +kernel
private def qr_03_BA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨47, 3⟩, ⟨291, 16⟩, ⟨21, 1⟩, ⟨2137, 96⟩, ⟨121, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_03_BA_t7 qr_03_BA_t8
private theorem qr_03_BA_nok9 : qr_03_BA_n9.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 80 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok7 qr_03_BA_ok8
private def qr_03_BA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨191, 12⟩, ⟨37, 2⟩, ⟨85, 4⟩, ⟨541, 24⟩, ⟨31, 48⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨205, 16⟩, ⟨389, 24⟩, ⟨171, 8⟩, ⟨1561, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok10 : qr_03_BA_t10.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 176 128 = true := by decide +kernel
private def qr_03_BA_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨8109, 640⟩, ⟨85, 4⟩, ⟨3555, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨327, 20⟩, ⟨19, 1⟩, ⟨173, 8⟩, ⟨459, 20⟩, ⟨53, 80⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok11 : qr_03_BA_t11.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 240 128 = true := by decide +kernel
private def qr_03_BA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨599, 48⟩, ⟨379, 24⟩, ⟨21, 1⟩, ⟨4595, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t10 qr_03_BA_t11
private theorem qr_03_BA_nok12 : qr_03_BA_n12.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 112 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok10 qr_03_BA_ok11
private def qr_03_BA_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨199, 16⟩, ⟨167, 8⟩, ⟨3495, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n9 qr_03_BA_n12
private theorem qr_03_BA_nok13 : qr_03_BA_n13.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 48 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok9 qr_03_BA_nok12
private def qr_03_BA_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨377, 24⟩, ⟨167, 8⟩, ⟨18289, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n6 qr_03_BA_n13
private theorem qr_03_BA_nok14 : qr_03_BA_n14.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 16 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok6 qr_03_BA_nok13
private def qr_03_BA_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨599, 48⟩, ⟨379, 24⟩, ⟨169, 8⟩, ⟨4619, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨40653, 3200⟩, ⟨85, 4⟩, ⟨3559, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨327, 20⟩, ⟨19, 1⟩, ⟨87, 4⟩, ⟨923, 40⟩, ⟨53, 80⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BA_ok15 : qr_03_BA_t15.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 136 128 = true := by decide +kernel
private def qr_03_BA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨639, 40⟩, ⟨297, 16⟩, ⟨85, 4⟩, ⟨3607, 160⟩, ⟨207, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨205, 16⟩, ⟨389, 24⟩, ⟨43, 2⟩, ⟨1569, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok16 : qr_03_BA_t16.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 200 128 = true := by decide +kernel
private def qr_03_BA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨601, 48⟩, ⟨167, 8⟩, ⟨3491, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t15 qr_03_BA_t16
private theorem qr_03_BA_nok17 : qr_03_BA_n17.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 72 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok15 qr_03_BA_ok16
private def qr_03_BA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨85, 4⟩, ⟨885, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨129, 8⟩, ⟨75, 4⟩, ⟨171, 8⟩, ⟨363, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok18 : qr_03_BA_t18.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 168 128 = true := by decide +kernel
private def qr_03_BA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨81009, 6400⟩, ⟨2567, 160⟩, ⟨85, 4⟩, ⟨310341, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨10297, 800⟩, ⟨173, 8⟩, ⟨903, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok19 : qr_03_BA_t19.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 232 128 = true := by decide +kernel
private def qr_03_BA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨73, 4⟩, ⟨21, 1⟩, ⟨1069, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t18 qr_03_BA_t19
private theorem qr_03_BA_nok20 : qr_03_BA_n20.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 104 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok18 qr_03_BA_ok19
private def qr_03_BA_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨167, 8⟩, ⟨18305, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n17 qr_03_BA_n20
private theorem qr_03_BA_nok21 : qr_03_BA_n21.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 40 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok17 qr_03_BA_nok20
private def qr_03_BA_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨191, 12⟩, ⟨37, 2⟩, ⟨169, 8⟩, ⟨269, 12⟩, ⟨31, 48⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨101, 8⟩, ⟨16, 1⟩, ⟨171, 8⟩, ⟨1559, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok22 : qr_03_BA_t22.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 152 128 = true := by decide +kernel
private def qr_03_BA_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨40437, 3200⟩, ⟨85, 4⟩, ⟨3551, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨775, 48⟩, ⟨75, 4⟩, ⟨173, 8⟩, ⟨2201, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok23 : qr_03_BA_t23.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 216 128 = true := by decide +kernel
private def qr_03_BA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨149, 12⟩, ⟨251, 16⟩, ⟨21, 1⟩, ⟨18353, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t22 qr_03_BA_t23
private theorem qr_03_BA_nok24 : qr_03_BA_n24.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 88 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok22 qr_03_BA_ok23
private def qr_03_BA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80577, 6400⟩, ⟨2551, 160⟩, ⟨85, 4⟩, ⟨309973, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨611, 48⟩, ⟨43, 2⟩, ⟨895, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok25 : qr_03_BA_t25.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 184 128 = true := by decide +kernel
private def qr_03_BA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨643, 40⟩, ⟨299, 16⟩, ⟨85, 4⟩, ⟨3609, 160⟩, ⟨209, 320⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20729, 1600⟩, ⟨657, 40⟩, ⟨173, 8⟩, ⟨79021, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok26 : qr_03_BA_t26.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 248 128 = true := by decide +kernel
private def qr_03_BA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨301, 24⟩, ⟨21, 1⟩, ⟨877, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t25 qr_03_BA_t26
private theorem qr_03_BA_nok27 : qr_03_BA_n27.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 120 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok25 qr_03_BA_ok26
private def qr_03_BA_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨379, 24⟩, ⟨147, 8⟩, ⟨167, 8⟩, ⟨133, 6⟩, ⟨31, 48⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n24 qr_03_BA_n27
private theorem qr_03_BA_nok28 : qr_03_BA_n28.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 56 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok24 qr_03_BA_nok27
private def qr_03_BA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨167, 8⟩, ⟨3491, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n21 qr_03_BA_n28
private theorem qr_03_BA_nok29 : qr_03_BA_n29.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 24 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok21 qr_03_BA_nok28
private def qr_03_BA_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨73, 4⟩, ⟨167, 8⟩, ⟨709, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n14 qr_03_BA_n29
private theorem qr_03_BA_nok30 : qr_03_BA_n30.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 8 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok14 qr_03_BA_nok29
private def qr_03_BA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨299, 24⟩, ⟨169, 8⟩, ⟨879, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨161, 10⟩, ⟨599, 32⟩, ⟨85, 4⟩, ⟨7219, 320⟩, ⟨419, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) (MapTree.node (some (⟨⟨20621, 1600⟩, ⟨653, 40⟩, ⟨87, 4⟩, ⟨79329, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_03_BA_ok31 : qr_03_BA_t31.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 132 128 = true := by decide +kernel
private def qr_03_BA_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨16137, 1280⟩, ⟨511, 32⟩, ⟨85, 4⟩, ⟨62013, 2560⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨307, 24⟩, ⟨43, 2⟩, ⟨897, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok32 : qr_03_BA_t32.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 196 128 = true := by decide +kernel
private def qr_03_BA_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨253, 16⟩, ⟨589, 32⟩, ⟨167, 8⟩, ⟨1419, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t31 qr_03_BA_t32
private theorem qr_03_BA_nok33 : qr_03_BA_n33.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 68 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok31 qr_03_BA_ok32
private def qr_03_BA_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨769, 48⟩, ⟨149, 8⟩, ⟨169, 8⟩, ⟨2153, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨203, 16⟩, ⟨193, 12⟩, ⟨171, 8⟩, ⟨1561, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok34 : qr_03_BA_t34.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 164 128 = true := by decide +kernel
private def qr_03_BA_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨40491, 3200⟩, ⟨85, 4⟩, ⟨3553, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨151, 8⟩, ⟨173, 8⟩, ⟨367, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok35 : qr_03_BA_t35.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 228 128 = true := by decide +kernel
private def qr_03_BA_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨377, 24⟩, ⟨21, 1⟩, ⟨6119, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t34 qr_03_BA_t35
private theorem qr_03_BA_nok36 : qr_03_BA_n36.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 100 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok34 qr_03_BA_ok35
private def qr_03_BA_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨167, 8⟩, ⟨3493, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n33 qr_03_BA_n36
private theorem qr_03_BA_nok37 : qr_03_BA_n37.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 36 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok33 qr_03_BA_nok36
private def qr_03_BA_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨301, 24⟩, ⟨763, 48⟩, ⟨169, 8⟩, ⟨4625, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨45, 8⟩, ⟨605, 48⟩, ⟨171, 8⟩, ⟨891, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok38 : qr_03_BA_t38.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 148 128 = true := by decide +kernel
private def qr_03_BA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨16, 1⟩, ⟨595, 32⟩, ⟨85, 4⟩, ⟨1443, 64⟩, ⟨83, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨103, 8⟩, ⟨261, 16⟩, ⟨43, 2⟩, ⟨1571, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok39 : qr_03_BA_t39.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 212 128 = true := by decide +kernel
private def qr_03_BA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨149, 12⟩, ⟨21, 1⟩, ⟨3493, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t38 qr_03_BA_t39
private theorem qr_03_BA_nok40 : qr_03_BA_n40.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 84 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok38 qr_03_BA_ok39
private def qr_03_BA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨1611, 128⟩, ⟨85, 4⟩, ⟨3545, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨151, 8⟩, ⟨171, 8⟩, ⟨363, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok41 : qr_03_BA_t41.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 180 128 = true := by decide +kernel
private def qr_03_BA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨81117, 6400⟩, ⟨2571, 160⟩, ⟨85, 4⟩, ⟨310433, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨10351, 800⟩, ⟨173, 8⟩, ⟨905, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok42 : qr_03_BA_t42.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 244 128 = true := by decide +kernel
private def qr_03_BA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨253, 16⟩, ⟨147, 8⟩, ⟨21, 1⟩, ⟨713, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t41 qr_03_BA_t42
private theorem qr_03_BA_nok43 : qr_03_BA_n43.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 116 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok41 qr_03_BA_ok42
private def qr_03_BA_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨199, 16⟩, ⟨379, 24⟩, ⟨167, 8⟩, ⟨6103, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n40 qr_03_BA_n43
private theorem qr_03_BA_nok44 : qr_03_BA_n44.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 52 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok40 qr_03_BA_nok43
private def qr_03_BA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨377, 24⟩, ⟨585, 32⟩, ⟨167, 8⟩, ⟨4255, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n37 qr_03_BA_n44
private theorem qr_03_BA_nok45 : qr_03_BA_n45.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 20 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok37 qr_03_BA_nok44
private def qr_03_BA_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨253, 16⟩, ⟨147, 8⟩, ⟨169, 8⟩, ⟨717, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨81333, 6400⟩, ⟨2579, 160⟩, ⟨85, 4⟩, ⟨310617, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok46 : qr_03_BA_t46.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 140 128 = true := by decide +kernel
private def qr_03_BA_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨40383, 3200⟩, ⟨85, 4⟩, ⟨3549, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨151, 8⟩, ⟨43, 2⟩, ⟨365, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok47 : qr_03_BA_t47.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 204 128 = true := by decide +kernel
private def qr_03_BA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨601, 48⟩, ⟨761, 48⟩, ⟨167, 8⟩, ⟨18301, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t46 qr_03_BA_t47
private theorem qr_03_BA_nok48 : qr_03_BA_n48.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 76 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok46 qr_03_BA_ok47
private def qr_03_BA_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨301, 24⟩, ⟨763, 48⟩, ⟨85, 4⟩, ⟨4649, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨307, 24⟩, ⟨171, 8⟩, ⟨893, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok49 : qr_03_BA_t49.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 172 128 = true := by decide +kernel
private def qr_03_BA_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨321, 20⟩, ⟨597, 32⟩, ⟨85, 4⟩, ⟨7217, 320⟩, ⟨417, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨20621, 1600⟩, ⟨653, 40⟩, ⟨173, 8⟩, ⟨78929, 3200⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok50 : qr_03_BA_t50.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 236 128 = true := by decide +kernel
private def qr_03_BA_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨45, 8⟩, ⟨299, 24⟩, ⟨21, 1⟩, ⟨875, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t49 qr_03_BA_t50
private theorem qr_03_BA_nok51 : qr_03_BA_n51.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 108 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok49 qr_03_BA_ok50
private def qr_03_BA_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨757, 48⟩, ⟨587, 32⟩, ⟨167, 8⟩, ⟨4255, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n48 qr_03_BA_n51
private theorem qr_03_BA_nok52 : qr_03_BA_n52.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 44 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok48 qr_03_BA_nok51
private def qr_03_BA_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨605, 48⟩, ⟨169, 8⟩, ⟨883, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨769, 48⟩, ⟨149, 8⟩, ⟨171, 8⟩, ⟨2177, 96⟩, ⟨125, 192⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok53 : qr_03_BA_t53.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 156 128 = true := by decide +kernel
private def qr_03_BA_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨80901, 6400⟩, ⟨2563, 160⟩, ⟨85, 4⟩, ⟨310249, 12800⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨23, 4⟩, ⟨10243, 800⟩, ⟨173, 8⟩, ⟨901, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok54 : qr_03_BA_t54.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 220 128 = true := by decide +kernel
private def qr_03_BA_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨251, 16⟩, ⟨583, 32⟩, ⟨21, 1⟩, ⟨1425, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t53 qr_03_BA_t54
private theorem qr_03_BA_nok55 : qr_03_BA_n55.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 92 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok53 qr_03_BA_ok54
private def qr_03_BA_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨319, 20⟩, ⟨593, 32⟩, ⟨85, 4⟩, ⟨7213, 320⟩, ⟨413, 640⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨51, 4⟩, ⟨129, 8⟩, ⟨43, 2⟩, ⟨1567, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok56 : qr_03_BA_t56.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 188 128 = true := by decide +kernel
private def qr_03_BA_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨45, 8⟩, ⟨40599, 3200⟩, ⟨85, 4⟩, ⟨3557, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨65, 4⟩, ⟨151, 8⟩, ⟨87, 4⟩, ⟨369, 16⟩, ⟨21, 32⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_03_BA_ok57 : qr_03_BA_t57.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 252 128 = true := by decide +kernel
private def qr_03_BA_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨301, 24⟩, ⟨763, 48⟩, ⟨21, 1⟩, ⟨4601, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_t56 qr_03_BA_t57
private theorem qr_03_BA_nok58 : qr_03_BA_n58.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 124 64 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_ok56 qr_03_BA_ok57
private def qr_03_BA_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨299, 24⟩, ⟨167, 8⟩, ⟨3497, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n55 qr_03_BA_n58
private theorem qr_03_BA_nok59 : qr_03_BA_n59.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 60 32 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok55 qr_03_BA_nok58
private def qr_03_BA_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨595, 48⟩, ⟨755, 48⟩, ⟨167, 8⟩, ⟨18301, 768⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n52 qr_03_BA_n59
private theorem qr_03_BA_nok60 : qr_03_BA_n60.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 28 16 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok52 qr_03_BA_nok59
private def qr_03_BA_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨167, 8⟩, ⟨3489, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n45 qr_03_BA_n60
private theorem qr_03_BA_nok61 : qr_03_BA_n61.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 12 8 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok45 qr_03_BA_nok60
private def qr_03_BA_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨99, 8⟩, ⟨251, 16⟩, ⟨167, 8⟩, ⟨3047, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_03_BA_n30 qr_03_BA_n61
private theorem qr_03_BA_nok62 : qr_03_BA_n62.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := MapTree.allAt_node (by decide +kernel) qr_03_BA_nok30 qr_03_BA_nok61

def qrTree_03_BA : MapTree (QrCertSpec × Nat) := qr_03_BA_n62
theorem qrTree_03_BA_ok : qrTree_03_BA.allAt (fun idx p => match chunk03.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := qr_03_BA_nok62

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
