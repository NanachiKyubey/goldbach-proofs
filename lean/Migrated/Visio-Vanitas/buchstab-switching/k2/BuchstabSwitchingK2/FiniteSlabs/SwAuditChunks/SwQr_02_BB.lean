import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_02_BB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨36161, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨6923, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok0 : qr_02_BB_t0.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 130 128 = true := by decide +kernel
private def qr_02_BB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨18, 1⟩, ⟨83, 4⟩, ⟨22, 1⟩, ⟨5, 8⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨595, 48⟩, ⟨755, 48⟩, ⟨83, 4⟩, ⟨9101, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok1 : qr_02_BB_t1.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 194 128 = true := by decide +kernel
private def qr_02_BB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨6891, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t0 qr_02_BB_t1
private theorem qr_02_BB_nok2 : qr_02_BB_n2.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 66 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok0 qr_02_BB_ok1
private def qr_02_BB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨187, 12⟩, ⟨145, 8⟩, ⟨165, 8⟩, ⟨1051, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨293, 24⟩, ⟨83, 4⟩, ⟨6907, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨145, 8⟩, ⟨83, 4⟩, ⟨1057, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨36305, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok3 : qr_02_BB_t3.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 98 64 = true := by decide +kernel
private def qr_02_BB_n4 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨34961, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n2 qr_02_BB_t3
private theorem qr_02_BB_nok4 : qr_02_BB_n4.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 34 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok2 qr_02_BB_ok3
private def qr_02_BB_t5 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨291, 16⟩, ⟨165, 8⟩, ⟨1051, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨36337, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok5 : qr_02_BB_t5.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 146 128 = true := by decide +kernel
private def qr_02_BB_t6 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨6915, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨145, 8⟩, ⟨167, 8⟩, ⟨1063, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok6 : qr_02_BB_t6.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 210 128 = true := by decide +kernel
private def qr_02_BB_n7 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨36145, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t5 qr_02_BB_t6
private theorem qr_02_BB_nok7 : qr_02_BB_n7.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 82 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok5 qr_02_BB_ok6
private def qr_02_BB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨6899, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨36289, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨83, 4⟩, ⟨1735, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨289, 16⟩, ⟨83, 4⟩, ⟨2113, 96⟩, ⟨121, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok8 : qr_02_BB_t8.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 114 64 = true := by decide +kernel
private def qr_02_BB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨397, 24⟩, ⟨289, 16⟩, ⟨165, 8⟩, ⟨2053, 96⟩, ⟨73, 192⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BB_n7 qr_02_BB_t8
private theorem qr_02_BB_nok9 : qr_02_BB_n9.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 50 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok7 qr_02_BB_ok8
private def qr_02_BB_n10 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨6883, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n4 qr_02_BB_n9
private theorem qr_02_BB_nok10 : qr_02_BB_n10.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 18 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok4 qr_02_BB_nok9
private def qr_02_BB_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨6903, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨579, 32⟩, ⟨83, 4⟩, ⟨1409, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok11 : qr_02_BB_t11.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 138 128 = true := by decide +kernel
private def qr_02_BB_t12 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨12099, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨167, 8⟩, ⟨1739, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok12 : qr_02_BB_t12.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 202 128 = true := by decide +kernel
private def qr_02_BB_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨579, 32⟩, ⟨165, 8⟩, ⟨1401, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t11 qr_02_BB_t12
private theorem qr_02_BB_nok13 : qr_02_BB_n13.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 74 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok11 qr_02_BB_ok12
private def qr_02_BB_t14 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨12051, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨371, 24⟩, ⟨575, 32⟩, ⟨83, 4⟩, ⟨4225, 192⟩, ⟨241, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨83, 4⟩, ⟨9089, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨6919, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok14 : qr_02_BB_t14.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 106 64 = true := by decide +kernel
private def qr_02_BB_n15 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨6887, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n13 qr_02_BB_t14
private theorem qr_02_BB_nok15 : qr_02_BB_n15.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 42 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok13 qr_02_BB_ok14
private def qr_02_BB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨36169, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨83, 4⟩, ⟨6927, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok16 : qr_02_BB_t16.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 154 128 = true := by decide +kernel
private def qr_02_BB_t17 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨745, 48⟩, ⟨577, 32⟩, ⟨83, 4⟩, ⟨4225, 192⟩, ⟨241, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨167, 8⟩, ⟨9137, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok17 : qr_02_BB_t17.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 218 128 = true := by decide +kernel
private def qr_02_BB_n18 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨6895, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t16 qr_02_BB_t17
private theorem qr_02_BB_nok18 : qr_02_BB_n18.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 90 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok16 qr_02_BB_ok17
private def qr_02_BB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨581, 32⟩, ⟨165, 8⟩, ⟨1401, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨6911, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨251, 16⟩, ⟨73, 4⟩, ⟨83, 4⟩, ⟨705, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨36329, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok19 : qr_02_BB_t19.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 122 64 = true := by decide +kernel
private def qr_02_BB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨165, 8⟩, ⟨36137, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n18 qr_02_BB_t19
private theorem qr_02_BB_nok20 : qr_02_BB_n20.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 58 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok18 qr_02_BB_ok19
private def qr_02_BB_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨577, 32⟩, ⟨165, 8⟩, ⟨4105, 192⟩, ⟨145, 384⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BB_n15 qr_02_BB_n20
private theorem qr_02_BB_nok21 : qr_02_BB_n21.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 26 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok15 qr_02_BB_nok20
private def qr_02_BB_n22 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨11651, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n10 qr_02_BB_n21
private theorem qr_02_BB_nok22 : qr_02_BB_n22.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 10 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok10 qr_02_BB_nok21
private def qr_02_BB_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨1163, 64⟩, ⟨165, 8⟩, ⟨2803, 128⟩, ⟨163, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨36325, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok23 : qr_02_BB_t23.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 134 128 = true := by decide +kernel
private def qr_02_BB_t24 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨6913, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨63, 4⟩, ⟨293, 16⟩, ⟨83, 4⟩, ⟨705, 32⟩, ⟨41, 64⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok24 : qr_02_BB_t24.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 198 128 = true := by decide +kernel
private def qr_02_BB_n25 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨36133, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t23 qr_02_BB_t24
private theorem qr_02_BB_nok25 : qr_02_BB_n25.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 70 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok23 qr_02_BB_ok24
private def qr_02_BB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨6897, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨371, 24⟩, ⟨83, 4⟩, ⟨36277, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨83, 4⟩, ⟨1733, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨745, 48⟩, ⟨1155, 64⟩, ⟨83, 4⟩, ⟨8453, 384⟩, ⟨485, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok26 : qr_02_BB_t26.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 102 64 = true := by decide +kernel
private def qr_02_BB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨1155, 64⟩, ⟨165, 8⟩, ⟨8213, 384⟩, ⟨293, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BB_n25 qr_02_BB_t26
private theorem qr_02_BB_nok27 : qr_02_BB_n27.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 38 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok25 qr_02_BB_ok26
private def qr_02_BB_t28 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨165, 8⟩, ⟨6905, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨1159, 64⟩, ⟨83, 4⟩, ⟨8453, 384⟩, ⟨485, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok28 : qr_02_BB_t28.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 150 128 = true := by decide +kernel
private def qr_02_BB_t29 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨12103, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨167, 8⟩, ⟨1741, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok29 : qr_02_BB_t29.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 214 128 = true := by decide +kernel
private def qr_02_BB_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨187, 12⟩, ⟨1159, 64⟩, ⟨165, 8⟩, ⟨8405, 384⟩, ⟨485, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t28 qr_02_BB_t29
private theorem qr_02_BB_nok30 : qr_02_BB_n30.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 86 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok28 qr_02_BB_ok29
private def qr_02_BB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨12055, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨743, 48⟩, ⟨1151, 64⟩, ⟨83, 4⟩, ⟨8449, 384⟩, ⟨481, 768⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨99, 8⟩, ⟨251, 16⟩, ⟨83, 4⟩, ⟨3031, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨6921, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok31 : qr_02_BB_t31.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 118 64 = true := by decide +kernel
private def qr_02_BB_n32 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨165, 8⟩, ⟨6889, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n30 qr_02_BB_t31
private theorem qr_02_BB_nok32 : qr_02_BB_n32.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 54 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok30 qr_02_BB_ok31
private def qr_02_BB_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨11655, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n27 qr_02_BB_n32
private theorem qr_02_BB_nok33 : qr_02_BB_n33.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 22 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok27 qr_02_BB_nok32
private def qr_02_BB_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨36173, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨6925, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok34 : qr_02_BB_t34.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 142 128 = true := by decide +kernel
private def qr_02_BB_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨1153, 64⟩, ⟨83, 4⟩, ⟨2817, 128⟩, ⟨161, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨167, 8⟩, ⟨9133, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok35 : qr_02_BB_t35.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 206 128 = true := by decide +kernel
private def qr_02_BB_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨6893, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t34 qr_02_BB_t35
private theorem qr_02_BB_nok36 : qr_02_BB_n36.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 78 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok34 qr_02_BB_ok35
private def qr_02_BB_t37 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨1161, 64⟩, ⟨165, 8⟩, ⟨8407, 384⟩, ⟨487, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨6909, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨751, 48⟩, ⟨291, 16⟩, ⟨83, 4⟩, ⟨1057, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨36317, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok37 : qr_02_BB_t37.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 110 64 = true := by decide +kernel
private def qr_02_BB_n38 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨165, 8⟩, ⟨34973, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n36 qr_02_BB_t37
private theorem qr_02_BB_nok38 : qr_02_BB_n38.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 46 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok36 qr_02_BB_ok37
private def qr_02_BB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨1165, 64⟩, ⟨165, 8⟩, ⟨8411, 384⟩, ⟨491, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨12111, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok39 : qr_02_BB_t39.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 158 128 = true := by decide +kernel
private def qr_02_BB_t40 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨6917, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨751, 48⟩, ⟨291, 16⟩, ⟨167, 8⟩, ⟨1063, 48⟩, ⟨61, 96⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BB_ok40 : qr_02_BB_t40.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 222 128 = true := by decide +kernel
private def qr_02_BB_n41 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨12047, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_t39 qr_02_BB_t40
private theorem qr_02_BB_nok41 : qr_02_BB_n41.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 94 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_ok39 qr_02_BB_ok40
private def qr_02_BB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨6901, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨36301, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨83, 4⟩, ⟨1737, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨249, 16⟩, ⟨1157, 64⟩, ⟨83, 4⟩, ⟨2817, 128⟩, ⟨161, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_02_BB_ok42 : qr_02_BB_t42.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 126 64 = true := by decide +kernel
private def qr_02_BB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨1157, 64⟩, ⟨165, 8⟩, ⟨2801, 128⟩, ⟨161, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BB_n41 qr_02_BB_t42
private theorem qr_02_BB_nok43 : qr_02_BB_n43.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 62 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok41 qr_02_BB_ok42
private def qr_02_BB_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨6885, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n38 qr_02_BB_n43
private theorem qr_02_BB_nok44 : qr_02_BB_n44.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 30 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok38 qr_02_BB_nok43
private def qr_02_BB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨1153, 64⟩, ⟨165, 8⟩, ⟨2737, 128⟩, ⟨97, 256⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BB_n33 qr_02_BB_n44
private theorem qr_02_BB_nok45 : qr_02_BB_n45.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 14 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok33 qr_02_BB_nok44
private def qr_02_BB_n46 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨6881, 256⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BB_n22 qr_02_BB_n45
private theorem qr_02_BB_nok46 : qr_02_BB_n46.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := MapTree.allAt_node (by decide +kernel) qr_02_BB_nok22 qr_02_BB_nok45

def qrTree_02_BB : MapTree (QrCertSpec × Nat) := qr_02_BB_n46
theorem qrTree_02_BB_ok : qrTree_02_BB.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 6 4 = true := qr_02_BB_nok46

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
