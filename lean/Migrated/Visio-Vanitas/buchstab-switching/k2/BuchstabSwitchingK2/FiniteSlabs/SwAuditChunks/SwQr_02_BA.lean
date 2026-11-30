import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_02_BA_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨2325, 128⟩, ⟨165, 8⟩, ⟨5605, 256⟩, ⟨325, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨36319, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok0 : qr_02_BA_t0.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 128 128 = true := by decide +kernel
private def qr_02_BA_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨27, 1⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨377, 24⟩, ⟨585, 32⟩, ⟨83, 4⟩, ⟨4231, 192⟩, ⟨247, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok1 : qr_02_BA_t1.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 192 128 = true := by decide +kernel
private def qr_02_BA_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨36127, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t0 qr_02_BA_t1
private theorem qr_02_BA_nok2 : qr_02_BA_n2.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 64 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok0 qr_02_BA_ok1
private def qr_02_BA_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨36175, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨83, 4⟩, ⟨433, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok3 : qr_02_BA_t3.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 160 128 = true := by decide +kernel
private def qr_02_BA_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨745, 48⟩, ⟨2309, 128⟩, ⟨83, 4⟩, ⟨16903, 768⟩, ⟨967, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨167, 8⟩, ⟨9139, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok4 : qr_02_BA_t4.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 224 128 = true := by decide +kernel
private def qr_02_BA_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨431, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t3 qr_02_BA_t4
private theorem qr_02_BA_nok5 : qr_02_BA_n5.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 96 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok3 qr_02_BA_ok4
private def qr_02_BA_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨2309, 128⟩, ⟨165, 8⟩, ⟨16423, 768⟩, ⟨583, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BA_n2 qr_02_BA_n5
private theorem qr_02_BA_nok6 : qr_02_BA_n6.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 32 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok2 qr_02_BA_nok5
private def qr_02_BA_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨863, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨2317, 128⟩, ⟨83, 4⟩, ⟨5637, 256⟩, ⟨325, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok7 : qr_02_BA_t7.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 144 128 = true := by decide +kernel
private def qr_02_BA_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨12101, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨167, 8⟩, ⟨435, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok8 : qr_02_BA_t8.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 208 128 = true := by decide +kernel
private def qr_02_BA_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨2317, 128⟩, ⟨165, 8⟩, ⟨5605, 256⟩, ⟨325, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t7 qr_02_BA_t8
private theorem qr_02_BA_nok9 : qr_02_BA_n9.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 80 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok7 qr_02_BA_ok8
private def qr_02_BA_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨12053, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨743, 48⟩, ⟨2301, 128⟩, ⟨83, 4⟩, ⟨16895, 768⟩, ⟨959, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨83, 4⟩, ⟨9091, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨865, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok10 : qr_02_BA_t10.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 112 64 = true := by decide +kernel
private def qr_02_BA_n11 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨861, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n9 qr_02_BA_t10
private theorem qr_02_BA_nok11 : qr_02_BA_n11.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 48 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok9 qr_02_BA_ok10
private def qr_02_BA_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨11653, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n6 qr_02_BA_n11
private theorem qr_02_BA_nok12 : qr_02_BA_n12.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 16 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok6 qr_02_BA_nok11
private def qr_02_BA_t13 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨36167, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨1731, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok13 : qr_02_BA_t13.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 136 128 = true := by decide +kernel
private def qr_02_BA_t14 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨2305, 128⟩, ⟨83, 4⟩, ⟨5633, 256⟩, ⟨321, 512⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨83, 4⟩, ⟨9103, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok14 : qr_02_BA_t14.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 200 128 = true := by decide +kernel
private def qr_02_BA_n15 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨1723, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t13 qr_02_BA_t14
private theorem qr_02_BA_nok15 : qr_02_BA_n15.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 72 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok13 qr_02_BA_ok14
private def qr_02_BA_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨2321, 128⟩, ⟨165, 8⟩, ⟨16811, 768⟩, ⟨971, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨1727, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨125, 8⟩, ⟨581, 32⟩, ⟨83, 4⟩, ⟨1409, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨36311, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok16 : qr_02_BA_t16.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 104 64 = true := by decide +kernel
private def qr_02_BA_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨165, 8⟩, ⟨34967, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n15 qr_02_BA_t16
private theorem qr_02_BA_nok17 : qr_02_BA_n17.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 40 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok15 qr_02_BA_ok16
private def qr_02_BA_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨2329, 128⟩, ⟨165, 8⟩, ⟨16819, 768⟩, ⟨979, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨36343, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok18 : qr_02_BA_t18.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 152 128 = true := by decide +kernel
private def qr_02_BA_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨1729, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨125, 8⟩, ⟨581, 32⟩, ⟨167, 8⟩, ⟨1417, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok19 : qr_02_BA_t19.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 216 128 = true := by decide +kernel
private def qr_02_BA_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨36151, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t18 qr_02_BA_t19
private theorem qr_02_BA_nok20 : qr_02_BA_n20.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 88 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok18 qr_02_BA_ok19
private def qr_02_BA_t21 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨1725, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨36295, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨83, 4⟩, ⟨217, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨2313, 128⟩, ⟨83, 4⟩, ⟨16907, 768⟩, ⟨971, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok21 : qr_02_BA_t21.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 120 64 = true := by decide +kernel
private def qr_02_BA_n22 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨373, 24⟩, ⟨2313, 128⟩, ⟨165, 8⟩, ⟨16811, 768⟩, ⟨971, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n20 qr_02_BA_t21
private theorem qr_02_BA_nok22 : qr_02_BA_n22.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 56 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok20 qr_02_BA_ok21
private def qr_02_BA_n23 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨1721, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n17 qr_02_BA_n22
private theorem qr_02_BA_nok23 : qr_02_BA_n23.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 24 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok17 qr_02_BA_nok22
private def qr_02_BA_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨2305, 128⟩, ⟨165, 8⟩, ⟨5473, 256⟩, ⟨193, 512⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BA_n12 qr_02_BA_n23
private theorem qr_02_BA_nok24 : qr_02_BA_n24.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 8 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok12 qr_02_BA_nok23
private def qr_02_BA_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨3451, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨2315, 128⟩, ⟨83, 4⟩, ⟨5635, 256⟩, ⟨323, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok25 : qr_02_BA_t25.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 132 128 = true := by decide +kernel
private def qr_02_BA_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨12097, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨149, 12⟩, ⟨83, 4⟩, ⟨869, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok26 : qr_02_BA_t26.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 196 128 = true := by decide +kernel
private def qr_02_BA_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨2315, 128⟩, ⟨165, 8⟩, ⟨5603, 256⟩, ⟨323, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t25 qr_02_BA_t26
private theorem qr_02_BA_nok27 : qr_02_BA_n27.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 68 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok25 qr_02_BA_ok26
private def qr_02_BA_t28 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨12049, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨371, 24⟩, ⟨2299, 128⟩, ⟨83, 4⟩, ⟨16897, 768⟩, ⟨961, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨83, 4⟩, ⟨3029, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨3459, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok28 : qr_02_BA_t28.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 100 64 = true := by decide +kernel
private def qr_02_BA_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨3443, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n27 qr_02_BA_t28
private theorem qr_02_BA_nok29 : qr_02_BA_n29.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 36 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok27 qr_02_BA_ok28
private def qr_02_BA_t30 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨36179, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨3463, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok30 : qr_02_BA_t30.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 148 128 = true := by decide +kernel
private def qr_02_BA_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨2307, 128⟩, ⟨83, 4⟩, ⟨5635, 256⟩, ⟨323, 512⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨167, 8⟩, ⟨3045, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok31 : qr_02_BA_t31.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 212 128 = true := by decide +kernel
private def qr_02_BA_n32 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨3447, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t30 qr_02_BA_t31
private theorem qr_02_BA_nok32 : qr_02_BA_n32.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 84 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok30 qr_02_BA_ok31
private def qr_02_BA_t33 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨2323, 128⟩, ⟨165, 8⟩, ⟨16817, 768⟩, ⟨977, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨3455, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨47, 3⟩, ⟨583, 32⟩, ⟨83, 4⟩, ⟨4229, 192⟩, ⟨245, 384⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨36323, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok33 : qr_02_BA_t33.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 116 64 = true := by decide +kernel
private def qr_02_BA_n34 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨165, 8⟩, ⟨36131, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n32 qr_02_BA_t33
private theorem qr_02_BA_nok34 : qr_02_BA_n34.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 52 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok32 qr_02_BA_ok33
private def qr_02_BA_n35 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨2307, 128⟩, ⟨165, 8⟩, ⟨5475, 256⟩, ⟨195, 512⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BA_n29 qr_02_BA_n34
private theorem qr_02_BA_nok35 : qr_02_BA_n35.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 20 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok29 qr_02_BA_nok34
private def qr_02_BA_t36 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨2327, 128⟩, ⟨165, 8⟩, ⟨5607, 256⟩, ⟨327, 512⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨36331, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok36 : qr_02_BA_t36.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 140 128 = true := by decide +kernel
private def qr_02_BA_t37 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨3457, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨579, 32⟩, ⟨167, 8⟩, ⟨1417, 64⟩, ⟨81, 128⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok37 : qr_02_BA_t37.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 204 128 = true := by decide +kernel
private def qr_02_BA_n38 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨36139, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t36 qr_02_BA_t37
private theorem qr_02_BA_nok38 : qr_02_BA_n38.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 76 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok36 qr_02_BA_ok37
private def qr_02_BA_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨3449, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨371, 24⟩, ⟨83, 4⟩, ⟨36283, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨83, 4⟩, ⟨867, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨2311, 128⟩, ⟨83, 4⟩, ⟨16901, 768⟩, ⟨965, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok39 : qr_02_BA_t39.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 108 64 = true := by decide +kernel
private def qr_02_BA_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨397, 24⟩, ⟨2311, 128⟩, ⟨165, 8⟩, ⟨16421, 768⟩, ⟨581, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_BA_n38 qr_02_BA_t39
private theorem qr_02_BA_nok40 : qr_02_BA_n40.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 44 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok38 qr_02_BA_ok39
private def qr_02_BA_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨165, 8⟩, ⟨3453, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨2319, 128⟩, ⟨83, 4⟩, ⟨16909, 768⟩, ⟨973, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok41 : qr_02_BA_t41.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 156 128 = true := by decide +kernel
private def qr_02_BA_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨12105, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨167, 8⟩, ⟨871, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_BA_ok42 : qr_02_BA_t42.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 220 128 = true := by decide +kernel
private def qr_02_BA_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨187, 12⟩, ⟨2319, 128⟩, ⟨165, 8⟩, ⟨16813, 768⟩, ⟨973, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_t41 qr_02_BA_t42
private theorem qr_02_BA_nok43 : qr_02_BA_n43.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 92 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_ok41 qr_02_BA_ok42
private def qr_02_BA_t44 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨36155, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨743, 48⟩, ⟨2303, 128⟩, ⟨83, 4⟩, ⟨16901, 768⟩, ⟨965, 1536⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨99, 8⟩, ⟨377, 24⟩, ⟨83, 4⟩, ⟨3033, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨3461, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_BA_ok44 : qr_02_BA_t44.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 124 64 = true := by decide +kernel
private def qr_02_BA_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨3445, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n43 qr_02_BA_t44
private theorem qr_02_BA_nok45 : qr_02_BA_n45.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 60 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok43 qr_02_BA_ok44
private def qr_02_BA_n46 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨34955, 1536⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n40 qr_02_BA_n45
private theorem qr_02_BA_nok46 : qr_02_BA_n46.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 28 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok40 qr_02_BA_nok45
private def qr_02_BA_n47 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨3441, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n35 qr_02_BA_n46
private theorem qr_02_BA_nok47 : qr_02_BA_n47.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 12 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok35 qr_02_BA_nok46
private def qr_02_BA_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨11649, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_BA_n24 qr_02_BA_n47
private theorem qr_02_BA_nok48 : qr_02_BA_n48.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := MapTree.allAt_node (by decide +kernel) qr_02_BA_nok24 qr_02_BA_nok47

def qrTree_02_BA : MapTree (QrCertSpec × Nat) := qr_02_BA_n48
theorem qrTree_02_BA_ok : qrTree_02_BA.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 4 4 = true := qr_02_BA_nok48

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
