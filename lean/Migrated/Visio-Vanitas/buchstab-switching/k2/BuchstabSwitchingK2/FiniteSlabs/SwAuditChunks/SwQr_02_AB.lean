import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_02_AB_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨13803, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨4629, 256⟩, ⟨83, 4⟩, ⟨11269, 512⟩, ⟨645, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok0 : qr_02_AB_t0.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 129 128 = true := by decide +kernel
private def qr_02_AB_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨189, 8⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨595, 48⟩, ⟨83, 4⟩, ⟨3475, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok1 : qr_02_AB_t1.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 193 128 = true := by decide +kernel
private def qr_02_AB_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨4629, 256⟩, ⟨165, 8⟩, ⟨11205, 512⟩, ⟨645, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AB_t0 qr_02_AB_t1
private theorem qr_02_AB_nok2 : qr_02_AB_n2.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 65 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok0 qr_02_AB_ok1
private def qr_02_AB_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨4661, 256⟩, ⟨165, 8⟩, ⟨33647, 1536⟩, ⟨1967, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨757, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok3 : qr_02_AB_t3.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 161 128 = true := by decide +kernel
private def qr_02_AB_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨13835, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨751, 48⟩, ⟨1165, 64⟩, ⟨167, 8⟩, ⟨8507, 384⟩, ⟨491, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok4 : qr_02_AB_t4.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 225 128 = true := by decide +kernel
private def qr_02_AB_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨753, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t3 qr_02_AB_t4
private theorem qr_02_AB_nok5 : qr_02_AB_n5.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 97 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok3 qr_02_AB_ok4
private def qr_02_AB_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨13771, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n2 qr_02_AB_n5
private theorem qr_02_AB_nok6 : qr_02_AB_n6.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 33 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok2 qr_02_AB_nok5
private def qr_02_AB_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨2261, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨13851, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok7 : qr_02_AB_t7.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 145 128 = true := by decide +kernel
private def qr_02_AB_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨4613, 256⟩, ⟨83, 4⟩, ⟨11269, 512⟩, ⟨645, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨197, 16⟩, ⟨187, 12⟩, ⟨167, 8⟩, ⟨761, 32⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok8 : qr_02_AB_t8.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 209 128 = true := by decide +kernel
private def qr_02_AB_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨13787, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t7 qr_02_AB_t8
private theorem qr_02_AB_nok9 : qr_02_AB_n9.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 81 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok7 qr_02_AB_ok8
private def qr_02_AB_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨749, 48⟩, ⟨4645, 256⟩, ⟨165, 8⟩, ⟨33631, 1536⟩, ⟨1951, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨13819, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨751, 48⟩, ⟨1165, 64⟩, ⟨83, 4⟩, ⟨8459, 384⟩, ⟨491, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨373, 24⟩, ⟨83, 4⟩, ⟨1135, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok10 : qr_02_AB_t10.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 113 64 = true := by decide +kernel
private def qr_02_AB_n11 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨397, 24⟩, ⟨165, 8⟩, ⟨1093, 48⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n9 qr_02_AB_t10
private theorem qr_02_AB_nok11 : qr_02_AB_n11.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 49 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok9 qr_02_AB_ok10
private def qr_02_AB_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨4613, 256⟩, ⟨165, 8⟩, ⟨10949, 512⟩, ⟨389, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AB_n6 qr_02_AB_n11
private theorem qr_02_AB_nok12 : qr_02_AB_n12.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 17 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok6 qr_02_AB_nok11
private def qr_02_AB_t13 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨4653, 256⟩, ⟨165, 8⟩, ⟨11213, 512⟩, ⟨653, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨4541, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok13 : qr_02_AB_t13.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 137 128 = true := by decide +kernel
private def qr_02_AB_t14 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨13827, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨63, 4⟩, ⟨1173, 64⟩, ⟨83, 4⟩, ⟨2821, 128⟩, ⟨165, 256⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok14 : qr_02_AB_t14.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 201 128 = true := by decide +kernel
private def qr_02_AB_n15 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨4517, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t13 qr_02_AB_t14
private theorem qr_02_AB_nok15 : qr_02_AB_n15.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 73 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok13 qr_02_AB_ok14
private def qr_02_AB_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨13795, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨371, 24⟩, ⟨83, 4⟩, ⟨4535, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨83, 4⟩, ⟨3467, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨745, 48⟩, ⟨4621, 256⟩, ⟨83, 4⟩, ⟨33815, 1536⟩, ⟨1943, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok16 : qr_02_AB_t16.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 105 64 = true := by decide +kernel
private def qr_02_AB_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨397, 24⟩, ⟨4621, 256⟩, ⟨165, 8⟩, ⟨32839, 1536⟩, ⟨1159, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AB_n15 qr_02_AB_t16
private theorem qr_02_AB_nok17 : qr_02_AB_n17.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 41 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok15 qr_02_AB_ok16
private def qr_02_AB_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨593, 48⟩, ⟨165, 8⟩, ⟨13811, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨187, 12⟩, ⟨4637, 256⟩, ⟨83, 4⟩, ⟨33815, 1536⟩, ⟨1943, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok18 : qr_02_AB_t18.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 153 128 = true := by decide +kernel
private def qr_02_AB_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨1513, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨167, 8⟩, ⟨3483, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok19 : qr_02_AB_t19.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 217 128 = true := by decide +kernel
private def qr_02_AB_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨187, 12⟩, ⟨4637, 256⟩, ⟨165, 8⟩, ⟨33623, 1536⟩, ⟨1943, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t18 qr_02_AB_t19
private theorem qr_02_AB_nok20 : qr_02_AB_n20.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 89 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok18 qr_02_AB_ok19
private def qr_02_AB_t21 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨4519, 192⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨743, 48⟩, ⟨4605, 256⟩, ⟨83, 4⟩, ⟨33799, 1536⟩, ⟨1927, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨99, 8⟩, ⟨251, 16⟩, ⟨83, 4⟩, ⟨379, 16⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨13843, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok21 : qr_02_AB_t21.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 121 64 = true := by decide +kernel
private def qr_02_AB_n22 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨165, 8⟩, ⟨13779, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n20 qr_02_AB_t21
private theorem qr_02_AB_nok22 : qr_02_AB_n22.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 57 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok20 qr_02_AB_ok21
private def qr_02_AB_n23 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨1457, 64⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n17 qr_02_AB_n22
private theorem qr_02_AB_nok23 : qr_02_AB_n23.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 25 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok17 qr_02_AB_nok22
private def qr_02_AB_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨13763, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n12 qr_02_AB_n23
private theorem qr_02_AB_nok24 : qr_02_AB_n24.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 9 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok12 qr_02_AB_nok23
private def qr_02_AB_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 3⟩, ⟨125, 8⟩, ⟨165, 8⟩, ⟨9041, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨83, 4⟩, ⟨13847, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok25 : qr_02_AB_t25.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 133 128 = true := by decide +kernel
private def qr_02_AB_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨31, 2⟩, ⟨4609, 256⟩, ⟨83, 4⟩, ⟨11265, 512⟩, ⟨641, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨149, 12⟩, ⟨63, 4⟩, ⟨83, 4⟩, ⟨2275, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok26 : qr_02_AB_t26.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 197 128 = true := by decide +kernel
private def qr_02_AB_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨165, 8⟩, ⟨13783, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t25 qr_02_AB_t26
private theorem qr_02_AB_nok27 : qr_02_AB_n27.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 69 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok25 qr_02_AB_ok26
private def qr_02_AB_t28 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨187, 12⟩, ⟨4641, 256⟩, ⟨165, 8⟩, ⟨33635, 1536⟩, ⟨1955, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨13815, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨749, 48⟩, ⟨1161, 64⟩, ⟨83, 4⟩, ⟨8455, 384⟩, ⟨487, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨589, 48⟩, ⟨745, 48⟩, ⟨83, 4⟩, ⟨9077, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok28 : qr_02_AB_t28.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 101 64 = true := by decide +kernel
private def qr_02_AB_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨661, 48⟩, ⟨793, 48⟩, ⟨165, 8⟩, ⟨8741, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n27 qr_02_AB_t28
private theorem qr_02_AB_nok29 : qr_02_AB_n29.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 37 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok27 qr_02_AB_ok28
private def qr_02_AB_t30 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨751, 48⟩, ⟨4657, 256⟩, ⟨165, 8⟩, ⟨33635, 1536⟩, ⟨1955, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨83, 4⟩, ⟨9085, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok30 : qr_02_AB_t30.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 149 128 = true := by decide +kernel
private def qr_02_AB_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨49, 4⟩, ⟨83, 4⟩, ⟨13831, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨749, 48⟩, ⟨1161, 64⟩, ⟨167, 8⟩, ⟨8503, 384⟩, ⟨487, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok31 : qr_02_AB_t31.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 213 128 = true := by decide +kernel
private def qr_02_AB_n32 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨187, 12⟩, ⟨165, 8⟩, ⟨9037, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t30 qr_02_AB_t31
private theorem qr_02_AB_nok32 : qr_02_AB_n32.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 85 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok30 qr_02_AB_ok31
private def qr_02_AB_t33 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨13799, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨587, 48⟩, ⟨743, 48⟩, ⟨83, 4⟩, ⟨9073, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨99, 8⟩, ⟨83, 4⟩, ⟨3471, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨373, 24⟩, ⟨4625, 256⟩, ⟨83, 4⟩, ⟨33811, 1536⟩, ⟨1939, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok33 : qr_02_AB_t33.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 117 64 = true := by decide +kernel
private def qr_02_AB_n34 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨373, 24⟩, ⟨4625, 256⟩, ⟨165, 8⟩, ⟨33619, 1536⟩, ⟨1939, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n32 qr_02_AB_t33
private theorem qr_02_AB_nok34 : qr_02_AB_n34.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 53 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok32 qr_02_AB_ok33
private def qr_02_AB_n35 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨55, 4⟩, ⟨165, 8⟩, ⟨13767, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n29 qr_02_AB_n34
private theorem qr_02_AB_nok35 : qr_02_AB_n35.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 21 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok29 qr_02_AB_nok34
private def qr_02_AB_t36 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨11, 2⟩, ⟨37, 3⟩, ⟨165, 8⟩, ⟨13807, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨249, 16⟩, ⟨4633, 256⟩, ⟨83, 4⟩, ⟨11273, 512⟩, ⟨649, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok36 : qr_02_AB_t36.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 141 128 = true := by decide +kernel
private def qr_02_AB_t37 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨49, 4⟩, ⟨31, 2⟩, ⟨83, 4⟩, ⟨3025, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨295, 24⟩, ⟨167, 8⟩, ⟨3479, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok37 : qr_02_AB_t37.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 205 128 = true := by decide +kernel
private def qr_02_AB_n38 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨249, 16⟩, ⟨4633, 256⟩, ⟨165, 8⟩, ⟨11209, 512⟩, ⟨649, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t36 qr_02_AB_t37
private theorem qr_02_AB_nok38 : qr_02_AB_n38.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 77 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok36 qr_02_AB_ok37
private def qr_02_AB_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨197, 16⟩, ⟨749, 48⟩, ⟨165, 8⟩, ⟨3013, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨371, 24⟩, ⟨4601, 256⟩, ⟨83, 4⟩, ⟨33803, 1536⟩, ⟨1931, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨751, 48⟩, ⟨83, 4⟩, ⟨2273, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨11, 2⟩, ⟨589, 48⟩, ⟨83, 4⟩, ⟨13839, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok39 : qr_02_AB_t39.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 109 64 = true := by decide +kernel
private def qr_02_AB_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨661, 48⟩, ⟨165, 8⟩, ⟨13775, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n38 qr_02_AB_t39
private theorem qr_02_AB_nok40 : qr_02_AB_n40.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 45 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok38 qr_02_AB_ok39
private def qr_02_AB_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨593, 48⟩, ⟨751, 48⟩, ⟨165, 8⟩, ⟨9043, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨83, 4⟩, ⟨13855, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok41 : qr_02_AB_t41.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 157 128 = true := by decide +kernel
private def qr_02_AB_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨745, 48⟩, ⟨4617, 256⟩, ⟨83, 4⟩, ⟨33803, 1536⟩, ⟨1931, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) (MapTree.node (some (⟨⟨37, 3⟩, ⟨751, 48⟩, ⟨167, 8⟩, ⟨2285, 96⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_02_AB_ok42 : qr_02_AB_t42.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 221 128 = true := by decide +kernel
private def qr_02_AB_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨11, 2⟩, ⟨197, 16⟩, ⟨165, 8⟩, ⟨13791, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_t41 qr_02_AB_t42
private theorem qr_02_AB_nok43 : qr_02_AB_n43.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 93 64 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_ok41 qr_02_AB_ok42
private def qr_02_AB_t44 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨125, 8⟩, ⟨4649, 256⟩, ⟨165, 8⟩, ⟨11209, 512⟩, ⟨649, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨11, 2⟩, ⟨587, 48⟩, ⟨83, 4⟩, ⟨13823, 512⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) (MapTree.node (some (⟨⟨377, 24⟩, ⟨1169, 64⟩, ⟨83, 4⟩, ⟨8459, 384⟩, ⟨491, 768⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty) MapTree.empty) (MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨83, 4⟩, ⟨9079, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) MapTree.empty MapTree.empty))
private theorem qr_02_AB_ok44 : qr_02_AB_t44.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 125 64 = true := by decide +kernel
private def qr_02_AB_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨295, 24⟩, ⟨249, 16⟩, ⟨165, 8⟩, ⟨9031, 384⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n43 qr_02_AB_t44
private theorem qr_02_AB_nok45 : qr_02_AB_n45.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 61 32 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok43 qr_02_AB_ok44
private def qr_02_AB_n46 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨793, 48⟩, ⟨4617, 256⟩, ⟨165, 8⟩, ⟨32843, 1536⟩, ⟨1163, 3072⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AB_n40 qr_02_AB_n45
private theorem qr_02_AB_nok46 : qr_02_AB_n46.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 29 16 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok40 qr_02_AB_nok45
private def qr_02_AB_n47 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 4⟩, ⟨33, 2⟩, ⟨165, 8⟩, ⟨2913, 128⟩, ⟨4, 5⟩, ⟨1, 40⟩, true, true, true⟩, 218)) qr_02_AB_n35 qr_02_AB_n46
private theorem qr_02_AB_nok47 : qr_02_AB_n47.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 13 8 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok35 qr_02_AB_nok46
private def qr_02_AB_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨33, 2⟩, ⟨4609, 256⟩, ⟨165, 8⟩, ⟨10945, 512⟩, ⟨385, 1024⟩, ⟨1, 40⟩, true, true, true⟩, 217)) qr_02_AB_n24 qr_02_AB_n47
private theorem qr_02_AB_nok48 : qr_02_AB_n48.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := MapTree.allAt_node (by decide +kernel) qr_02_AB_nok24 qr_02_AB_nok47

def qrTree_02_AB : MapTree (QrCertSpec × Nat) := qr_02_AB_n48
theorem qrTree_02_AB_ok : qrTree_02_AB.allAt (fun idx p => match chunk02.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := qr_02_AB_nok48

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
