import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwMapTree
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrFast
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private def qr_10_A_t0 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2167, 100⟩, ⟨553, 20⟩, ⟨67, 2⟩, ⟨3879, 100⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨709, 32⟩, ⟨69, 2⟩, ⟨1479, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok0 : qr_10_A_t0.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 127 128 = true := by decide +kernel
private def qr_10_A_t1 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1117, 40⟩, ⟨521, 16⟩, ⟨34, 1⟩, ⟨5811, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9007, 400⟩, ⟨1149, 40⟩, ⟨35, 1⟩, ⟨32393, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok1 : qr_10_A_t1.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 191 128 = true := by decide +kernel
private def qr_10_A_n2 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨17047, 800⟩, ⟨265, 8⟩, ⟨1421, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t0 qr_10_A_t1
private theorem qr_10_A_nok2 : qr_10_A_n2.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 63 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok0 qr_10_A_ok1
private def qr_10_A_t3 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17463, 800⟩, ⟨135, 4⟩, ⟨1449, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1143, 40⟩, ⟨533, 16⟩, ⟨277, 8⟩, ⟨5919, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok3 : qr_10_A_t3.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 159 128 = true := by decide +kernel
private def qr_10_A_t4 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4411, 200⟩, ⟨281, 10⟩, ⟨137, 4⟩, ⟨15839, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok4 : qr_10_A_t4.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 223 128 = true := by decide +kernel
private def qr_10_A_n5 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨273, 10⟩, ⟨509, 16⟩, ⟨267, 8⟩, ⟨5701, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t3 qr_10_A_t4
private theorem qr_10_A_nok5 : qr_10_A_n5.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 95 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok3 qr_10_A_ok4
private def qr_10_A_n6 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8433, 400⟩, ⟨269, 10⟩, ⟨261, 8⟩, ⟨30217, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n2 qr_10_A_n5
private theorem qr_10_A_nok6 : qr_10_A_n6.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 31 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok2 qr_10_A_nok5
private def qr_10_A_t7 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨277, 10⟩, ⟨517, 16⟩, ⟨269, 8⟩, ⟨5749, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨2219, 100⟩, ⟨283, 10⟩, ⟨277, 8⟩, ⟨4003, 100⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok7 : qr_10_A_t7.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 143 128 = true := by decide +kernel
private def qr_10_A_t8 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17571, 800⟩, ⟨273, 8⟩, ⟨1465, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨577, 20⟩, ⟨269, 8⟩, ⟨141, 4⟩, ⟨3011, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok8 : qr_10_A_t8.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 207 128 = true := by decide +kernel
private def qr_10_A_n9 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8537, 400⟩, ⟨1089, 40⟩, ⟨133, 4⟩, ⟨30763, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t7 qr_10_A_t8
private theorem qr_10_A_nok9 : qr_10_A_n9.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 79 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok7 qr_10_A_ok8
private def qr_10_A_t10 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1749, 80⟩, ⟨223, 8⟩, ⟨271, 8⟩, ⟨6271, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨17987, 800⟩, ⟨139, 4⟩, ⟨1493, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok10 : qr_10_A_t10.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 175 128 = true := by decide +kernel
private def qr_10_A_t11 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨563, 20⟩, ⟨525, 16⟩, ⟨275, 8⟩, ⟨5873, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok11 : qr_10_A_t11.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 239 128 = true := by decide +kernel
private def qr_10_A_n12 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨17201, 800⟩, ⟨67, 2⟩, ⟨1435, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t10 qr_10_A_t11
private theorem qr_10_A_nok12 : qr_10_A_n12.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 111 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok10 qr_10_A_ok11
private def qr_10_A_n13 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1081, 40⟩, ⟨63, 2⟩, ⟨263, 8⟩, ⟨2809, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n9 qr_10_A_n12
private theorem qr_10_A_nok13 : qr_10_A_n13.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 47 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok9 qr_10_A_nok12
private def qr_10_A_n14 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨522, 25⟩, ⟨65, 2⟩, ⟨87, 2⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n6 qr_10_A_n13
private theorem qr_10_A_nok14 : qr_10_A_n14.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 15 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok6 qr_10_A_nok13
private def qr_10_A_t15 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨17309, 800⟩, ⟨269, 8⟩, ⟨1443, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨567, 20⟩, ⟨529, 16⟩, ⟨69, 2⟩, ⟨5897, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok15 : qr_10_A_t15.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 135 128 = true := by decide +kernel
private def qr_10_A_t16 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1749, 80⟩, ⟨223, 8⟩, ⟨273, 8⟩, ⟨6311, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨9057, 400⟩, ⟨281, 8⟩, ⟨753, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok16 : qr_10_A_t16.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 199 128 = true := by decide +kernel
private def qr_10_A_n17 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1091, 40⟩, ⟨509, 16⟩, ⟨265, 8⟩, ⟨5663, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t15 qr_10_A_t16
private theorem qr_10_A_nok17 : qr_10_A_n17.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 71 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok15 qr_10_A_ok16
private def qr_10_A_t18 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1109, 40⟩, ⟨517, 16⟩, ⟨271, 8⟩, ⟨5787, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨8953, 400⟩, ⟨1141, 40⟩, ⟨139, 4⟩, ⟨32147, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok18 : qr_10_A_t18.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 167 128 = true := by decide +kernel
private def qr_10_A_t19 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨709, 32⟩, ⟨137, 4⟩, ⟨1471, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok19 : qr_10_A_t19.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 231 128 = true := by decide +kernel
private def qr_10_A_n20 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4307, 200⟩, ⟨549, 20⟩, ⟨267, 8⟩, ⟨15443, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t18 qr_10_A_t19
private theorem qr_10_A_nok20 : qr_10_A_n20.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 103 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok18 qr_10_A_ok19
private def qr_10_A_n21 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨423, 20⟩, ⟨131, 4⟩, ⟨44, 1⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n17 qr_10_A_n20
private theorem qr_10_A_nok21 : qr_10_A_n21.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 39 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok17 qr_10_A_nok20
private def qr_10_A_t22 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2167, 100⟩, ⟨553, 20⟩, ⟨135, 4⟩, ⟨976, 25⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨17833, 800⟩, ⟨277, 8⟩, ⟨1487, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok22 : qr_10_A_t22.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 151 128 = true := by decide +kernel
private def qr_10_A_t23 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨225, 8⟩, ⟨525, 16⟩, ⟨273, 8⟩, ⟨1167, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨2271, 100⟩, ⟨579, 20⟩, ⟨283, 8⟩, ⟨8179, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok23 : qr_10_A_t23.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 215 128 = true := by decide +kernel
private def qr_10_A_n24 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨3431, 160⟩, ⟨133, 4⟩, ⟨1429, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t22 qr_10_A_t23
private theorem qr_10_A_nok24 : qr_10_A_n24.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 87 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok22 qr_10_A_ok23
private def qr_10_A_t25 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17463, 800⟩, ⟨34, 1⟩, ⟨1457, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨229, 8⟩, ⟨267, 8⟩, ⟨279, 8⟩, ⟨149, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok25 : qr_10_A_t25.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 183 128 = true := by decide +kernel
private def qr_10_A_t26 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2219, 100⟩, ⟨283, 10⟩, ⟨275, 8⟩, ⟨1989, 50⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok26 : qr_10_A_t26.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 247 128 = true := by decide +kernel
private def qr_10_A_n27 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 2⟩, ⟨513, 16⟩, ⟨67, 2⟩, ⟨1145, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t25 qr_10_A_t26
private theorem qr_10_A_nok27 : qr_10_A_n27.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 119 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok25 qr_10_A_ok26
private def qr_10_A_n28 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨851, 40⟩, ⟨217, 8⟩, ⟨33, 1⟩, ⟨1527, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n24 qr_10_A_n27
private theorem qr_10_A_nok28 : qr_10_A_n28.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 55 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok24 qr_10_A_nok27
private def qr_10_A_n29 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨134, 5⟩, ⟨125, 4⟩, ⟨65, 2⟩, ⟨1389, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n21 qr_10_A_n28
private theorem qr_10_A_nok29 : qr_10_A_n29.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 23 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok21 qr_10_A_nok28
private def qr_10_A_n30 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2089, 100⟩, ⟨1067, 40⟩, ⟨129, 4⟩, ⟨14947, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n14 qr_10_A_n29
private theorem qr_10_A_nok30 : qr_10_A_n30.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 7 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok14 qr_10_A_nok29
private def qr_10_A_t31 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨55, 2⟩, ⟨513, 16⟩, ⟨269, 8⟩, ⟨1149, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨2219, 100⟩, ⟨283, 10⟩, ⟨69, 2⟩, ⟨7981, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok31 : qr_10_A_t31.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 131 128 = true := by decide +kernel
private def qr_10_A_t32 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17571, 800⟩, ⟨34, 1⟩, ⟨1461, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1153, 40⟩, ⟨269, 8⟩, ⟨35, 1⟩, ⟨187, 5⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok32 : qr_10_A_t32.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 195 128 = true := by decide +kernel
private def qr_10_A_n33 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8537, 400⟩, ⟨1089, 40⟩, ⟨265, 8⟩, ⟨30663, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t31 qr_10_A_t32
private theorem qr_10_A_nok33 : qr_10_A_n33.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 67 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok31 qr_10_A_ok32
private def qr_10_A_t34 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8691, 400⟩, ⟨1107, 40⟩, ⟨271, 8⟩, ⟨31309, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨17879, 800⟩, ⟨139, 4⟩, ⟨1489, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok34 : qr_10_A_t34.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 163 128 = true := by decide +kernel
private def qr_10_A_t35 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨563, 20⟩, ⟨525, 16⟩, ⟨137, 4⟩, ⟨5853, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok35 : qr_10_A_t35.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 227 128 = true := by decide +kernel
private def qr_10_A_n36 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨17201, 800⟩, ⟨267, 8⟩, ⟨1431, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t34 qr_10_A_t35
private theorem qr_10_A_nok36 : qr_10_A_n36.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 99 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok34 qr_10_A_ok35
private def qr_10_A_n37 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨134, 5⟩, ⟨125, 4⟩, ⟨131, 4⟩, ⟨1399, 40⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n33 qr_10_A_n36
private theorem qr_10_A_nok37 : qr_10_A_n37.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 35 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok33 qr_10_A_nok36
private def qr_10_A_t38 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨17309, 800⟩, ⟨135, 4⟩, ⟨1447, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨567, 20⟩, ⟨529, 16⟩, ⟨277, 8⟩, ⟨5917, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok38 : qr_10_A_t38.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 147 128 = true := by decide +kernel
private def qr_10_A_t39 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8799, 400⟩, ⟨1123, 40⟩, ⟨273, 8⟩, ⟨31601, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨9111, 400⟩, ⟨141, 4⟩, ⟨757, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok39 : qr_10_A_t39.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 211 128 = true := by decide +kernel
private def qr_10_A_n40 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1091, 40⟩, ⟨509, 16⟩, ⟨133, 4⟩, ⟨5683, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t38 qr_10_A_t39
private theorem qr_10_A_nok40 : qr_10_A_n40.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 83 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok38 qr_10_A_ok39
private def qr_10_A_t41 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1117, 40⟩, ⟨521, 16⟩, ⟨271, 8⟩, ⟨5791, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨8953, 400⟩, ⟨1141, 40⟩, ⟨279, 8⟩, ⟨32247, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok41 : qr_10_A_t41.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 179 128 = true := by decide +kernel
private def qr_10_A_t42 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨709, 32⟩, ⟨275, 8⟩, ⟨1475, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok42 : qr_10_A_t42.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 243 128 = true := by decide +kernel
private def qr_10_A_n43 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4307, 200⟩, ⟨549, 20⟩, ⟨67, 2⟩, ⟨15493, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t41 qr_10_A_t42
private theorem qr_10_A_nok43 : qr_10_A_n43.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 115 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok41 qr_10_A_ok42
private def qr_10_A_n44 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨8483, 400⟩, ⟨33, 1⟩, ⟨707, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n40 qr_10_A_n43
private theorem qr_10_A_nok44 : qr_10_A_n44.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 51 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok40 qr_10_A_nok43
private def qr_10_A_n45 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8379, 400⟩, ⟨267, 10⟩, ⟨65, 2⟩, ⟨30071, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n37 qr_10_A_n44
private theorem qr_10_A_nok45 : qr_10_A_n45.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 19 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok37 qr_10_A_nok44
private def qr_10_A_t46 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2167, 100⟩, ⟨553, 20⟩, ⟨269, 8⟩, ⟨7783, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨17833, 800⟩, ⟨69, 2⟩, ⟨1483, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok46 : qr_10_A_t46.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 139 128 = true := by decide +kernel
private def qr_10_A_t47 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1117, 40⟩, ⟨521, 16⟩, ⟨273, 8⟩, ⟨5831, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨2271, 100⟩, ⟨579, 20⟩, ⟨281, 8⟩, ⟨8129, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok47 : qr_10_A_t47.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 203 128 = true := by decide +kernel
private def qr_10_A_n48 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨17047, 800⟩, ⟨133, 4⟩, ⟨1425, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t46 qr_10_A_t47
private theorem qr_10_A_nok48 : qr_10_A_n48.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 75 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok46 qr_10_A_ok47
private def qr_10_A_t49 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17463, 800⟩, ⟨271, 8⟩, ⟨1453, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1143, 40⟩, ⟨533, 16⟩, ⟨139, 4⟩, ⟨5939, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok49 : qr_10_A_t49.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 171 128 = true := by decide +kernel
private def qr_10_A_t50 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4411, 200⟩, ⟨281, 10⟩, ⟨275, 8⟩, ⟨15889, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok50 : qr_10_A_t50.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 235 128 = true := by decide +kernel
private def qr_10_A_n51 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨55, 2⟩, ⟨513, 16⟩, ⟨267, 8⟩, ⟨1141, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t49 qr_10_A_t50
private theorem qr_10_A_nok51 : qr_10_A_n51.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 107 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok49 qr_10_A_ok50
private def qr_10_A_n52 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8433, 400⟩, ⟨269, 10⟩, ⟨263, 8⟩, ⟨30417, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n48 qr_10_A_n51
private theorem qr_10_A_nok52 : qr_10_A_n52.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 43 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok48 qr_10_A_nok51
private def qr_10_A_t53 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1109, 40⟩, ⟨517, 16⟩, ⟨135, 4⟩, ⟨5767, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨8953, 400⟩, ⟨1141, 40⟩, ⟨277, 8⟩, ⟨32047, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok53 : qr_10_A_t53.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 155 128 = true := by decide +kernel
private def qr_10_A_t54 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨17617, 800⟩, ⟨137, 4⟩, ⟨1467, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨581, 20⟩, ⟨271, 8⟩, ⟨283, 8⟩, ⟨3023, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok54 : qr_10_A_t54.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 219 128 = true := by decide +kernel
private def qr_10_A_n55 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨4307, 200⟩, ⟨549, 20⟩, ⟨133, 4⟩, ⟨15393, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t53 qr_10_A_t54
private theorem qr_10_A_nok55 : qr_10_A_n55.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 91 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok53 qr_10_A_ok54
private def qr_10_A_t56 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1749, 80⟩, ⟨223, 8⟩, ⟨34, 1⟩, ⟨6291, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨449, 20⟩, ⟨35, 1⟩, ⟨375, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok56 : qr_10_A_t56.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 187 128 = true := by decide +kernel
private def qr_10_A_t57 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨567, 20⟩, ⟨529, 16⟩, ⟨275, 8⟩, ⟨5877, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok57 : qr_10_A_t57.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 251 128 = true := by decide +kernel
private def qr_10_A_n58 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨17309, 800⟩, ⟨67, 2⟩, ⟨1439, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t56 qr_10_A_t57
private theorem qr_10_A_nok58 : qr_10_A_n58.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 123 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok56 qr_10_A_ok57
private def qr_10_A_n59 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1089, 40⟩, ⟨127, 4⟩, ⟨33, 1⟩, ⟨2821, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n55 qr_10_A_n58
private theorem qr_10_A_nok59 : qr_10_A_n59.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 59 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok55 qr_10_A_nok58
private def qr_10_A_n60 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨4203, 200⟩, ⟨261, 8⟩, ⟨175, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n52 qr_10_A_n59
private theorem qr_10_A_nok60 : qr_10_A_n60.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 27 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok52 qr_10_A_nok59
private def qr_10_A_n61 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1063, 40⟩, ⟨31, 1⟩, ⟨259, 8⟩, ⟨2767, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n45 qr_10_A_n60
private theorem qr_10_A_nok61 : qr_10_A_n61.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 11 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok45 qr_10_A_nok60
private def qr_10_A_n62 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨71, 8⟩, ⟨8329, 400⟩, ⟨129, 4⟩, ⟨693, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n30 qr_10_A_n61
private theorem qr_10_A_nok62 : qr_10_A_n62.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 3 4 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok30 qr_10_A_nok61
private def qr_10_A_t63 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨3451, 160⟩, ⟨269, 8⟩, ⟨1441, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨113, 4⟩, ⟨527, 16⟩, ⟨69, 2⟩, ⟨1179, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok63 : qr_10_A_t63.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 129 128 = true := by decide +kernel
private def qr_10_A_t64 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2193, 100⟩, ⟨1119, 40⟩, ⟨34, 1⟩, ⟨15739, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨4517, 200⟩, ⟨35, 1⟩, ⟨47, 1⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok64 : qr_10_A_t64.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 193 128 = true := by decide +kernel
private def qr_10_A_n65 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1087, 40⟩, ⟨507, 16⟩, ⟨265, 8⟩, ⟨5661, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t63 qr_10_A_t64
private theorem qr_10_A_nok65 : qr_10_A_n65.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 65 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok63 qr_10_A_ok64
private def qr_10_A_t66 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1113, 40⟩, ⟨519, 16⟩, ⟨135, 4⟩, ⟨5769, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨4463, 200⟩, ⟨1137, 40⟩, ⟨139, 4⟩, ⟨8031, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok66 : qr_10_A_t66.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 161 128 = true := by decide +kernel
private def qr_10_A_t67 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨17671, 800⟩, ⟨137, 4⟩, ⟨1469, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok67 : qr_10_A_t67.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 225 128 = true := by decide +kernel
private def qr_10_A_n68 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8587, 400⟩, ⟨547, 20⟩, ⟨267, 8⟩, ⟨30863, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t66 qr_10_A_t67
private theorem qr_10_A_nok68 : qr_10_A_n68.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 97 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok66 qr_10_A_ok67
private def qr_10_A_n69 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨4203, 200⟩, ⟨131, 4⟩, ⟨351, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n65 qr_10_A_n68
private theorem qr_10_A_nok69 : qr_10_A_n69.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 33 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok65 qr_10_A_nok68
private def qr_10_A_t70 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8641, 400⟩, ⟨551, 20⟩, ⟨135, 4⟩, ⟨31209, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨17779, 800⟩, ⟨277, 8⟩, ⟨1485, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok70 : qr_10_A_t70.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 145 128 = true := by decide +kernel
private def qr_10_A_t71 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1121, 40⟩, ⟨523, 16⟩, ⟨273, 8⟩, ⟨5833, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨2271, 100⟩, ⟨579, 20⟩, ⟨141, 4⟩, ⟨4077, 100⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok71 : qr_10_A_t71.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 209 128 = true := by decide +kernel
private def qr_10_A_n72 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨17101, 800⟩, ⟨133, 4⟩, ⟨1427, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t70 qr_10_A_t71
private theorem qr_10_A_nok72 : qr_10_A_n72.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 81 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok70 qr_10_A_ok71
private def qr_10_A_t73 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17517, 800⟩, ⟨271, 8⟩, ⟨1455, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1147, 40⟩, ⟨535, 16⟩, ⟨139, 4⟩, ⟨5941, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok73 : qr_10_A_t73.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 177 128 = true := by decide +kernel
private def qr_10_A_t74 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8849, 400⟩, ⟨141, 5⟩, ⟨275, 8⟩, ⟨31801, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok74 : qr_10_A_t74.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 241 128 = true := by decide +kernel
private def qr_10_A_n75 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨137, 5⟩, ⟨511, 16⟩, ⟨67, 2⟩, ⟨5723, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t73 qr_10_A_t74
private theorem qr_10_A_nok75 : qr_10_A_n75.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 113 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok73 qr_10_A_ok74
private def qr_10_A_n76 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨851, 40⟩, ⟨217, 8⟩, ⟨263, 8⟩, ⟨761, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n72 qr_10_A_n75
private theorem qr_10_A_nok76 : qr_10_A_n76.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 49 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok72 qr_10_A_nok75
private def qr_10_A_n77 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨133, 5⟩, ⟨31, 1⟩, ⟨65, 2⟩, ⟨347, 10⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n69 qr_10_A_n76
private theorem qr_10_A_nok77 : qr_10_A_n77.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 17 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok69 qr_10_A_nok76
private def qr_10_A_t78 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨138, 5⟩, ⟨515, 16⟩, ⟨269, 8⟩, ⟨5747, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨8903, 400⟩, ⟨142, 5⟩, ⟨69, 2⟩, ⟨31947, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok78 : qr_10_A_t78.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 137 128 = true := by decide +kernel
private def qr_10_A_t79 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17517, 800⟩, ⟨273, 8⟩, ⟨1463, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨577, 20⟩, ⟨269, 8⟩, ⟨281, 8⟩, ⟨3001, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok79 : qr_10_A_t79.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 201 128 = true := by decide +kernel
private def qr_10_A_n80 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2141, 100⟩, ⟨1093, 40⟩, ⟨265, 8⟩, ⟨15343, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t78 qr_10_A_t79
private theorem qr_10_A_nok80 : qr_10_A_n80.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 73 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok78 qr_10_A_ok79
private def qr_10_A_t81 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4359, 200⟩, ⟨1111, 40⟩, ⟨271, 8⟩, ⟨7833, 200⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨17933, 800⟩, ⟨139, 4⟩, ⟨1491, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok81 : qr_10_A_t81.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 169 128 = true := by decide +kernel
private def qr_10_A_t82 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨113, 4⟩, ⟨527, 16⟩, ⟨137, 4⟩, ⟨1171, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok82 : qr_10_A_t82.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 233 128 = true := by decide +kernel
private def qr_10_A_n83 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨3451, 160⟩, ⟨267, 8⟩, ⟨1433, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t81 qr_10_A_t82
private theorem qr_10_A_nok83 : qr_10_A_n83.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 105 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok81 qr_10_A_ok82
private def qr_10_A_n84 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨27, 1⟩, ⟨63, 2⟩, ⟨131, 4⟩, ⟨35, 1⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n80 qr_10_A_n83
private theorem qr_10_A_nok84 : qr_10_A_n84.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 41 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok80 qr_10_A_nok83
private def qr_10_A_t85 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17409, 800⟩, ⟨135, 4⟩, ⟨1447, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨569, 20⟩, ⟨531, 16⟩, ⟨277, 8⟩, ⟨5919, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok85 : qr_10_A_t85.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 153 128 = true := by decide +kernel
private def qr_10_A_t86 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2193, 100⟩, ⟨1119, 40⟩, ⟨137, 4⟩, ⟨15839, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨9111, 400⟩, ⟨283, 8⟩, ⟨759, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok86 : qr_10_A_t86.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 217 128 = true := by decide +kernel
private def qr_10_A_n87 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨219, 8⟩, ⟨511, 16⟩, ⟨133, 4⟩, ⟨1137, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t85 qr_10_A_t86
private theorem qr_10_A_nok87 : qr_10_A_n87.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 89 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok85 qr_10_A_ok86
private def qr_10_A_t88 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1113, 40⟩, ⟨519, 16⟩, ⟨34, 1⟩, ⟨5809, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9007, 400⟩, ⟨1149, 40⟩, ⟨279, 8⟩, ⟨32293, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok88 : qr_10_A_t88.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 185 128 = true := by decide +kernel
private def qr_10_A_t89 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨17779, 800⟩, ⟨275, 8⟩, ⟨1477, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok89 : qr_10_A_t89.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 249 128 = true := by decide +kernel
private def qr_10_A_n90 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8641, 400⟩, ⟨551, 20⟩, ⟨67, 2⟩, ⟨31009, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t88 qr_10_A_t89
private theorem qr_10_A_nok90 : qr_10_A_n90.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 121 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok88 qr_10_A_ok89
private def qr_10_A_n91 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨8537, 400⟩, ⟨33, 1⟩, ⟨709, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n87 qr_10_A_n90
private theorem qr_10_A_nok91 : qr_10_A_n91.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 57 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok87 qr_10_A_nok90
private def qr_10_A_n92 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8379, 400⟩, ⟨267, 10⟩, ⟨261, 8⟩, ⟨30171, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n84 qr_10_A_n91
private theorem qr_10_A_nok92 : qr_10_A_n92.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 25 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok84 qr_10_A_nok91
private def qr_10_A_n93 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨71, 8⟩, ⟨8329, 400⟩, ⟨259, 8⟩, ⟨695, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n77 qr_10_A_n92
private theorem qr_10_A_nok93 : qr_10_A_n93.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 9 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok77 qr_10_A_nok92
private def qr_10_A_t94 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8641, 400⟩, ⟨551, 20⟩, ⟨269, 8⟩, ⟨31109, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨19, 2⟩, ⟨17779, 800⟩, ⟨69, 2⟩, ⟨1481, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok94 : qr_10_A_t94.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 133 128 = true := by decide +kernel
private def qr_10_A_t95 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1121, 40⟩, ⟨523, 16⟩, ⟨34, 1⟩, ⟨5813, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨9007, 400⟩, ⟨1149, 40⟩, ⟨281, 8⟩, ⟨32493, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok95 : qr_10_A_t95.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 197 128 = true := by decide +kernel
private def qr_10_A_n96 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨17101, 800⟩, ⟨265, 8⟩, ⟨1423, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t94 qr_10_A_t95
private theorem qr_10_A_nok96 : qr_10_A_n96.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 69 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok94 qr_10_A_ok95
private def qr_10_A_t97 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17409, 800⟩, ⟨271, 8⟩, ⟨1451, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨1139, 40⟩, ⟨531, 16⟩, ⟨139, 4⟩, ⟨5937, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok97 : qr_10_A_t97.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 165 128 = true := by decide +kernel
private def qr_10_A_t98 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8849, 400⟩, ⟨141, 5⟩, ⟨137, 4⟩, ⟨31701, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok98 : qr_10_A_t98.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 229 128 = true := by decide +kernel
private def qr_10_A_n99 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨137, 5⟩, ⟨511, 16⟩, ⟨267, 8⟩, ⟨5703, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t97 qr_10_A_t98
private theorem qr_10_A_nok99 : qr_10_A_n99.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 101 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok97 qr_10_A_ok98
private def qr_10_A_n100 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8433, 400⟩, ⟨269, 10⟩, ⟨131, 4⟩, ⟨30317, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n96 qr_10_A_n99
private theorem qr_10_A_nok100 : qr_10_A_n100.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 37 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok96 qr_10_A_nok99
private def qr_10_A_t101 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨138, 5⟩, ⟨515, 16⟩, ⟨135, 4⟩, ⟨5767, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨8903, 400⟩, ⟨142, 5⟩, ⟨277, 8⟩, ⟨32047, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok101 : qr_10_A_t101.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 149 128 = true := by decide +kernel
private def qr_10_A_t102 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨705, 32⟩, ⟨273, 8⟩, ⟨1467, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨581, 20⟩, ⟨271, 8⟩, ⟨141, 4⟩, ⟨3013, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok102 : qr_10_A_t102.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 213 128 = true := by decide +kernel
private def qr_10_A_n103 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨2141, 100⟩, ⟨1093, 40⟩, ⟨133, 4⟩, ⟨15393, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t101 qr_10_A_t102
private theorem qr_10_A_nok103 : qr_10_A_n103.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 85 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok101 qr_10_A_ok102
private def qr_10_A_t104 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4359, 200⟩, ⟨1111, 40⟩, ⟨34, 1⟩, ⟨3929, 100⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨449, 20⟩, ⟨279, 8⟩, ⟨187, 4⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok104 : qr_10_A_t104.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 181 128 = true := by decide +kernel
private def qr_10_A_t105 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨113, 4⟩, ⟨527, 16⟩, ⟨275, 8⟩, ⟨1175, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok105 : qr_10_A_t105.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 245 128 = true := by decide +kernel
private def qr_10_A_n106 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨3451, 160⟩, ⟨67, 2⟩, ⟨1437, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t104 qr_10_A_t105
private theorem qr_10_A_nok106 : qr_10_A_n106.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 117 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok104 qr_10_A_ok105
private def qr_10_A_n107 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1081, 40⟩, ⟨63, 2⟩, ⟨33, 1⟩, ⟨2819, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n103 qr_10_A_n106
private theorem qr_10_A_nok107 : qr_10_A_n107.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 53 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok103 qr_10_A_nok106
private def qr_10_A_n108 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨9, 1⟩, ⟨4203, 200⟩, ⟨65, 2⟩, ⟨349, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n100 qr_10_A_n107
private theorem qr_10_A_nok108 : qr_10_A_n108.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 21 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok100 qr_10_A_nok107
private def qr_10_A_t109 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨37, 4⟩, ⟨17363, 800⟩, ⟨269, 8⟩, ⟨1445, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨569, 20⟩, ⟨531, 16⟩, ⟨69, 2⟩, ⟨5899, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok109 : qr_10_A_t109.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 141 128 = true := by decide +kernel
private def qr_10_A_t110 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨2193, 100⟩, ⟨1119, 40⟩, ⟨273, 8⟩, ⟨15789, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨39, 4⟩, ⟨9057, 400⟩, ⟨141, 4⟩, ⟨755, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok110 : qr_10_A_t110.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 205 128 = true := by decide +kernel
private def qr_10_A_n111 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1087, 40⟩, ⟨507, 16⟩, ⟨133, 4⟩, ⟨5681, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t109 qr_10_A_t110
private theorem qr_10_A_nok111 : qr_10_A_n111.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 77 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok109 qr_10_A_ok110
private def qr_10_A_t112 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨1113, 40⟩, ⟨519, 16⟩, ⟨271, 8⟩, ⟨5789, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨449, 20⟩, ⟨229, 8⟩, ⟨139, 4⟩, ⟨3217, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok112 : qr_10_A_t112.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 173 128 = true := by decide +kernel
private def qr_10_A_t113 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨19, 2⟩, ⟨17671, 800⟩, ⟨275, 8⟩, ⟨1473, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok113 : qr_10_A_t113.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 237 128 = true := by decide +kernel
private def qr_10_A_n114 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8641, 400⟩, ⟨551, 20⟩, ⟨267, 8⟩, ⟨30909, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t112 qr_10_A_t113
private theorem qr_10_A_nok114 : qr_10_A_n114.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 109 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok112 qr_10_A_ok113
private def qr_10_A_n115 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨73, 8⟩, ⟨8483, 400⟩, ⟨263, 8⟩, ⟨705, 16⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n111 qr_10_A_n114
private theorem qr_10_A_nok115 : qr_10_A_n115.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 45 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok111 qr_10_A_nok114
private def qr_10_A_t116 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨4359, 200⟩, ⟨1111, 40⟩, ⟨135, 4⟩, ⟨976, 25⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨77, 8⟩, ⟨17933, 800⟩, ⟨277, 8⟩, ⟨1487, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok116 : qr_10_A_t116.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 157 128 = true := by decide +kernel
private def qr_10_A_t117 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨561, 20⟩, ⟨523, 16⟩, ⟨137, 4⟩, ⟨5851, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) (MapTree.node (some (⟨⟨4569, 200⟩, ⟨583, 20⟩, ⟨283, 8⟩, ⟨16381, 400⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok117 : qr_10_A_t117.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 221 128 = true := by decide +kernel
private def qr_10_A_n118 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨37, 4⟩, ⟨17147, 800⟩, ⟨267, 8⟩, ⟨1429, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_t116 qr_10_A_t117
private theorem qr_10_A_nok118 : qr_10_A_n118.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 93 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok116 qr_10_A_ok117
private def qr_10_A_t119 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨75, 8⟩, ⟨17517, 800⟩, ⟨34, 1⟩, ⟨1459, 32⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) (MapTree.node (some (⟨⟨229, 8⟩, ⟨267, 8⟩, ⟨35, 1⟩, ⟨299, 8⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty) MapTree.empty)
private theorem qr_10_A_ok119 : qr_10_A_t119.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 189 128 = true := by decide +kernel
private def qr_10_A_t120 : MapTree (QrCertSpec × Nat) :=
  (MapTree.node (some (⟨⟨8849, 400⟩, ⟨141, 5⟩, ⟨69, 2⟩, ⟨31901, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) MapTree.empty MapTree.empty)
private theorem qr_10_A_ok120 : qr_10_A_t120.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 253 128 = true := by decide +kernel
private def qr_10_A_n121 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨138, 5⟩, ⟨515, 16⟩, ⟨67, 2⟩, ⟨5727, 160⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_t119 qr_10_A_t120
private theorem qr_10_A_nok121 : qr_10_A_n121.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 125 64 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_ok119 qr_10_A_ok120
private def qr_10_A_n122 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨851, 40⟩, ⟨217, 8⟩, ⟨265, 8⟩, ⟨383, 10⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n118 qr_10_A_n121
private theorem qr_10_A_nok122 : qr_10_A_n122.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 61 32 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok118 qr_10_A_nok121
private def qr_10_A_n123 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨134, 5⟩, ⟨125, 4⟩, ⟨261, 8⟩, ⟨697, 20⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n115 qr_10_A_n122
private theorem qr_10_A_nok123 : qr_10_A_n123.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 29 16 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok115 qr_10_A_nok122
private def qr_10_A_n124 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨8379, 400⟩, ⟨267, 10⟩, ⟨259, 8⟩, ⟨29971, 800⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n108 qr_10_A_n123
private theorem qr_10_A_nok124 : qr_10_A_n124.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 13 8 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok108 qr_10_A_nok123
private def qr_10_A_n125 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨1063, 40⟩, ⟨31, 1⟩, ⟨129, 4⟩, ⟨2757, 80⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 10)) qr_10_A_n93 qr_10_A_n124
private theorem qr_10_A_nok125 : qr_10_A_n125.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 5 4 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok93 qr_10_A_nok124
private def qr_10_A_n126 : MapTree (QrCertSpec × Nat) := MapTree.node (some (⟨⟨16631, 800⟩, ⟨1061, 40⟩, ⟨129, 4⟩, ⟨59719, 1600⟩, ⟨0, 1⟩, ⟨1, 100⟩, true, false, false⟩, 18)) qr_10_A_n62 qr_10_A_n125
private theorem qr_10_A_nok126 : qr_10_A_n126.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 1 2 = true := MapTree.allAt_node (by decide +kernel) qr_10_A_nok62 qr_10_A_nok125

def qrTree_10_A : MapTree (QrCertSpec × Nat) := qr_10_A_n126
theorem qrTree_10_A_ok : qrTree_10_A.allAt (fun idx p => match chunk10.qrTab.get idx with | some qr => checkQrEntryFast p.1 p.2 qr | none => false) 1 2 = true := qr_10_A_nok126

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
