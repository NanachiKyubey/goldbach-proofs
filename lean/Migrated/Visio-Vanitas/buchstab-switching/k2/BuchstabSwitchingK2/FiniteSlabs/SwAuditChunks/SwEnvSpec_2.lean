import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast4
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem envSpec_17_178_ok : (match chunk17.envTab.get 178 with | some e => checkEnvFast3 3 (⟨1378, 1⟩, ⟨446, 1⟩, ⟨1077821, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_183_ok : (match chunk17.envTab.get 183 with | some e => checkEnvFast3 3 (⟨1378, 1⟩, ⟨932001, 2000⟩, ⟨486001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_195_ok : (match chunk17.envTab.get 195 with | some e => checkEnvFast3 3 (⟨1426, 1⟩, ⟨1114881, 2000⟩, ⟨652881, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_203_ok : (match chunk17.envTab.get 203 with | some e => checkEnvFast3 3 (⟨1450, 1⟩, ⟨1133641, 2000⟩, ⟨663641, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_223_ok : (match chunk17.envTab.get 223 with | some e => checkEnvFast3 3 (⟨1498, 1⟩, ⟨1012001, 2000⟩, ⟨526001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_227_ok : (match chunk17.envTab.get 227 with | some e => checkEnvFast3 3 (⟨1522, 1⟩, ⟨1189461, 2000⟩, ⟨695461, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_235_ok : (match chunk17.envTab.get 235 with | some e => checkEnvFast3 3 (⟨1558, 1⟩, ⟨1219761, 2000⟩, ⟨717761, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_237_ok : (match chunk17.envTab.get 237 with | some e => checkEnvFast3 3 (⟨1558, 1⟩, ⟨1127201, 2000⟩, ⟨625201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_239_ok : (match chunk17.envTab.get 239 with | some e => checkEnvFast3 3 (⟨1558, 1⟩, ⟨1056001, 2000⟩, ⟨554001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_263_ok : (match chunk17.envTab.get 263 with | some e => checkEnvFast3 3 (⟨1666, 1⟩, ⟨1129001, 2000⟩, ⟨592001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_268_ok : (match chunk17.envTab.get 268 with | some e => checkEnvFast3 3 (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1231001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_270_ok : (match chunk17.envTab.get 270 with | some e => checkEnvFast3 3 (⟨1702, 1⟩, ⟨549, 1⟩, ⟨1153001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_279_ok : (match chunk17.envTab.get 279 with | some e => checkEnvFast3 3 (⟨1738, 1⟩, ⟨1177001, 2000⟩, ⟨616001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_10_ok : (match chunk18.envTab.get 10 with | some e => checkEnvFast3 3 (⟨1810, 1⟩, ⟨585, 1⟩, ⟨1415901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_15_ok : (match chunk18.envTab.get 15 with | some e => checkEnvFast3 3 (⟨1810, 1⟩, ⟨1225001, 2000⟩, ⟨640001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_21_ok : (match chunk18.envTab.get 21 with | some e => checkEnvFast3 3 (⟨1846, 1⟩, ⟨1333801, 2000⟩, ⟨736801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_38_ok : (match chunk18.envTab.get 38 with | some e => checkEnvFast3 3 (⟨1918, 1⟩, ⟨621, 1⟩, ⟨1297001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_58_ok : (match chunk18.envTab.get 58 with | some e => checkEnvFast3 3 (⟨2026, 1⟩, ⟨656, 1⟩, ⟨1583901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_66_ok : (match chunk18.envTab.get 66 with | some e => checkEnvFast3 3 (⟨2062, 1⟩, ⟨668, 1⟩, ⟨1612041, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_71_ok : (match chunk18.envTab.get 71 with | some e => checkEnvFast3 3 (⟨2062, 1⟩, ⟨1394001, 2000⟩, ⟨726001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_83_ok : (match chunk18.envTab.get 83 with | some e => checkEnvFast3 3 (⟨2134, 1⟩, ⟨1667861, 2000⟩, ⟨975861, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_87_ok : (match chunk18.envTab.get 87 with | some e => checkEnvFast3 3 (⟨2134, 1⟩, ⟨1442001, 2000⟩, ⟨750001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_94_ok : (match chunk18.envTab.get 94 with | some e => checkEnvFast3 3 (⟨2188, 1⟩, ⟨704, 1⟩, ⟨1484001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_95_ok : (match chunk18.envTab.get 95 with | some e => checkEnvFast3 3 (⟨2188, 1⟩, ⟨1484001, 2000⟩, ⟨780001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_98_ok : (match chunk18.envTab.get 98 with | some e => checkEnvFast3 3 (⟨2242, 1⟩, ⟨722, 1⟩, ⟨1755521, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_101_ok : (match chunk18.envTab.get 101 with | some e => checkEnvFast3 3 (⟨2242, 1⟩, ⟨1622401, 2000⟩, ⟨900401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_109_ok : (match chunk18.envTab.get 109 with | some e => checkEnvFast3 3 (⟨2296, 1⟩, ⟨1661801, 2000⟩, ⟨922801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_111_ok : (match chunk18.envTab.get 111 with | some e => checkEnvFast3 3 (⟨2296, 1⟩, ⟨1557001, 2000⟩, ⟨818001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_125_ok : (match chunk18.envTab.get 125 with | some e => checkEnvFast3 3 (⟨2404, 1⟩, ⟨1739001, 2000⟩, ⟨964001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_132_ok : (match chunk18.envTab.get 132 with | some e => checkEnvFast3 3 (⟨2458, 1⟩, ⟨793, 1⟩, ⟨1777601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_157_ok : (match chunk18.envTab.get 157 with | some e => checkEnvFast3 3 (⟨2620, 1⟩, ⟨1894001, 2000⟩, ⟨1048001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_162_ok : (match chunk18.envTab.get 162 with | some e => checkEnvFast3 3 (⟨2674, 1⟩, ⟨864, 1⟩, ⟨2091981, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_167_ok : (match chunk18.envTab.get 167 with | some e => checkEnvFast3 3 (⟨2674, 1⟩, ⟨1810001, 2000⟩, ⟨946001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_170_ok : (match chunk18.envTab.get 170 with | some e => checkEnvFast3 3 (⟨2728, 1⟩, ⟨882, 1⟩, ⟨2133961, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_172_ok : (match chunk18.envTab.get 172 with | some e => checkEnvFast3 3 (⟨2728, 1⟩, ⟨882, 1⟩, ⟨1971201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_173_ok : (match chunk18.envTab.get 173 with | some e => checkEnvFast3 3 (⟨2728, 1⟩, ⟨1971201, 2000⟩, ⟨1089201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
