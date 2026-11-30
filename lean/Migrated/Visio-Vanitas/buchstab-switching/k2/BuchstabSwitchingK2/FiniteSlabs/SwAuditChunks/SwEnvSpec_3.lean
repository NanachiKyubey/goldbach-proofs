import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast4
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk02
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk04
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk06
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk07
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk09
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk13
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk18

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem envSpec_18_191_ok : (match chunk18.envTab.get 191 with | some e => checkEnvFast3 3 (⟨2836, 1⟩, ⟨1918001, 2000⟩, ⟨1000001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_220_ok : (match chunk18.envTab.get 220 with | some e => checkEnvFast3 3 (⟨3136, 1⟩, ⟨1010, 1⟩, ⟨2269401, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_221_ok : (match chunk18.envTab.get 221 with | some e => checkEnvFast3 3 (⟨3136, 1⟩, ⟨2269401, 2000⟩, ⟨1259401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_223_ok : (match chunk18.envTab.get 223 with | some e => checkEnvFast3 3 (⟨3136, 1⟩, ⟨2126001, 2000⟩, ⟨1116001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_229_ok : (match chunk18.envTab.get 229 with | some e => checkEnvFast3 3 (⟨3211, 1⟩, ⟨2323601, 2000⟩, ⟨1289601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_230_ok : (match chunk18.envTab.get 230 with | some e => checkEnvFast3 3 (⟨3211, 1⟩, ⟨1034, 1⟩, ⟨2177001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_231_ok : (match chunk18.envTab.get 231 with | some e => checkEnvFast3 3 (⟨3211, 1⟩, ⟨2177001, 2000⟩, ⟨1143001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_236_ok : (match chunk18.envTab.get 236 with | some e => checkEnvFast3 3 (⟨3286, 1⟩, ⟨1059, 1⟩, ⟨2377201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_237_ok : (match chunk18.envTab.get 237 with | some e => checkEnvFast3 3 (⟨3286, 1⟩, ⟨2377201, 2000⟩, ⟨1318201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_246_ok : (match chunk18.envTab.get 246 with | some e => checkEnvFast3 3 (⟨3361, 1⟩, ⟨1084, 1⟩, ⟨2277001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_254_ok : (match chunk18.envTab.get 254 with | some e => checkEnvFast3 3 (⟨3436, 1⟩, ⟨1109, 1⟩, ⟨2327001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_260_ok : (match chunk18.envTab.get 260 with | some e => checkEnvFast3 3 (⟨3511, 1⟩, ⟨1133, 1⟩, ⟨2538801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_261_ok : (match chunk18.envTab.get 261 with | some e => checkEnvFast3 3 (⟨3511, 1⟩, ⟨2538801, 2000⟩, ⟨1405801, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_268_ok : (match chunk18.envTab.get 268 with | some e => checkEnvFast3 3 (⟨3586, 1⟩, ⟨1158, 1⟩, ⟨2592201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_279_ok : (match chunk18.envTab.get 279 with | some e => checkEnvFast3 3 (⟨3635, 1⟩, ⟨2452001, 2000⟩, ⟨1269001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_287_ok : (match chunk18.envTab.get 287 with | some e => checkEnvFast3 3 (⟨3685, 1⟩, ⟨2486001, 2000⟩, ⟨1287001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_1173_ok : (match chunk01.envTab.get 1173 with | some e => checkEnvFast22 9 (⟨471, 8⟩, ⟨5617, 240⟩, ⟨593, 24⟩, ⟨4, 5⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_1303_ok : (match chunk01.envTab.get 1303 with | some e => checkEnvFast22 6 (⟨1893, 32⟩, ⟨8841, 320⟩, ⟨1061, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_02_795_ok : (match chunk02.envTab.get 795 with | some e => checkEnvFast22 9 (⟨7609, 128⟩, ⟨165, 8⟩, ⟨16819, 768⟩, ⟨1, 40⟩, ⟨979, 1536⟩) e | none => false) = true := by decide +kernel
theorem envSpec_02_1126_ok : (match chunk02.envTab.get 1126 with | some e => checkEnvFast22 9 (⟨15239, 256⟩, ⟨83, 4⟩, ⟨12103, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_02_1163_ok : (match chunk02.envTab.get 1163 with | some e => checkEnvFast22 9 (⟨15241, 256⟩, ⟨83, 4⟩, ⟨33803, 1536⟩, ⟨1, 40⟩, ⟨1931, 3072⟩) e | none => false) = true := by decide +kernel
theorem envSpec_02_1248_ok : (match chunk02.envTab.get 1248 with | some e => checkEnvFast22 9 (⟨15247, 256⟩, ⟨83, 4⟩, ⟨13839, 512⟩, ⟨1, 40⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_03_2036_ok : (match chunk03.envTab.get 2036 with | some e => checkEnvFast22 12 (⟨1991, 32⟩, ⟨9291, 320⟩, ⟨1115, 32⟩, ⟨4, 5⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_04_1362_ok : (match chunk04.envTab.get 1362 with | some e => checkEnvFast22 9 (⟨261, 4⟩, ⟨91, 4⟩, ⟨193, 8⟩, ⟨1, 40⟩, ⟨1, 40⟩) e | none => false) = true := by decide +kernel
theorem envSpec_06_73_ok : (match chunk06.envTab.get 73 with | some e => checkEnvFast22 9 (⟨1249, 16⟩, ⟨1133, 32⟩, ⟨705, 16⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_06_383_ok : (match chunk06.envTab.get 383 with | some e => checkEnvFast22 9 (⟨79, 1⟩, ⟨24843, 800⟩, ⟨14043, 400⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_06_762_ok : (match chunk06.envTab.get 762 with | some e => checkEnvFast22 9 (⟨5081, 64⟩, ⟨18497, 640⟩, ⟨9817, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_07_838_ok : (match chunk07.envTab.get 838 with | some e => checkEnvFast22 12 (⟨83, 1⟩, ⟨227, 8⟩, ⟨1209, 40⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_07_1402_ok : (match chunk07.envTab.get 1402 with | some e => checkEnvFast22 9 (⟨2719, 32⟩, ⟨9923, 320⟩, ⟨5263, 160⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_09_341_ok : (match chunk09.envTab.get 341 with | some e => checkEnvFast22 9 (⟨1459, 16⟩, ⟨57429, 1600⟩, ⟨32429, 800⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_10_233_ok : (match chunk10.envTab.get 233 with | some e => checkEnvFast22 9 (⟨1585, 16⟩, ⟨67, 2⟩, ⟨12399, 320⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_11_320_ok : (match chunk11.envTab.get 320 with | some e => checkEnvFast22 9 (⟨881, 8⟩, ⟨149, 4⟩, ⟨538581, 12500⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_12_356_ok : (match chunk12.envTab.get 356 with | some e => checkEnvFast22 3 (⟨539, 4⟩, ⟨45, 1⟩, ⟨30469, 500⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_13_583_ok : (match chunk13.envTab.get 583 with | some e => checkEnvFast22 6 (⟨166, 1⟩, ⟨59313, 1000⟩, ⟨7922, 125⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_575_ok : (match chunk16.envTab.get 575 with | some e => checkEnvFast22 3 (⟨740, 1⟩, ⟨499501, 2000⟩, ⟨259001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_18_84_ok : (match chunk18.envTab.get 84 with | some e => checkEnvFast22 3 (⟨2134, 1⟩, ⟨692, 1⟩, ⟨1540201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
