import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast4
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk17

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem envSpec_16_573_ok : (match chunk16.envTab.get 573 with | some e => checkEnvFast3 3 (⟨740, 1⟩, ⟨533601, 2000⟩, ⟨293101, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_594_ok : (match chunk16.envTab.get 594 with | some e => checkEnvFast3 3 (⟨770, 1⟩, ⟨501, 2⟩, ⟨601381, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_596_ok : (match chunk16.envTab.get 596 with | some e => checkEnvFast3 3 (⟨770, 1⟩, ⟨501, 2⟩, ⟨555101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_603_ok : (match chunk16.envTab.get 603 with | some e => checkEnvFast3 3 (⟨780, 1⟩, ⟨609031, 2000⟩, ⟨355031, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_604_ok : (match chunk16.envTab.get 604 with | some e => checkEnvFast3 3 (⟨780, 1⟩, ⟨254, 1⟩, ⟨562101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_629_ok : (match chunk16.envTab.get 629 with | some e => checkEnvFast3 3 (⟨810, 1⟩, ⟨583501, 2000⟩, ⟨319501, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_636_ok : (match chunk16.envTab.get 636 with | some e => checkEnvFast3 3 (⟨820, 1⟩, ⟨267, 1⟩, ⟨590901, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_645_ok : (match chunk16.envTab.get 645 with | some e => checkEnvFast3 3 (⟨830, 1⟩, ⟨597901, 2000⟩, ⟨327401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_660_ok : (match chunk16.envTab.get 660 with | some e => checkEnvFast3 3 (⟨850, 1⟩, ⟨277, 1⟩, ⟨612301, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_662_ok : (match chunk16.envTab.get 662 with | some e => checkEnvFast3 3 (⟨850, 1⟩, ⟨277, 1⟩, ⟨573001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_665_ok : (match chunk16.envTab.get 665 with | some e => checkEnvFast3 3 (⟨860, 1⟩, ⟨778501, 2000⟩, ⟨498001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_690_ok : (match chunk16.envTab.get 690 with | some e => checkEnvFast3 3 (⟨890, 1⟩, ⟨290, 1⟩, ⟨694761, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_694_ok : (match chunk16.envTab.get 694 with | some e => checkEnvFast3 3 (⟨890, 1⟩, ⟨290, 1⟩, ⟨600001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_715_ok : (match chunk16.envTab.get 715 with | some e => checkEnvFast3 3 (⟨922, 1⟩, ⟨719981, 2000⟩, ⟨419981, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_2_ok : (match chunk17.envTab.get 2 with | some e => checkEnvFast3 3 (⟨938, 1⟩, ⟨304, 1⟩, ⟨733361, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_12_ok : (match chunk17.envTab.get 12 with | some e => checkEnvFast3 3 (⟨954, 1⟩, ⟨309, 1⟩, ⟨688801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_21_ok : (match chunk17.envTab.get 21 with | some e => checkEnvFast3 3 (⟨970, 1⟩, ⟨700601, 2000⟩, ⟨386601, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_26_ok : (match chunk17.envTab.get 26 with | some e => checkEnvFast3 3 (⟨986, 1⟩, ⟨320, 1⟩, ⟨770421, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_29_ok : (match chunk17.envTab.get 29 with | some e => checkEnvFast3 3 (⟨986, 1⟩, ⟨711401, 2000⟩, ⟨391401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_46_ok : (match chunk17.envTab.get 46 with | some e => checkEnvFast3 3 (⟨1018, 1⟩, ⟨330, 1⟩, ⟨688001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_58_ok : (match chunk17.envTab.get 58 with | some e => checkEnvFast3 3 (⟨1050, 1⟩, ⟨341, 1⟩, ⟨820321, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_61_ok : (match chunk17.envTab.get 61 with | some e => checkEnvFast3 3 (⟨1050, 1⟩, ⟨757401, 2000⟩, ⟨416401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_71_ok : (match chunk17.envTab.get 71 with | some e => checkEnvFast3 3 (⟨1066, 1⟩, ⟨720001, 2000⟩, ⟨374001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_93_ok : (match chunk17.envTab.get 93 with | some e => checkEnvFast3 3 (⟨1114, 1⟩, ⟨803401, 2000⟩, ⟨441401, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_94_ok : (match chunk17.envTab.get 94 with | some e => checkEnvFast3 3 (⟨1114, 1⟩, ⟨362, 1⟩, ⟨752001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_100_ok : (match chunk17.envTab.get 100 with | some e => checkEnvFast3 3 (⟨1138, 1⟩, ⟨367, 1⟩, ⟨823201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_102_ok : (match chunk17.envTab.get 102 with | some e => checkEnvFast3 3 (⟨1138, 1⟩, ⟨367, 1⟩, ⟨771001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_118_ok : (match chunk17.envTab.get 118 with | some e => checkEnvFast3 3 (⟨1186, 1⟩, ⟨383, 1⟩, ⟨803001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_124_ok : (match chunk17.envTab.get 124 with | some e => checkEnvFast3 3 (⟨1210, 1⟩, ⟨391, 1⟩, ⟨874601, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_140_ok : (match chunk17.envTab.get 140 with | some e => checkEnvFast3 3 (⟨1258, 1⟩, ⟨407, 1⟩, ⟨908801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_143_ok : (match chunk17.envTab.get 143 with | some e => checkEnvFast3 3 (⟨1258, 1⟩, ⟨851001, 2000⟩, ⟨444001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_146_ok : (match chunk17.envTab.get 146 with | some e => checkEnvFast3 3 (⟨1282, 1⟩, ⟨415, 1⟩, ⟨1002701, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_149_ok : (match chunk17.envTab.get 149 with | some e => checkEnvFast3 3 (⟨1282, 1⟩, ⟨926001, 2000⟩, ⟨511001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_151_ok : (match chunk17.envTab.get 151 with | some e => checkEnvFast3 3 (⟨1282, 1⟩, ⟨867001, 2000⟩, ⟨452001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_163_ok : (match chunk17.envTab.get 163 with | some e => checkEnvFast3 3 (⟨1330, 1⟩, ⟨1040301, 2000⟩, ⟨610301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_17_173_ok : (match chunk17.envTab.get 173 with | some e => checkEnvFast3 3 (⟨1354, 1⟩, ⟨978201, 2000⟩, ⟨540201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
