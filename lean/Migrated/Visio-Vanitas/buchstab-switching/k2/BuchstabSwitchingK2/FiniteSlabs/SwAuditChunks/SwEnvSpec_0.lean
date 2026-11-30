import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwEnvFast4
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk01
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

theorem envSpec_01_107_ok : (match chunk01.envTab.get 107 with | some e => checkEnvFast3 12 (⟨177, 4⟩, ⟨2195, 128⟩, ⟨565, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_117_ok : (match chunk01.envTab.get 117 with | some e => checkEnvFast3 12 (⟨355, 8⟩, ⟨2203, 128⟩, ⟨567, 32⟩, ⟨65, 128⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_213_ok : (match chunk01.envTab.get 213 with | some e => checkEnvFast3 12 (⟨46, 1⟩, ⟨1081, 64⟩, ⟨137, 8⟩, ⟨15, 64⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_277_ok : (match chunk01.envTab.get 277 with | some e => checkEnvFast3 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨43, 2⟩, ⟨1, 100⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_280_ok : (match chunk01.envTab.get 280 with | some e => checkEnvFast3 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨1285, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_283_ok : (match chunk01.envTab.get 283 with | some e => checkEnvFast3 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨1209, 64⟩, ⟨1, 100⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_285_ok : (match chunk01.envTab.get 285 with | some e => checkEnvFast3 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨571, 32⟩, ⟨1, 100⟩, ⟨35, 64⟩) e | none => false) = true := by decide +kernel
theorem envSpec_01_288_ok : (match chunk01.envTab.get 288 with | some e => checkEnvFast3 12 (⟨95, 2⟩, ⟨67, 4⟩, ⟨2205, 128⟩, ⟨1, 100⟩, ⟨61, 256⟩) e | none => false) = true := by decide +kernel
theorem envSpec_03_1749_ok : (match chunk03.envTab.get 1749 with | some e => checkEnvFast3 9 (⟨987, 16⟩, ⟨43, 2⟩, ⟨1175, 48⟩, ⟨1, 40⟩, ⟨4, 5⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_371_ok : (match chunk16.envTab.get 371 with | some e => checkEnvFast3 3 (⟨502, 1⟩, ⟨392361, 2000⟩, ⟨229361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_373_ok : (match chunk16.envTab.get 373 with | some e => checkEnvFast3 3 (⟨502, 1⟩, ⟨362201, 2000⟩, ⟨199201, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_379_ok : (match chunk16.envTab.get 379 with | some e => checkEnvFast3 3 (⟨510, 1⟩, ⟨398551, 2000⟩, ⟨233051, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_382_ok : (match chunk16.envTab.get 382 with | some e => checkEnvFast3 3 (⟨510, 1⟩, ⟨331, 2⟩, ⟨344501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_387_ok : (match chunk16.envTab.get 387 with | some e => checkEnvFast3 3 (⟨518, 1⟩, ⟨404971, 2000⟩, ⟨236971, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_399_ok : (match chunk16.envTab.get 399 with | some e => checkEnvFast3 3 (⟨526, 1⟩, ⟨355501, 2000⟩, ⟨185001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_402_ok : (match chunk16.envTab.get 402 with | some e => checkEnvFast3 3 (⟨534, 1⟩, ⟨347, 2⟩, ⟨417311, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_404_ok : (match chunk16.envTab.get 404 with | some e => checkEnvFast3 3 (⟨534, 1⟩, ⟨347, 2⟩, ⟨385201, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_413_ok : (match chunk16.envTab.get 413 with | some e => checkEnvFast3 3 (⟨542, 1⟩, ⟨391001, 2000⟩, ⟨215001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_419_ok : (match chunk16.envTab.get 419 with | some e => checkEnvFast3 3 (⟨550, 1⟩, ⟨429691, 2000⟩, ⟨251191, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_421_ok : (match chunk16.envTab.get 421 with | some e => checkEnvFast3 3 (⟨550, 1⟩, ⟨396801, 2000⟩, ⟨218301, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_446_ok : (match chunk16.envTab.get 446 with | some e => checkEnvFast3 3 (⟨580, 1⟩, ⟨188, 1⟩, ⟨392001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_460_ok : (match chunk16.envTab.get 460 with | some e => checkEnvFast3 3 (⟨600, 1⟩, ⟨389, 2⟩, ⟨433101, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_462_ok : (match chunk16.envTab.get 462 with | some e => checkEnvFast3 3 (⟨600, 1⟩, ⟨389, 2⟩, ⟨405501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_463_ok : (match chunk16.envTab.get 463 with | some e => checkEnvFast3 3 (⟨600, 1⟩, ⟨405501, 2000⟩, ⟨211001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_470_ok : (match chunk16.envTab.get 470 with | some e => checkEnvFast3 3 (⟨610, 1⟩, ⟨198, 1⟩, ⟨412001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_483_ok : (match chunk16.envTab.get 483 with | some e => checkEnvFast3 3 (⟨630, 1⟩, ⟨492201, 2000⟩, ⟨287701, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_486_ok : (match chunk16.envTab.get 486 with | some e => checkEnvFast3 3 (⟨630, 1⟩, ⟨409, 2⟩, ⟨425501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_487_ok : (match chunk16.envTab.get 487 with | some e => checkEnvFast3 3 (⟨630, 1⟩, ⟨425501, 2000⟩, ⟨221001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_507_ok : (match chunk16.envTab.get 507 with | some e => checkEnvFast3 3 (⟨660, 1⟩, ⟨515651, 2000⟩, ⟨301151, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_508_ok : (match chunk16.envTab.get 508 with | some e => checkEnvFast3 3 (⟨660, 1⟩, ⟨429, 2⟩, ⟨476001, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_515_ok : (match chunk16.envTab.get 515 with | some e => checkEnvFast3 3 (⟨670, 1⟩, ⟨523571, 2000⟩, ⟨306071, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_540_ok : (match chunk16.envTab.get 540 with | some e => checkEnvFast3 3 (⟨700, 1⟩, ⟨455, 2⟩, ⟨504801, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_542_ok : (match chunk16.envTab.get 542 with | some e => checkEnvFast3 3 (⟨700, 1⟩, ⟨455, 2⟩, ⟨472501, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_546_ok : (match chunk16.envTab.get 546 with | some e => checkEnvFast3 3 (⟨710, 1⟩, ⟨231, 1⟩, ⟨554441, 2000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_551_ok : (match chunk16.envTab.get 551 with | some e => checkEnvFast3 3 (⟨710, 1⟩, ⟨479001, 2000⟩, ⟨248001, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel
theorem envSpec_16_555_ok : (match chunk16.envTab.get 555 with | some e => checkEnvFast3 3 (⟨720, 1⟩, ⟨562361, 2000⟩, ⟨328361, 1000⟩, ⟨1, 100⟩, ⟨1, 100⟩) e | none => false) = true := by decide +kernel

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
