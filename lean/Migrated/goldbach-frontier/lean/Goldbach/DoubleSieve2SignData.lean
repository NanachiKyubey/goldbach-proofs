import Goldbach.DoubleSieve2Table
import Goldbach.DoubleSieve2SignDataP00
import Goldbach.DoubleSieve2SignDataP01
import Goldbach.DoubleSieve2SignDataP02
import Goldbach.DoubleSieve2SignDataP03
import Goldbach.DoubleSieve2SignDataP04
import Goldbach.DoubleSieve2SignDataP05
import Goldbach.DoubleSieve2SignDataP06
import Goldbach.DoubleSieve2SignDataP07
import Goldbach.DoubleSieve2SignDataP08
import Goldbach.DoubleSieve2SignDataM00
import Goldbach.DoubleSieve2SignDataM01
import Goldbach.DoubleSieve2SignDataM02
import Goldbach.DoubleSieve2SignDataM03
import Goldbach.DoubleSieve2SignDataM04
import Goldbach.DoubleSieve2SignDataM05
import Goldbach.DoubleSieve2SignDataM06
import Goldbach.DoubleSieve2SignDataM07
import Goldbach.DoubleSieve2SignDataM08
import Goldbach.DoubleSieve2SignDataMass00
import Goldbach.DoubleSieve2SignDataMass01
import Goldbach.DoubleSieve2SignDataMass02
import Goldbach.DoubleSieve2SignDataMass03
import Goldbach.DoubleSieve2SignDataMass04
import Goldbach.DoubleSieve2SignDataWF

/-!
# Double sieve 2: sign certificates and overshoot mass of the final tables (module S2-data)

Joins of the chunk checks of the shards `Goldbach/DoubleSieve2SignData{P,M,Mass}NN.lean` and `…WF.lean` into the statements of
the module, for the tables `dsTau2Minus` and `dsTau2Plus` of `Goldbach/DoubleSieve2Table.lean` (packed words in
`Goldbach/DoubleSieve2SignDataWords.lean`, witness SHA-256 `89268868be3bc913d7da2e0b468ef038b8c5bd6feeae1ba4cda7aff62f328a2e`).
Stable names (namespace `Goldbach`):

* `ds2TableOK_dsTau2Minus`, `ds2TableOK_dsTau2Plus` (in `Goldbach/DoubleSieve2Table.lean`),
* `ds2SignMinus_dsTau2Minus : ds2SignMinus dsTau2Minus`,
* `ds2SignPlus_dsTau2Plus : ds2SignPlus dsTau2Plus`,
* `ds2RMassK_two_dsTau2Minus_le : ds2RMassK dsTau2Minus 2 ≤ 6494268902339624695068963829 / 10 ^ 30`,
* `ds2RMassK_five_dsTau2Minus_le : ds2RMassK dsTau2Minus 5 ≤ 25182054389934779522034757749 / 10 ^ 30`,
* `ds2RMass_dsTau2Minus_le : ds2RMass dsTau2Minus ≤ 31676323292274404217103721578 / 10 ^ 30`
  (the sum, `≈ 0.0316763233`; the two parts are `≈ 0.0064942689` and `≈ 0.0251820544`).

The same facts for the storage form `ds2TableOf tabM1 … tabM4` / `ds2TableOf tabP1 … tabP4` are in namespace
`Goldbach.DS2Sign`: `signPlus`, `signMinus`, `tableOKM`, `tableOKP`, `rmass2`, `rmass5`, `rmass`, with the intermediate sums `allP`,
`allM` (`ds2Chunk0 … 44 336 = true`), `rsum44 … rsum67`, `rtail44 … rtail67`, `rsumAll`, `r_two`, and `wfP`, `wfM`
(`ds2TabWF … = true`, in the `…WF` shard).

Layout: 101 sign chunks per polarity (files `P00 … P08` for the majorant, `M00 … M08` for
the minorant) as `decide +kernel` proofs of `ds2Chunk0/ds2Chunk1/ds2Chunk … = true`, 60 overshoot chunks (`Mass00 … Mass04`:
`ds2RChunk … = N` for the five-cell boxes by first and second cell, and `ds2RChunk2 … = N` for the two-cell boxes), joined by the
S2-core lemmas `ds2Chunk0_join`, `ds2Chunk0_one`, `ds2Chunk1_join`, `ds2Chunk1_one`, `ds2Chunk_join`, `ds2RChunk_join`,
`ds2RChunk_top`, `ds2RChunk0_join`, `ds2RChunk0_one` and the final lemmas `ds2SignPlus_of_chunks`, `ds2SignMinus_of_chunks`,
`ds2RMassK_five_le_of_chunks`, `ds2RMassK_two_le_of_chunk`, `ds2RMass_le_of_chunks` of `Goldbach/DoubleSieve2Sign.lean`.

The joins are term proofs: never `rw` with join or chunk equations whose arguments are numerals (a candidate that does not match
makes the elaborator unfold and evaluate the chunk sums).
-/

namespace Goldbach.DS2Sign

theorem allP : ds2Chunk0 tabP1 tabP2 tabP3 tabP4 true 44 336 = true :=
  (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 44 45 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 44 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 44 45 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 44 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 44 44 45 336 sP_ck_44_44_44_45 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 44 45 46 336 sP_ck_44_44_45_46 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 44 46 48 336 sP_ck_44_44_46_48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 44 48 52 336 sP_ck_44_44_48_52 sP_ck_44_44_52_336))))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 45 46 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 45 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 45 45 46 336 sP_ck_44_45_45_46 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 45 46 48 336 sP_ck_44_45_46_48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 45 48 52 336 sP_ck_44_45_48_52 sP_ck_44_45_52_336)))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 46 47 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 46 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 46 46 48 336 sP_ck_44_46_46_48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 46 48 53 336 sP_ck_44_46_48_53 sP_ck_44_46_53_336))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 47 48 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 47 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 47 47 51 336 sP_ck_44_47_47_51 sP_ck_44_47_51_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 48 49 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 48 48 53 336 sP_ck_44_48_48_53 sP_ck_44_48_53_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 49 50 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 44 49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 44 49 49 58 336 sP_ck_44_49_49_58 sP_ck_44_49_58_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 50 51 336 sP_c1_44_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 51 52 336 sP_c1_44_51_52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 52 54 336 sP_c1_44_52_54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 44 54 58 336 sP_c1_44_54_58 sP_c1_44_58_336))))))))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 45 46 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 45 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 45 46 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 45 45 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 45 45 47 336 sP_ck_45_45_45_47 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 45 47 50 336 sP_ck_45_45_47_50 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 45 50 63 336 sP_ck_45_45_50_63 sP_ck_45_45_63_336)))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 46 47 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 45 46 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 46 46 49 336 sP_ck_45_46_46_49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 46 49 56 336 sP_ck_45_46_49_56 sP_ck_45_46_56_336))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 47 48 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 45 47 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 47 47 51 336 sP_ck_45_47_47_51 sP_ck_45_47_51_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 48 49 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 45 48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 48 48 54 336 sP_ck_45_48_48_54 sP_ck_45_48_54_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 49 50 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 45 49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 45 49 49 62 336 sP_ck_45_49_49_62 sP_ck_45_49_62_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 50 51 336 sP_c1_45_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 51 52 336 sP_c1_45_51_52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 52 54 336 sP_c1_45_52_54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 45 54 58 336 sP_c1_45_54_58 sP_c1_45_58_336)))))))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 46 47 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 46 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 46 47 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 46 46 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 46 46 46 49 336 sP_ck_46_46_46_49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 46 46 49 57 336 sP_ck_46_46_49_57 sP_ck_46_46_57_336))) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 47 48 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 46 47 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 46 47 47 51 336 sP_ck_46_47_47_51 sP_ck_46_47_51_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 48 49 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 46 48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 46 48 48 54 336 sP_ck_46_48_48_54 sP_ck_46_48_54_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 49 50 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 46 49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 46 49 49 66 336 sP_ck_46_49_49_66 sP_ck_46_49_66_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 50 51 336 sP_c1_46_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 51 52 336 sP_c1_46_51_52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 52 54 336 sP_c1_46_52_54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 46 54 58 336 sP_c1_46_54_58 sP_c1_46_58_336))))))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 47 48 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 47 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 47 48 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 47 47 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 47 47 47 51 336 sP_ck_47_47_47_51 sP_ck_47_47_51_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 48 49 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 47 48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 47 48 48 55 336 sP_ck_47_48_48_55 sP_ck_47_48_55_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 49 50 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 47 49 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 47 49 49 73 336 sP_ck_47_49_49_73 sP_ck_47_49_73_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 50 51 336 sP_c1_47_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 51 52 336 sP_c1_47_51_52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 52 54 336 sP_c1_47_52_54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 47 54 59 336 sP_c1_47_54_59 sP_c1_47_59_336)))))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 48 49 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 48 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 48 49 336 (ds2Chunk1_one tabP1 tabP2 tabP3 tabP4 true 48 48 (ds2Chunk_join tabP1 tabP2 tabP3 tabP4 true 48 48 48 56 336 sP_ck_48_48_48_56 sP_ck_48_48_56_336)) (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 49 50 336 sP_c1_48_49_50 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 50 51 336 sP_c1_48_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 51 52 336 sP_c1_48_51_52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 52 54 336 sP_c1_48_52_54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 48 54 59 336 sP_c1_48_54_59 sP_c1_48_59_336))))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 49 50 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 49 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 49 49 50 336 sP_c1_49_49_50 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 49 50 51 336 sP_c1_49_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 49 51 53 336 sP_c1_49_51_53 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 49 53 57 336 sP_c1_49_53_57 sP_c1_49_57_336))))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 50 51 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 50 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 50 50 51 336 sP_c1_50_50_51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 50 51 53 336 sP_c1_50_51_53 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 50 53 57 336 sP_c1_50_53_57 sP_c1_50_57_336)))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 51 52 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 51 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 51 51 53 336 sP_c1_51_51_53 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 51 53 58 336 sP_c1_51_53_58 sP_c1_51_58_336))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 52 53 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 52 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 52 52 55 336 sP_c1_52_52_55 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 52 55 67 336 sP_c1_52_55_67 sP_c1_52_67_336))) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 53 54 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 53 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 53 53 59 336 sP_c1_53_53_59 sP_c1_53_59_336)) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 54 55 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 54 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 54 54 63 336 sP_c1_54_54_63 sP_c1_54_63_336)) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 55 56 336 (ds2Chunk0_one tabP1 tabP2 tabP3 tabP4 true 55 (ds2Chunk1_join tabP1 tabP2 tabP3 tabP4 true 55 55 91 336 sP_c1_55_55_91 sP_c1_55_91_336)) (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 56 57 336 sP_c0_56_57 (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 57 58 336 sP_c0_57_58 (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 58 60 336 sP_c0_58_60 (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 60 64 336 sP_c0_60_64 (ds2Chunk0_join tabP1 tabP2 tabP3 tabP4 true 64 83 336 sP_c0_64_83 sP_c0_83_336)))))))))))))))))

theorem allM : ds2Chunk0 tabM1 tabM2 tabM3 tabM4 false 44 336 = true :=
  (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 44 45 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 44 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 44 45 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 44 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 44 44 45 336 sM_ck_44_44_44_45 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 44 45 46 336 sM_ck_44_44_45_46 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 44 46 48 336 sM_ck_44_44_46_48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 44 48 52 336 sM_ck_44_44_48_52 sM_ck_44_44_52_336))))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 45 46 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 45 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 45 45 46 336 sM_ck_44_45_45_46 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 45 46 48 336 sM_ck_44_45_46_48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 45 48 52 336 sM_ck_44_45_48_52 sM_ck_44_45_52_336)))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 46 47 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 46 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 46 46 48 336 sM_ck_44_46_46_48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 46 48 53 336 sM_ck_44_46_48_53 sM_ck_44_46_53_336))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 47 48 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 47 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 47 47 51 336 sM_ck_44_47_47_51 sM_ck_44_47_51_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 48 49 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 48 48 53 336 sM_ck_44_48_48_53 sM_ck_44_48_53_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 49 50 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 44 49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 44 49 49 58 336 sM_ck_44_49_49_58 sM_ck_44_49_58_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 50 51 336 sM_c1_44_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 51 52 336 sM_c1_44_51_52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 52 54 336 sM_c1_44_52_54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 44 54 58 336 sM_c1_44_54_58 sM_c1_44_58_336))))))))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 45 46 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 45 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 45 46 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 45 45 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 45 45 47 336 sM_ck_45_45_45_47 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 45 47 50 336 sM_ck_45_45_47_50 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 45 50 63 336 sM_ck_45_45_50_63 sM_ck_45_45_63_336)))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 46 47 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 45 46 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 46 46 49 336 sM_ck_45_46_46_49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 46 49 56 336 sM_ck_45_46_49_56 sM_ck_45_46_56_336))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 47 48 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 45 47 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 47 47 51 336 sM_ck_45_47_47_51 sM_ck_45_47_51_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 48 49 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 45 48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 48 48 54 336 sM_ck_45_48_48_54 sM_ck_45_48_54_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 49 50 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 45 49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 45 49 49 62 336 sM_ck_45_49_49_62 sM_ck_45_49_62_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 50 51 336 sM_c1_45_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 51 52 336 sM_c1_45_51_52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 52 54 336 sM_c1_45_52_54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 45 54 58 336 sM_c1_45_54_58 sM_c1_45_58_336)))))))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 46 47 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 46 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 46 47 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 46 46 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 46 46 46 49 336 sM_ck_46_46_46_49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 46 46 49 57 336 sM_ck_46_46_49_57 sM_ck_46_46_57_336))) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 47 48 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 46 47 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 46 47 47 51 336 sM_ck_46_47_47_51 sM_ck_46_47_51_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 48 49 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 46 48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 46 48 48 54 336 sM_ck_46_48_48_54 sM_ck_46_48_54_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 49 50 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 46 49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 46 49 49 66 336 sM_ck_46_49_49_66 sM_ck_46_49_66_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 50 51 336 sM_c1_46_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 51 52 336 sM_c1_46_51_52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 52 54 336 sM_c1_46_52_54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 46 54 58 336 sM_c1_46_54_58 sM_c1_46_58_336))))))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 47 48 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 47 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 47 48 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 47 47 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 47 47 47 51 336 sM_ck_47_47_47_51 sM_ck_47_47_51_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 48 49 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 47 48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 47 48 48 55 336 sM_ck_47_48_48_55 sM_ck_47_48_55_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 49 50 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 47 49 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 47 49 49 73 336 sM_ck_47_49_49_73 sM_ck_47_49_73_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 50 51 336 sM_c1_47_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 51 52 336 sM_c1_47_51_52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 52 54 336 sM_c1_47_52_54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 47 54 59 336 sM_c1_47_54_59 sM_c1_47_59_336)))))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 48 49 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 48 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 48 49 336 (ds2Chunk1_one tabM1 tabM2 tabM3 tabM4 false 48 48 (ds2Chunk_join tabM1 tabM2 tabM3 tabM4 false 48 48 48 56 336 sM_ck_48_48_48_56 sM_ck_48_48_56_336)) (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 49 50 336 sM_c1_48_49_50 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 50 51 336 sM_c1_48_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 51 52 336 sM_c1_48_51_52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 52 54 336 sM_c1_48_52_54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 48 54 59 336 sM_c1_48_54_59 sM_c1_48_59_336))))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 49 50 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 49 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 49 49 50 336 sM_c1_49_49_50 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 49 50 51 336 sM_c1_49_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 49 51 53 336 sM_c1_49_51_53 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 49 53 57 336 sM_c1_49_53_57 sM_c1_49_57_336))))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 50 51 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 50 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 50 50 51 336 sM_c1_50_50_51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 50 51 53 336 sM_c1_50_51_53 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 50 53 57 336 sM_c1_50_53_57 sM_c1_50_57_336)))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 51 52 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 51 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 51 51 53 336 sM_c1_51_51_53 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 51 53 58 336 sM_c1_51_53_58 sM_c1_51_58_336))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 52 53 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 52 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 52 52 55 336 sM_c1_52_52_55 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 52 55 67 336 sM_c1_52_55_67 sM_c1_52_67_336))) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 53 54 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 53 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 53 53 59 336 sM_c1_53_53_59 sM_c1_53_59_336)) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 54 55 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 54 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 54 54 63 336 sM_c1_54_54_63 sM_c1_54_63_336)) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 55 56 336 (ds2Chunk0_one tabM1 tabM2 tabM3 tabM4 false 55 (ds2Chunk1_join tabM1 tabM2 tabM3 tabM4 false 55 55 91 336 sM_c1_55_55_91 sM_c1_55_91_336)) (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 56 57 336 sM_c0_56_57 (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 57 58 336 sM_c0_57_58 (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 58 60 336 sM_c0_58_60 (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 60 64 336 sM_c0_60_64 (ds2Chunk0_join tabM1 tabM2 tabM3 tabM4 false 64 83 336 sM_c0_64_83 sM_c0_83_336)))))))))))))))))

theorem signPlus : ds2SignPlus (ds2TableOf tabP1 tabP2 tabP3 tabP4) := ds2SignPlus_of_chunks wfP allP
theorem signMinus : ds2SignMinus (ds2TableOf tabM1 tabM2 tabM3 tabM4) := ds2SignMinus_of_chunks wfM allM

theorem rsum44 : ds2RChunk tabM1 tabM2 tabM3 tabM4 44 44 336 = 3963622297807307273909317754 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 44 45 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_44_45 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 45 46 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_45_46 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 46 47 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_46_47 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 47 49 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_47_49 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 49 51 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_49_51 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 51 54 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_51_54 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 44 54 58 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_44_54_58 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 44 58).trans r_44_58_73)).trans (by norm_num : (543796455419664401718900901 : ℕ) + 188727649268353152720056769 = 732524104688017554438957670)))).trans (by norm_num : (849869601572550572318727641 : ℕ) + 732524104688017554438957670 = 1582393706260568126757685311)))).trans (by norm_num : (643867619361354518569270767 : ℕ) + 1582393706260568126757685311 = 2226261325621922645326956078)))).trans (by norm_num : (714441733263648885454423031 : ℕ) + 2226261325621922645326956078 = 2940703058885571530781379109)))).trans (by norm_num : (384981878568878918024285707 : ℕ) + 2940703058885571530781379109 = 3325684937454450448805664816)))).trans (by norm_num : (415696594639656376821196900 : ℕ) + 3325684937454450448805664816 = 3741381532094106825626861716)))).trans (by norm_num : (222240765713200448282456038 : ℕ) + 3741381532094106825626861716 = 3963622297807307273909317754)))

theorem rsum45 : ds2RChunk tabM1 tabM2 tabM3 tabM4 45 45 336 = 3373025341558211074395983422 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 45 46 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_45_46 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 46 48 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_46_48 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 48 50 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_48_50 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 50 52 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_50_52 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 52 55 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_52_55 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 45 55 60 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_45_55_60 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 45 60).trans r_45_60_73)).trans (by norm_num : (426246249246494444987399227 : ℕ) + 112119370426462650428702660 = 538365619672957095416101887)))).trans (by norm_num : (662598607209762715921853526 : ℕ) + 538365619672957095416101887 = 1200964226882719811337955413)))).trans (by norm_num : (625511351954004049240441393 : ℕ) + 1200964226882719811337955413 = 1826475578836723860578396806)))).trans (by norm_num : (653352989049556904878304708 : ℕ) + 1826475578836723860578396806 = 2479828567886280765456701514)))).trans (by norm_num : (698291346630304456378870731 : ℕ) + 2479828567886280765456701514 = 3178119914516585221835572245)))).trans (by norm_num : (194905427041625852560411177 : ℕ) + 3178119914516585221835572245 = 3373025341558211074395983422)))

theorem rsum46 : ds2RChunk tabM1 tabM2 tabM3 tabM4 46 46 336 = 2926878022966040650812856555 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 46 46 48 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_46_46_48 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 46 48 50 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_46_48_50 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 46 50 52 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_46_50_52 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 46 52 55 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_46_52_55 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 46 55 61 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_46_55_61 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 46 61).trans r_46_61_73)).trans (by norm_num : (425035477698995961880675266 : ℕ) + 109918087276102583025813846 = 534953564975098544906489112)))).trans (by norm_num : (612800275951502124048427716 : ℕ) + 534953564975098544906489112 = 1147753840926600668954916828)))).trans (by norm_num : (613329096399309471940340824 : ℕ) + 1147753840926600668954916828 = 1761082937325910140895257652)))).trans (by norm_num : (659077254101484874192210241 : ℕ) + 1761082937325910140895257652 = 2420160191427395015087467893)))).trans (by norm_num : (506717831538645635725388662 : ℕ) + 2420160191427395015087467893 = 2926878022966040650812856555)))

theorem rsum47 : ds2RChunk tabM1 tabM2 tabM3 tabM4 47 47 336 = 2592951059687898993810534198 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 47 47 49 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_47_47_49 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 47 49 51 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_47_49_51 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 47 51 54 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_47_51_54 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 47 54 59 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_47_54_59 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 47 59).trans r_47_59_73)).trans (by norm_num : (480120714891316177326337311 : ℕ) + 203459173713657440023575180 = 683579888604973617349912491)))).trans (by norm_num : (701138508295763048924878117 : ℕ) + 683579888604973617349912491 = 1384718396900736666274790608)))).trans (by norm_num : (667334414006756642245227644 : ℕ) + 1384718396900736666274790608 = 2052052810907493308520018252)))).trans (by norm_num : (540898248780405685290515946 : ℕ) + 2052052810907493308520018252 = 2592951059687898993810534198)))

theorem rsum48 : ds2RChunk tabM1 tabM2 tabM3 tabM4 48 48 336 = 2191991749559255943320711329 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 48 48 50 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_48_48_50 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 48 50 53 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_48_50_53 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 48 53 57 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_48_53_57 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 48 57).trans r_48_57_72)).trans (by norm_num : (503912472454576086992793252 : ℕ) + 347875859681471640107001163 = 851788332136047727099794415)))).trans (by norm_num : (796826829663125525337381764 : ℕ) + 851788332136047727099794415 = 1648615161799173252437176179)))).trans (by norm_num : (543376587760082690883535150 : ℕ) + 1648615161799173252437176179 = 2191991749559255943320711329)))

theorem rsum49 : ds2RChunk tabM1 tabM2 tabM3 tabM4 49 49 336 = 1775664796427984533693413908 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 49 49 51 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_49_49_51 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 49 51 54 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_49_51_54 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 49 54 59 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_49_54_59 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 49 59).trans r_49_59_72)).trans (by norm_num : (435400579911202504919452761 : ℕ) + 257405167311865979411733074 = 692805747223068484331185835)))).trans (by norm_num : (613777569748513393453971762 : ℕ) + 692805747223068484331185835 = 1306583316971581877785157597)))).trans (by norm_num : (469081479456402655908256311 : ℕ) + 1306583316971581877785157597 = 1775664796427984533693413908)))

theorem rsum50 : ds2RChunk tabM1 tabM2 tabM3 tabM4 50 50 336 = 1429401987538455518800385669 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 50 50 53 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_50_50_53 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 50 53 58 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_50_53_58 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 50 58).trans r_50_58_72)).trans (by norm_num : (524723056058737637433094240 : ℕ) + 338104934777689096872549674 = 862827990836426734305643914)))).trans (by norm_num : (566573996702028784494741755 : ℕ) + 862827990836426734305643914 = 1429401987538455518800385669)))

theorem rsum51 : ds2RChunk tabM1 tabM2 tabM3 tabM4 51 51 336 = 1161858251473777871550424684 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 51 51 54 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_51_51_54 ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 51 54 60 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_51_54_60 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 51 60).trans r_51_60_72)).trans (by norm_num : (471976084725444570030460145 : ℕ) + 252529949036765879608379738 = 724506033762210449638839883)))).trans (by norm_num : (437352217711567421911584801 : ℕ) + 724506033762210449638839883 = 1161858251473777871550424684)))

theorem rsum52 : ds2RChunk tabM1 tabM2 tabM3 tabM4 52 52 336 = 968443641209524881774390202 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 52 52 56 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_52_52_56 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 52 56).trans r_52_56_71)).trans (by norm_num : (434564347621774425087892178 : ℕ) + 533879293587750456686498024 = 968443641209524881774390202)))

theorem rsum53 : ds2RChunk tabM1 tabM2 tabM3 tabM4 53 53 336 = 838107499424439407543856532 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 53 53 58 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_53_53_58 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 53 58).trans r_53_58_71)).trans (by norm_num : (431999974278593963961834774 : ℕ) + 406107525145845443582021758 = 838107499424439407543856532)))

theorem rsum54 : ds2RChunk tabM1 tabM2 tabM3 tabM4 54 54 336 = 739956164791210045446007715 :=
  ((ds2RChunk_join tabM1 tabM2 tabM3 tabM4 54 54 61 336 (by norm_num) (by norm_num)).trans
      ((congrArg₂ (· + ·) r_54_54_61 ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 54 61).trans r_54_61_71)).trans (by norm_num : (502347975341636351626508392 : ℕ) + 237608189449573693819499323 = 739956164791210045446007715)))

theorem rsum55 : ds2RChunk tabM1 tabM2 tabM3 tabM4 55 55 336 = 657593637457415901736202829 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 55 55).trans r_55_55_71)

theorem rsum56 : ds2RChunk tabM1 tabM2 tabM3 tabM4 56 56 336 = 582384003920797911300182103 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 56 56).trans r_56_56_70)

theorem rsum57 : ds2RChunk tabM1 tabM2 tabM3 tabM4 57 57 336 = 506746893684774126554457321 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 57 57).trans r_57_57_70)

theorem rsum58 : ds2RChunk tabM1 tabM2 tabM3 tabM4 58 58 336 = 428558248398959154352007287 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 58 58).trans r_58_58_70)

theorem rsum59 : ds2RChunk tabM1 tabM2 tabM3 tabM4 59 59 336 = 349550562164399657864501963 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 59 59).trans r_59_59_70)

theorem rsum60 : ds2RChunk tabM1 tabM2 tabM3 tabM4 60 60 336 = 271585220271590871395494819 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 60 60).trans r_60_60_69)

theorem rsum61 : ds2RChunk tabM1 tabM2 tabM3 tabM4 61 61 336 = 196738799551998347879060267 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 61 61).trans r_61_61_69)

theorem rsum62 : ds2RChunk tabM1 tabM2 tabM3 tabM4 62 62 336 = 127107222462791486832157325 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 62 62).trans r_62_62_69)

theorem rsum63 : ds2RChunk tabM1 tabM2 tabM3 tabM4 63 63 336 = 66264060149547899265181972 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 63 63).trans r_63_63_69)

theorem rsum64 : ds2RChunk tabM1 tabM2 tabM3 tabM4 64 64 336 = 26127519086024684801582278 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 64 64).trans r_64_64_68)

theorem rsum65 : ds2RChunk tabM1 tabM2 tabM3 tabM4 65 65 336 = 6834570670798230795449873 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 65 65).trans r_65_65_68)

theorem rsum66 : ds2RChunk tabM1 tabM2 tabM3 tabM4 66 66 336 = 662328601447781523689989 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 66 66).trans r_66_66_68)

theorem rsum67 : ds2RChunk tabM1 tabM2 tabM3 tabM4 67 67 336 = 511070127272676907755 :=
  ((ds2RChunk_top tabM1 tabM2 tabM3 tabM4 67 67).trans r_67_67_68)

theorem rtail67 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 67 68 = 511070127272676907755 := (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 67 (by norm_num)).trans rsum67
theorem rtail66 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 66 68 = 662839671575054200597744 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 66 67 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 66 67 = 662328601447781523689989 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 66 (by norm_num)).trans rsum66) rtail67).trans
      (by norm_num : (662328601447781523689989 : ℕ) + 511070127272676907755 = 662839671575054200597744))
theorem rtail65 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 65 68 = 7497410342373284996047617 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 65 66 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 65 66 = 6834570670798230795449873 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 65 (by norm_num)).trans rsum65) rtail66).trans
      (by norm_num : (6834570670798230795449873 : ℕ) + 662839671575054200597744 = 7497410342373284996047617))
theorem rtail64 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 64 68 = 33624929428397969797629895 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 64 65 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 64 65 = 26127519086024684801582278 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 64 (by norm_num)).trans rsum64) rtail65).trans
      (by norm_num : (26127519086024684801582278 : ℕ) + 7497410342373284996047617 = 33624929428397969797629895))
theorem rtail63 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 63 68 = 99888989577945869062811867 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 63 64 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 63 64 = 66264060149547899265181972 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 63 (by norm_num)).trans rsum63) rtail64).trans
      (by norm_num : (66264060149547899265181972 : ℕ) + 33624929428397969797629895 = 99888989577945869062811867))
theorem rtail62 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 62 68 = 226996212040737355894969192 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 62 63 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 62 63 = 127107222462791486832157325 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 62 (by norm_num)).trans rsum62) rtail63).trans
      (by norm_num : (127107222462791486832157325 : ℕ) + 99888989577945869062811867 = 226996212040737355894969192))
theorem rtail61 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 61 68 = 423735011592735703774029459 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 61 62 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 61 62 = 196738799551998347879060267 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 61 (by norm_num)).trans rsum61) rtail62).trans
      (by norm_num : (196738799551998347879060267 : ℕ) + 226996212040737355894969192 = 423735011592735703774029459))
theorem rtail60 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 60 68 = 695320231864326575169524278 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 60 61 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 60 61 = 271585220271590871395494819 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 60 (by norm_num)).trans rsum60) rtail61).trans
      (by norm_num : (271585220271590871395494819 : ℕ) + 423735011592735703774029459 = 695320231864326575169524278))
theorem rtail59 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 59 68 = 1044870794028726233034026241 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 59 60 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 59 60 = 349550562164399657864501963 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 59 (by norm_num)).trans rsum59) rtail60).trans
      (by norm_num : (349550562164399657864501963 : ℕ) + 695320231864326575169524278 = 1044870794028726233034026241))
theorem rtail58 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 58 68 = 1473429042427685387386033528 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 58 59 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 58 59 = 428558248398959154352007287 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 58 (by norm_num)).trans rsum58) rtail59).trans
      (by norm_num : (428558248398959154352007287 : ℕ) + 1044870794028726233034026241 = 1473429042427685387386033528))
theorem rtail57 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 57 68 = 1980175936112459513940490849 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 57 58 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 57 58 = 506746893684774126554457321 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 57 (by norm_num)).trans rsum57) rtail58).trans
      (by norm_num : (506746893684774126554457321 : ℕ) + 1473429042427685387386033528 = 1980175936112459513940490849))
theorem rtail56 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 56 68 = 2562559940033257425240672952 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 56 57 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 56 57 = 582384003920797911300182103 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 56 (by norm_num)).trans rsum56) rtail57).trans
      (by norm_num : (582384003920797911300182103 : ℕ) + 1980175936112459513940490849 = 2562559940033257425240672952))
theorem rtail55 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 55 68 = 3220153577490673326976875781 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 55 56 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 55 56 = 657593637457415901736202829 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 55 (by norm_num)).trans rsum55) rtail56).trans
      (by norm_num : (657593637457415901736202829 : ℕ) + 2562559940033257425240672952 = 3220153577490673326976875781))
theorem rtail54 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 54 68 = 3960109742281883372422883496 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 54 55 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 54 55 = 739956164791210045446007715 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 54 (by norm_num)).trans rsum54) rtail55).trans
      (by norm_num : (739956164791210045446007715 : ℕ) + 3220153577490673326976875781 = 3960109742281883372422883496))
theorem rtail53 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 53 68 = 4798217241706322779966740028 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 53 54 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 53 54 = 838107499424439407543856532 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 53 (by norm_num)).trans rsum53) rtail54).trans
      (by norm_num : (838107499424439407543856532 : ℕ) + 3960109742281883372422883496 = 4798217241706322779966740028))
theorem rtail52 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 52 68 = 5766660882915847661741130230 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 52 53 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 52 53 = 968443641209524881774390202 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 52 (by norm_num)).trans rsum52) rtail53).trans
      (by norm_num : (968443641209524881774390202 : ℕ) + 4798217241706322779966740028 = 5766660882915847661741130230))
theorem rtail51 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 51 68 = 6928519134389625533291554914 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 51 52 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 51 52 = 1161858251473777871550424684 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 51 (by norm_num)).trans rsum51) rtail52).trans
      (by norm_num : (1161858251473777871550424684 : ℕ) + 5766660882915847661741130230 = 6928519134389625533291554914))
theorem rtail50 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 50 68 = 8357921121928081052091940583 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 50 51 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 50 51 = 1429401987538455518800385669 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 50 (by norm_num)).trans rsum50) rtail51).trans
      (by norm_num : (1429401987538455518800385669 : ℕ) + 6928519134389625533291554914 = 8357921121928081052091940583))
theorem rtail49 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 49 68 = 10133585918356065585785354491 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 49 50 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 49 50 = 1775664796427984533693413908 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 49 (by norm_num)).trans rsum49) rtail50).trans
      (by norm_num : (1775664796427984533693413908 : ℕ) + 8357921121928081052091940583 = 10133585918356065585785354491))
theorem rtail48 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 48 68 = 12325577667915321529106065820 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 48 49 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 48 49 = 2191991749559255943320711329 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 48 (by norm_num)).trans rsum48) rtail49).trans
      (by norm_num : (2191991749559255943320711329 : ℕ) + 10133585918356065585785354491 = 12325577667915321529106065820))
theorem rtail47 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 47 68 = 14918528727603220522916600018 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 47 48 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 47 48 = 2592951059687898993810534198 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 47 (by norm_num)).trans rsum47) rtail48).trans
      (by norm_num : (2592951059687898993810534198 : ℕ) + 12325577667915321529106065820 = 14918528727603220522916600018))
theorem rtail46 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 46 68 = 17845406750569261173729456573 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 46 47 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 46 47 = 2926878022966040650812856555 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 46 (by norm_num)).trans rsum46) rtail47).trans
      (by norm_num : (2926878022966040650812856555 : ℕ) + 14918528727603220522916600018 = 17845406750569261173729456573))
theorem rtail45 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 45 68 = 21218432092127472248125439995 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 45 46 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 45 46 = 3373025341558211074395983422 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 45 (by norm_num)).trans rsum45) rtail46).trans
      (by norm_num : (3373025341558211074395983422 : ℕ) + 17845406750569261173729456573 = 21218432092127472248125439995))
theorem rtail44 : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 44 68 = 25182054389934779522034757749 :=
  (ds2RChunk0_join tabM1 tabM2 tabM3 tabM4 44 45 68 (by norm_num) (by norm_num)).trans
    ((congrArg₂ (· + ·) (show ds2RChunk0 tabM1 tabM2 tabM3 tabM4 44 45 = 3963622297807307273909317754 from
      (ds2RChunk0_one tabM1 tabM2 tabM3 tabM4 44 (by norm_num)).trans rsum44) rtail45).trans
      (by norm_num : (3963622297807307273909317754 : ℕ) + 21218432092127472248125439995 = 25182054389934779522034757749))

theorem rsumAll : ds2RChunk0 tabM1 tabM2 tabM3 tabM4 44 68 = 25182054389934779522034757749 := rtail44

theorem rmass2 : ds2RMassK (ds2TableOf tabM1 tabM2 tabM3 tabM4) 2 ≤ ((6494268902339624695068963829 : ℕ) : ℝ) / 10 ^ 30 :=
  ds2RMassK_two_le_of_chunk wfM 6494268902339624695068963829 r_two

theorem rmass5 : ds2RMassK (ds2TableOf tabM1 tabM2 tabM3 tabM4) 5 ≤ ((25182054389934779522034757749 : ℕ) : ℝ) / 10 ^ 30 :=
  ds2RMassK_five_le_of_chunks wfM 25182054389934779522034757749 rsumAll

theorem rmass : ds2RMass (ds2TableOf tabM1 tabM2 tabM3 tabM4) ≤ ((31676323292274404217103721578 : ℕ) : ℝ) / 10 ^ 30 :=
  ds2RMass_le_of_chunks wfM 6494268902339624695068963829 25182054389934779522034757749 r_two rsumAll

theorem tableOKM : ds2TableOK (ds2TableOf tabM1 tabM2 tabM3 tabM4) := ds2TableOK_of_storage _ _ _ _
theorem tableOKP : ds2TableOK (ds2TableOf tabP1 tabP2 tabP3 tabP4) := ds2TableOK_of_storage _ _ _ _

end Goldbach.DS2Sign

namespace Goldbach

/-- Sign certificate of the minorant table (nonpositive off the squarefree two- and five-prime lists). -/
theorem ds2SignMinus_dsTau2Minus : ds2SignMinus dsTau2Minus := DS2Sign.signMinus

/-- Sign certificate of the majorant table (nonnegative on every composite label list). -/
theorem ds2SignPlus_dsTau2Plus : ds2SignPlus dsTau2Plus := DS2Sign.signPlus

/-- Overshoot mass of the minorant on the two-prime lists, rational upper bound at scale `10^30`. -/
theorem ds2RMassK_two_dsTau2Minus_le :
    ds2RMassK dsTau2Minus 2 ≤ 6494268902339624695068963829 / 10 ^ 30 := by
  have h := DS2Sign.rmass2
  exact_mod_cast h

/-- Overshoot mass of the minorant on the five-prime lists, rational upper bound at scale `10^30`. -/
theorem ds2RMassK_five_dsTau2Minus_le :
    ds2RMassK dsTau2Minus 5 ≤ 25182054389934779522034757749 / 10 ^ 30 := by
  have h := DS2Sign.rmass5
  exact_mod_cast h

/-- Total overshoot mass of the minorant, rational upper bound at scale `10^30`. -/
theorem ds2RMass_dsTau2Minus_le :
    ds2RMass dsTau2Minus ≤ 31676323292274404217103721578 / 10 ^ 30 := by
  have h := DS2Sign.rmass
  exact_mod_cast h

end Goldbach
