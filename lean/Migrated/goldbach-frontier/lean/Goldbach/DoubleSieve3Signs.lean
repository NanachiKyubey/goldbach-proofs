import Goldbach.DoubleSieve3SignsMain
import Goldbach.DoubleSieve3SignsNorm
import Goldbach.DoubleSieve3SignsClassesD

/-! # Double sieve 3, module M2s: signs, size and classes of the physical weights

Aggregator of the files `Goldbach/DoubleSieve3Signs*.lean`. The interfaces of `Goldbach/DoubleSieve3Defs.lean`
proved here (no hypotheses; GRH enters through the premise of `ds3_classes`):

* `Goldbach.ds3_signs_minus_of : ds3_signs_minus`   (`DoubleSieve3SignsMain`)
* `Goldbach.ds3_signs_plus_of : ds3_signs_plus`     (`DoubleSieve3SignsMain`)
* `Goldbach.ds3_R_basic_of : ds3_R_basic`           (`DoubleSieve3SignsR`)
* `Goldbach.ds3_classes_of : ds3_classes`           (`DoubleSieve3SignsClassesD`)
* `Goldbach.ds3_weight_norm_of : ds3_weight_norm`   (`DoubleSieve3SignsNorm`)

All helper declarations are in the namespace `Goldbach.Ds3Signs` (the analogue of `Goldbach.DsM1`). Import chain:
`Basic → Cells → Mark → R → Thin → Weight → Main → ClassesA → ClassesB → ClassesC → ClassesD`, and
`Main → Norm`. New against DS: the two-prime case of `minus_le_R` (`two_prime_le`, Lemma P1′, in
`Thin`), the pair sets and `ds3Ord2` lemmas in `R`, the bound `2000` of `ds3_R_basic`. -/

namespace Goldbach

/-! Signature checks: each theorem has exactly the frozen type and no hypothesis. -/
example : ds3_signs_minus := ds3_signs_minus_of
example : ds3_signs_plus := ds3_signs_plus_of
example : ds3_R_basic := ds3_R_basic_of
example : ds3_classes := ds3_classes_of
example : ds3_weight_norm := ds3_weight_norm_of

end Goldbach
