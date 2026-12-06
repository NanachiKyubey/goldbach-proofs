import Goldbach.DoubleSieve2SignsMain
import Goldbach.DoubleSieve2SignsNorm
import Goldbach.DoubleSieve2SignsClassesD

/-! # Double sieve 2, module M2s: signs, size and classes of the physical weights

Aggregator of the files `Goldbach/DoubleSieve2Signs*.lean`. The interfaces of `Goldbach/DoubleSieve2Defs.lean`
proved here (no hypotheses; GRH enters through the premise of `ds2_classes`):

* `Goldbach.ds2_signs_minus_of : ds2_signs_minus`   (`DoubleSieve2SignsMain`)
* `Goldbach.ds2_signs_plus_of : ds2_signs_plus`     (`DoubleSieve2SignsMain`)
* `Goldbach.ds2_R_basic_of : ds2_R_basic`           (`DoubleSieve2SignsR`)
* `Goldbach.ds2_classes_of : ds2_classes`           (`DoubleSieve2SignsClassesD`)
* `Goldbach.ds2_weight_norm_of : ds2_weight_norm`   (`DoubleSieve2SignsNorm`)

All helper declarations are in the namespace `Goldbach.Ds2Signs` (the analogue of `Goldbach.DsM1`). Import chain:
`Basic → Cells → Mark → R → Thin → Weight → Main → ClassesA → ClassesB → ClassesC → ClassesD`, and
`Main → Norm`. New against DS: the two-prime case of `minus_le_R` (`two_prime_le`, Lemma P1′, in
`Thin`), the pair sets and `ds2Ord2` lemmas in `R`, the bound `2000` of `ds2_R_basic`. -/

namespace Goldbach

/-! Signature checks: each theorem has exactly the frozen type and no hypothesis. -/
example : ds2_signs_minus := ds2_signs_minus_of
example : ds2_signs_plus := ds2_signs_plus_of
example : ds2_R_basic := ds2_R_basic_of
example : ds2_classes := ds2_classes_of
example : ds2_weight_norm := ds2_weight_norm_of

end Goldbach
