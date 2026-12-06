import Goldbach.DoubleSieve4SignsMain
import Goldbach.DoubleSieve4SignsNorm
import Goldbach.DoubleSieve4SignsClassesD

/-! # Double sieve 4, module M2s: signs, size and classes of the physical weights

Aggregator of the files `Goldbach/DoubleSieve4Signs*.lean`. The interfaces of `Goldbach/DoubleSieve4Defs.lean`
proved here (no hypotheses; GRH enters through the premise of `ds4_classes`):

* `Goldbach.ds4_signs_minus_of : ds4_signs_minus`   (`DoubleSieve4SignsMain`)
* `Goldbach.ds4_signs_plus_of : ds4_signs_plus`     (`DoubleSieve4SignsMain`)
* `Goldbach.ds4_R_basic_of : ds4_R_basic`           (`DoubleSieve4SignsR`)
* `Goldbach.ds4_classes_of : ds4_classes`           (`DoubleSieve4SignsClassesD`)
* `Goldbach.ds4_weight_norm_of : ds4_weight_norm`   (`DoubleSieve4SignsNorm`)

All helper declarations are in the namespace `Goldbach.Ds4Signs` (the analogue of `Goldbach.DsM1`). Import chain:
`Basic → Cells → Mark → R → Thin → Weight → Main → ClassesA → ClassesB → ClassesC → ClassesD`, and
`Main → Norm`. New against DS: the two-prime case of `minus_le_R` (`two_prime_le`, Lemma P1′, in
`Thin`), the pair sets and `ds4Ord2` lemmas in `R`, the bound `2000` of `ds4_R_basic`. -/

namespace Goldbach

/-! Signature checks: each theorem has exactly the frozen type and no hypothesis. -/
example : ds4_signs_minus := ds4_signs_minus_of
example : ds4_signs_plus := ds4_signs_plus_of
example : ds4_R_basic := ds4_R_basic_of
example : ds4_classes := ds4_classes_of
example : ds4_weight_norm := ds4_weight_norm_of

end Goldbach
