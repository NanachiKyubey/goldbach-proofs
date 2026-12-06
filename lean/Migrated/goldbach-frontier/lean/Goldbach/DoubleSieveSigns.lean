import Goldbach.DoubleSieveSignsMain
import Goldbach.DoubleSieveSignsNorm
import Goldbach.DoubleSieveSignsClassesD

/-! # Double sieve, module M1: signs, size and classes of the physical weights

Aggregator of the files `Goldbach/DoubleSieveSigns*.lean`. The interfaces of `Goldbach/DoubleSieveDefs.lean`
proved here (no hypotheses; GRH enters through the premise of `ds_classes`):

* `Goldbach.ds_signs_minus_of : ds_signs_minus`   (`DoubleSieveSignsMain`)
* `Goldbach.ds_signs_plus_of : ds_signs_plus`     (`DoubleSieveSignsMain`)
* `Goldbach.ds_R_basic_of : ds_R_basic`           (`DoubleSieveSignsR`)
* `Goldbach.ds_classes_of : ds_classes`           (`DoubleSieveSignsClassesD`)
* `Goldbach.ds_weight_norm_of : ds_weight_norm`   (`DoubleSieveSignsNorm`)

Import chain: `Basic → Cells → Mark → R → Thin → Weight → Main → ClassesA → ClassesB → ClassesC →
ClassesD`, and `Main → Norm`. -/
