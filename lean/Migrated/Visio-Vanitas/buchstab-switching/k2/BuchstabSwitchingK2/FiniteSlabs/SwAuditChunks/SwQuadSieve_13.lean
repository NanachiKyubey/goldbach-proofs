import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_304_0 : evalQuadMassHi28Seg 512 83834303 524288 = 3293899812308783679927307 := by decide +kernel
private theorem qseg_304_1 : evalQuadMassHi28Seg 512 84358591 524288 = 3275620084386380822510919 := by decide +kernel
private theorem qseg_304_2 : evalQuadMassHi28Seg 512 84882879 524288 = 3244900017171507888051510 := by decide +kernel
private theorem qseg_304_3 : evalQuadMassHi28Seg 512 85407167 524288 = 3239218631527437359903190 := by decide +kernel
private theorem qseg_304_4 : evalQuadMassHi28Seg 512 85931455 524288 = 3203207543004603675512948 := by decide +kernel
private theorem qseg_304_5 : evalQuadMassHi28Seg 512 86455743 524288 = 3189328490515563630638533 := by decide +kernel
private theorem qseg_304_6 : evalQuadMassHi28Seg 512 86980031 524288 = 3162308957999927852580735 := by decide +kernel
private theorem qseg_304_7 : evalQuadMassHi28Seg 512 87504319 524288 = 3154637573447739309229895 := by decide +kernel
private theorem qseg_304_8 : evalQuadMassHi28Seg 512 88028607 524288 = 3130558779794164053185380 := by decide +kernel
private theorem qseg_304_9 : evalQuadMassHi28Seg 512 88552895 524288 = 3115170637257157166888881 := by decide +kernel
private theorem qseg_304_10 : evalQuadMassHi28Seg 512 89077183 163967 = 960754684499725106430442 := by decide +kernel
theorem certQuadMassHi28_304 : certQuadMassHi28 304 = 32969605211912990544859740 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 12) (L0 := 83834303) (L1 := 89241150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_0 ?_
  change runQuadMassHi28 512 524288 11 84358591 89241150 3293899812308783679927307 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_1 ?_
  change runQuadMassHi28 512 524288 10 84882879 89241150 6569519896695164502438226 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_2 ?_
  change runQuadMassHi28 512 524288 9 85407167 89241150 9814419913866672390489736 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_3 ?_
  change runQuadMassHi28 512 524288 8 85931455 89241150 13053638545394109750392926 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_4 ?_
  change runQuadMassHi28 512 524288 7 86455743 89241150 16256846088398713425905874 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_5 ?_
  change runQuadMassHi28 512 524288 6 86980031 89241150 19446174578914277056544407 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_6 ?_
  change runQuadMassHi28 512 524288 5 87504319 89241150 22608483536914204909125142 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_7 ?_
  change runQuadMassHi28 512 524288 4 88028607 89241150 25763121110361944218355037 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_8 ?_
  change runQuadMassHi28 512 524288 3 88552895 89241150 28893679890156108271540417 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_9 ?_
  change runQuadMassHi28 512 524288 2 89077183 89241150 32008850527413265438429298 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 163967) (by decide +kernel) (by decide +kernel) qseg_304_10 ?_
  change runQuadMassHi28 512 524288 1 89241150 89241150 32969605211912990544859740 = 32969605211912990544859740
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
