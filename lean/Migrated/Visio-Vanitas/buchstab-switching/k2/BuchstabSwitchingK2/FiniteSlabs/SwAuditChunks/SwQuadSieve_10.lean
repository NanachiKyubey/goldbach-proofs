import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_298_0 : evalQuadMassHi28Seg 512 57618417 524288 = 4883239868622417306890163 := by decide +kernel
private theorem qseg_298_1 : evalQuadMassHi28Seg 512 58142705 524288 = 4831820205432364112905038 := by decide +kernel
private theorem qseg_298_2 : evalQuadMassHi28Seg 512 58666993 524288 = 4782462013712818920267476 := by decide +kernel
private theorem qseg_298_3 : evalQuadMassHi28Seg 512 59191281 524288 = 4728536423009852226762887 := by decide +kernel
private theorem qseg_298_4 : evalQuadMassHi28Seg 512 59715569 524288 = 4703456306594919625666411 := by decide +kernel
private theorem qseg_298_5 : evalQuadMassHi28Seg 512 60239857 524288 = 4650428238400210907204691 := by decide +kernel
private theorem qseg_298_6 : evalQuadMassHi28Seg 512 60764145 524288 = 4600134651784707124589402 := by decide +kernel
private theorem qseg_298_7 : evalQuadMassHi28Seg 512 61288433 46053 = 409141368685731139277430 := by decide +kernel
theorem certQuadMassHi28_298 : certQuadMassHi28 298 = 33589219076243021363563498 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 9) (L0 := 57618417) (L1 := 61334486) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_0 ?_
  change runQuadMassHi28 512 524288 8 58142705 61334486 4883239868622417306890163 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_1 ?_
  change runQuadMassHi28 512 524288 7 58666993 61334486 9715060074054781419795201 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_2 ?_
  change runQuadMassHi28 512 524288 6 59191281 61334486 14497522087767600340062677 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_3 ?_
  change runQuadMassHi28 512 524288 5 59715569 61334486 19226058510777452566825564 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_4 ?_
  change runQuadMassHi28 512 524288 4 60239857 61334486 23929514817372372192491975 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_5 ?_
  change runQuadMassHi28 512 524288 3 60764145 61334486 28579943055772583099696666 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_6 ?_
  change runQuadMassHi28 512 524288 2 61288433 61334486 33180077707557290224286068 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 46053) (by decide +kernel) (by decide +kernel) qseg_298_7 ?_
  change runQuadMassHi28 512 524288 1 61334486 61334486 33589219076243021363563498 = 33589219076243021363563498
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_299_0 : evalQuadMassHi28Seg 512 61334486 524288 = 4575362324127693970579480 := by decide +kernel
private theorem qseg_299_1 : evalQuadMassHi28Seg 512 61858774 524288 = 4537721964161113226295449 := by decide +kernel
private theorem qseg_299_2 : evalQuadMassHi28Seg 512 62383062 524288 = 4489096577885558356727571 := by decide +kernel
private theorem qseg_299_3 : evalQuadMassHi28Seg 512 62907350 524288 = 4452274090141926792743220 := by decide +kernel
private theorem qseg_299_4 : evalQuadMassHi28Seg 512 63431638 524288 = 4406987539678207344807671 := by decide +kernel
private theorem qseg_299_5 : evalQuadMassHi28Seg 512 63955926 524288 = 4385776272406898829571434 := by decide +kernel
private theorem qseg_299_6 : evalQuadMassHi28Seg 512 64480214 524288 = 4332988705866079003546980 := by decide +kernel
private theorem qseg_299_7 : evalQuadMassHi28Seg 512 65004502 285718 = 2338311484426998037532784 := by decide +kernel
theorem certQuadMassHi28_299 : certQuadMassHi28 299 = 33518518958694475561804589 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 9) (L0 := 61334486) (L1 := 65290220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_0 ?_
  change runQuadMassHi28 512 524288 8 61858774 65290220 4575362324127693970579480 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_1 ?_
  change runQuadMassHi28 512 524288 7 62383062 65290220 9113084288288807196874929 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_2 ?_
  change runQuadMassHi28 512 524288 6 62907350 65290220 13602180866174365553602500 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_3 ?_
  change runQuadMassHi28 512 524288 5 63431638 65290220 18054454956316292346345720 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_4 ?_
  change runQuadMassHi28 512 524288 4 63955926 65290220 22461442495994499691153391 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_5 ?_
  change runQuadMassHi28 512 524288 3 64480214 65290220 26847218768401398520724825 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_6 ?_
  change runQuadMassHi28 512 524288 2 65004502 65290220 31180207474267477524271805 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 285718) (by decide +kernel) (by decide +kernel) qseg_299_7 ?_
  change runQuadMassHi28 512 524288 1 65290220 65290220 33518518958694475561804589 = 33518518958694475561804589
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
