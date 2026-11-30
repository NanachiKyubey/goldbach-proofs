import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_284_0 : evalQuadMassHi28Seg 256 24018930 524288 = 12176345746996278057017483 := by decide +kernel
private theorem qseg_284_1 : evalQuadMassHi28Seg 256 24543218 524288 = 11961234453236441439265833 := by decide +kernel
private theorem qseg_284_2 : evalQuadMassHi28Seg 256 25067506 500512 = 11136017710077732590672498 := by decide +kernel
theorem certQuadMassHi28_284 : certQuadMassHi28 284 = 35273597910310452086955814 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 24018930) (L1 := 25568018) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_284_0 ?_
  change runQuadMassHi28 256 524288 3 24543218 25568018 12176345746996278057017483 = 35273597910310452086955814
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_284_1 ?_
  change runQuadMassHi28 256 524288 2 25067506 25568018 24137580200232719496283316 = 35273597910310452086955814
  refine runQuadMassHi28_step (W := 500512) (by decide +kernel) (by decide +kernel) qseg_284_2 ?_
  change runQuadMassHi28 256 524288 1 25568018 25568018 35273597910310452086955814 = 35273597910310452086955814
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_285_0 : evalQuadMassHi28Seg 256 25568018 524288 = 11438169080653789998512968 := by decide +kernel
private theorem qseg_285_1 : evalQuadMassHi28Seg 256 26092306 524288 = 11183980170366955137677729 := by decide +kernel
private theorem qseg_285_2 : evalQuadMassHi28Seg 256 26616594 524288 = 10933574336351938266085823 := by decide +kernel
private theorem qseg_285_3 : evalQuadMassHi28Seg 256 27140882 76131 = 1566659191010965629596411 := by decide +kernel
theorem certQuadMassHi28_285 : certQuadMassHi28 285 = 35122382778383649031872931 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 25568018) (L1 := 27217013) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_0 ?_
  change runQuadMassHi28 256 524288 4 26092306 27217013 11438169080653789998512968 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_1 ?_
  change runQuadMassHi28 256 524288 3 26616594 27217013 22622149251020745136190697 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_2 ?_
  change runQuadMassHi28 256 524288 2 27140882 27217013 33555723587372683402276520 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 76131) (by decide +kernel) (by decide +kernel) qseg_285_3 ?_
  change runQuadMassHi28 256 524288 1 27217013 27217013 35122382778383649031872931 = 35122382778383649031872931
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_286_0 : evalQuadMassHi28Seg 256 27217013 524288 = 10706611734862146426625927 := by decide +kernel
private theorem qseg_286_1 : evalQuadMassHi28Seg 256 27741301 524288 = 10491634434814765769156042 := by decide +kernel
private theorem qseg_286_2 : evalQuadMassHi28Seg 256 28265589 524288 = 10321100424082292009031896 := by decide +kernel
private theorem qseg_286_3 : evalQuadMassHi28Seg 256 28789877 182483 = 3522018632357744981731473 := by decide +kernel
theorem certQuadMassHi28_286 : certQuadMassHi28 286 = 35041365226116949186545338 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 27217013) (L1 := 28972360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_0 ?_
  change runQuadMassHi28 256 524288 4 27741301 28972360 10706611734862146426625927 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_1 ?_
  change runQuadMassHi28 256 524288 3 28265589 28972360 21198246169676912195781969 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_2 ?_
  change runQuadMassHi28 256 524288 2 28789877 28972360 31519346593759204204813865 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 182483) (by decide +kernel) (by decide +kernel) qseg_286_3 ?_
  change runQuadMassHi28 256 524288 1 28972360 28972360 35041365226116949186545338 = 35041365226116949186545338
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_287_0 : evalQuadMassHi28Seg 256 28972360 524288 = 10032904170370196819217219 := by decide +kernel
private theorem qseg_287_1 : evalQuadMassHi28Seg 256 29496648 524288 = 9825716045246272287115608 := by decide +kernel
private theorem qseg_287_2 : evalQuadMassHi28Seg 256 30020936 524288 = 9682195775319614150589202 := by decide +kernel
private theorem qseg_287_3 : evalQuadMassHi28Seg 256 30545224 295692 = 5344518854647720660152493 := by decide +kernel
theorem certQuadMassHi28_287 : certQuadMassHi28 287 = 34885334845583803917074522 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 28972360) (L1 := 30840916) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_0 ?_
  change runQuadMassHi28 256 524288 4 29496648 30840916 10032904170370196819217219 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_1 ?_
  change runQuadMassHi28 256 524288 3 30020936 30840916 19858620215616469106332827 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_2 ?_
  change runQuadMassHi28 256 524288 2 30545224 30840916 29540815990936083256922029 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 295692) (by decide +kernel) (by decide +kernel) qseg_287_3 ?_
  change runQuadMassHi28 256 524288 1 30840916 30840916 34885334845583803917074522 = 34885334845583803917074522
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_288_0 : evalQuadMassHi28Seg 256 30840916 524288 = 9389851263691490133514524 := by decide +kernel
private theorem qseg_288_1 : evalQuadMassHi28Seg 256 31365204 524288 = 9234471790857584146159001 := by decide +kernel
private theorem qseg_288_2 : evalQuadMassHi28Seg 256 31889492 524288 = 9062639331406669313795412 := by decide +kernel
private theorem qseg_288_3 : evalQuadMassHi28Seg 256 32413780 416205 = 7083554434069123624490751 := by decide +kernel
theorem certQuadMassHi28_288 : certQuadMassHi28 288 = 34770516820024867217959688 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 30840916) (L1 := 32829985) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_0 ?_
  change runQuadMassHi28 256 524288 4 31365204 32829985 9389851263691490133514524 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_1 ?_
  change runQuadMassHi28 256 524288 3 31889492 32829985 18624323054549074279673525 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_2 ?_
  change runQuadMassHi28 256 524288 2 32413780 32829985 27686962385955743593468937 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 416205) (by decide +kernel) (by decide +kernel) qseg_288_3 ?_
  change runQuadMassHi28 256 524288 1 32829985 32829985 34770516820024867217959688 = 34770516820024867217959688
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
