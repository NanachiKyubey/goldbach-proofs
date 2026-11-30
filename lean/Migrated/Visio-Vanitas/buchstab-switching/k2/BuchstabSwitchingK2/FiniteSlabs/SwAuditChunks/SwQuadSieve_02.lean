import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_245_0 : evalQuadMassHi28Seg 64 2098751 135357 = 40871776033623432956170238 := by decide +kernel
theorem certQuadMassHi28_245 : certQuadMassHi28 245 = 40871776033623432956170238 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2098751) (L1 := 2234108) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 135357) (by decide +kernel) (by decide +kernel) qseg_245_0 ?_
  change runQuadMassHi28 64 262144 1 2234108 2234108 40871776033623432956170238 = 40871776033623432956170238
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_246_0 : evalQuadMassHi28Seg 64 2234108 144088 = 40685676111047881636181323 := by decide +kernel
theorem certQuadMassHi28_246 : certQuadMassHi28 246 = 40685676111047881636181323 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2234108) (L1 := 2378196) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 144088) (by decide +kernel) (by decide +kernel) qseg_246_0 ?_
  change runQuadMassHi28 64 262144 1 2378196 2378196 40685676111047881636181323 = 40685676111047881636181323
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_247_0 : evalQuadMassHi28Seg 64 2378196 153381 = 40681566188701433752059164 := by decide +kernel
theorem certQuadMassHi28_247 : certQuadMassHi28 247 = 40681566188701433752059164 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2378196) (L1 := 2531577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 153381) (by decide +kernel) (by decide +kernel) qseg_247_0 ?_
  change runQuadMassHi28 64 262144 1 2531577 2531577 40681566188701433752059164 = 40681566188701433752059164
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_248_0 : evalQuadMassHi28Seg 64 2531577 163272 = 40418368211340352401514595 := by decide +kernel
theorem certQuadMassHi28_248 : certQuadMassHi28 248 = 40418368211340352401514595 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2531577) (L1 := 2694849) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 163272) (by decide +kernel) (by decide +kernel) qseg_248_0 ?_
  change runQuadMassHi28 64 262144 1 2694849 2694849 40418368211340352401514595 = 40418368211340352401514595
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_249_0 : evalQuadMassHi28Seg 64 2694849 173803 = 40072471908634764651932985 := by decide +kernel
theorem certQuadMassHi28_249 : certQuadMassHi28 249 = 40072471908634764651932985 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2694849) (L1 := 2868652) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 173803) (by decide +kernel) (by decide +kernel) qseg_249_0 ?_
  change runQuadMassHi28 64 262144 1 2868652 2868652 40072471908634764651932985 = 40072471908634764651932985
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_250_0 : evalQuadMassHi28Seg 64 2868652 185012 = 40075784756546116042323125 := by decide +kernel
theorem certQuadMassHi28_250 : certQuadMassHi28 250 = 40075784756546116042323125 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2868652) (L1 := 3053664) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 185012) (by decide +kernel) (by decide +kernel) qseg_250_0 ?_
  change runQuadMassHi28 64 262144 1 3053664 3053664 40075784756546116042323125 = 40075784756546116042323125
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_251_0 : evalQuadMassHi28Seg 64 3053664 196945 = 39865932125860165820740266 := by decide +kernel
theorem certQuadMassHi28_251 : certQuadMassHi28 251 = 39865932125860165820740266 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3053664) (L1 := 3250609) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 196945) (by decide +kernel) (by decide +kernel) qseg_251_0 ?_
  change runQuadMassHi28 64 262144 1 3250609 3250609 39865932125860165820740266 = 39865932125860165820740266
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_252_0 : evalQuadMassHi28Seg 64 3250609 209646 = 39876121652224186866751594 := by decide +kernel
theorem certQuadMassHi28_252 : certQuadMassHi28 252 = 39876121652224186866751594 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3250609) (L1 := 3460255) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 209646) (by decide +kernel) (by decide +kernel) qseg_252_0 ?_
  change runQuadMassHi28 64 262144 1 3460255 3460255 39876121652224186866751594 = 39876121652224186866751594
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_253_0 : evalQuadMassHi28Seg 64 3460255 223167 = 39603754234996538993920473 := by decide +kernel
theorem certQuadMassHi28_253 : certQuadMassHi28 253 = 39603754234996538993920473 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3460255) (L1 := 3683422) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 223167) (by decide +kernel) (by decide +kernel) qseg_253_0 ?_
  change runQuadMassHi28 64 262144 1 3683422 3683422 39603754234996538993920473 = 39603754234996538993920473
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_254_0 : evalQuadMassHi28Seg 64 3683422 237561 = 39377531066569722766874649 := by decide +kernel
theorem certQuadMassHi28_254 : certQuadMassHi28 254 = 39377531066569722766874649 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3683422) (L1 := 3920983) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 237561) (by decide +kernel) (by decide +kernel) qseg_254_0 ?_
  change runQuadMassHi28 64 262144 1 3920983 3920983 39377531066569722766874649 = 39377531066569722766874649
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_255_0 : evalQuadMassHi28Seg 64 3920983 252881 = 39305380936669854441204609 := by decide +kernel
theorem certQuadMassHi28_255 : certQuadMassHi28 255 = 39305380936669854441204609 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3920983) (L1 := 4173864) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 252881) (by decide +kernel) (by decide +kernel) qseg_255_0 ?_
  change runQuadMassHi28 64 262144 1 4173864 4173864 39305380936669854441204609 = 39305380936669854441204609
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_256_0 : evalQuadMassHi28Seg 64 4173864 262144 = 38157326110297426565137307 := by decide +kernel
private theorem qseg_256_1 : evalQuadMassHi28Seg 64 4436008 7047 = 995617984096109545180359 := by decide +kernel
theorem certQuadMassHi28_256 : certQuadMassHi28 256 = 39152944094393536110317666 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4173864) (L1 := 4443055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_256_0 ?_
  change runQuadMassHi28 64 262144 2 4436008 4443055 38157326110297426565137307 = 39152944094393536110317666
  refine runQuadMassHi28_step (W := 7047) (by decide +kernel) (by decide +kernel) qseg_256_1 ?_
  change runQuadMassHi28 64 262144 1 4443055 4443055 39152944094393536110317666 = 39152944094393536110317666
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_257_0 : evalQuadMassHi28Seg 64 4443055 262144 = 35743971694438847155079694 := by decide +kernel
private theorem qseg_257_1 : evalQuadMassHi28Seg 64 4705199 24409 = 3190379688908785941337859 := by decide +kernel
theorem certQuadMassHi28_257 : certQuadMassHi28 257 = 38934351383347633096417553 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4443055) (L1 := 4729608) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_257_0 ?_
  change runQuadMassHi28 64 262144 2 4705199 4729608 35743971694438847155079694 = 38934351383347633096417553
  refine runQuadMassHi28_step (W := 24409) (by decide +kernel) (by decide +kernel) qseg_257_1 ?_
  change runQuadMassHi28 64 262144 1 4729608 4729608 38934351383347633096417553 = 38934351383347633096417553
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_258_0 : evalQuadMassHi28Seg 64 4729608 262144 = 33476536933617884164431130 := by decide +kernel
private theorem qseg_258_1 : evalQuadMassHi28Seg 64 4991752 42889 = 5315936334940041459399192 := by decide +kernel
theorem certQuadMassHi28_258 : certQuadMassHi28 258 = 38792473268557925623830322 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4729608) (L1 := 5034641) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_258_0 ?_
  change runQuadMassHi28 64 262144 2 4991752 5034641 33476536933617884164431130 = 38792473268557925623830322
  refine runQuadMassHi28_step (W := 42889) (by decide +kernel) (by decide +kernel) qseg_258_1 ?_
  change runQuadMassHi28 64 262144 1 5034641 5034641 38792473268557925623830322 = 38792473268557925623830322
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_259_0 : evalQuadMassHi28Seg 64 5034641 262144 = 31454988788747597408835173 := by decide +kernel
private theorem qseg_259_1 : evalQuadMassHi28Seg 64 5296785 62563 = 7326098244477833072518601 := by decide +kernel
theorem certQuadMassHi28_259 : certQuadMassHi28 259 = 38781087033225430481353774 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5034641) (L1 := 5359348) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_259_0 ?_
  change runQuadMassHi28 64 262144 2 5296785 5359348 31454988788747597408835173 = 38781087033225430481353774
  refine runQuadMassHi28_step (W := 62563) (by decide +kernel) (by decide +kernel) qseg_259_1 ?_
  change runQuadMassHi28 64 262144 1 5359348 5359348 38781087033225430481353774 = 38781087033225430481353774
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
