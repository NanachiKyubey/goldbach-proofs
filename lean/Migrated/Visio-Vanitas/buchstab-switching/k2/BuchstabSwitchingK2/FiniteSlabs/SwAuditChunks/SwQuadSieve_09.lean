import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_296_0 : evalQuadMassHi28Seg 512 50848075 524288 = 5577212575668655388528621 := by decide +kernel
private theorem qseg_296_1 : evalQuadMassHi28Seg 512 51372363 524288 = 5497528363746322058636920 := by decide +kernel
private theorem qseg_296_2 : evalQuadMassHi28Seg 512 51896651 524288 = 5455719323700032896620719 := by decide +kernel
private theorem qseg_296_3 : evalQuadMassHi28Seg 512 52420939 524288 = 5380991665516682347670381 := by decide +kernel
private theorem qseg_296_4 : evalQuadMassHi28Seg 512 52945227 524288 = 5321879607888229703140370 := by decide +kernel
private theorem qseg_296_5 : evalQuadMassHi28Seg 512 53469515 524288 = 5285636313951749360173777 := by decide +kernel
private theorem qseg_296_6 : evalQuadMassHi28Seg 512 53993803 133691 = 1340804386901409621446647 := by decide +kernel
theorem certQuadMassHi28_296 : certQuadMassHi28 296 = 33859772237373081376217435 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 8) (L0 := 50848075) (L1 := 54127494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_0 ?_
  change runQuadMassHi28 512 524288 7 51372363 54127494 5577212575668655388528621 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_1 ?_
  change runQuadMassHi28 512 524288 6 51896651 54127494 11074740939414977447165541 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_2 ?_
  change runQuadMassHi28 512 524288 5 52420939 54127494 16530460263115010343786260 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_3 ?_
  change runQuadMassHi28 512 524288 4 52945227 54127494 21911451928631692691456641 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_4 ?_
  change runQuadMassHi28 512 524288 3 53469515 54127494 27233331536519922394597011 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_5 ?_
  change runQuadMassHi28 512 524288 2 53993803 54127494 32518967850471671754770788 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 133691) (by decide +kernel) (by decide +kernel) qseg_296_6 ?_
  change runQuadMassHi28 512 524288 1 54127494 54127494 33859772237373081376217435 = 33859772237373081376217435
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_297_0 : evalQuadMassHi28Seg 512 54127494 524288 = 5222680353820654928137670 := by decide +kernel
private theorem qseg_297_1 : evalQuadMassHi28Seg 512 54651782 524288 = 5154618996639028139286898 := by decide +kernel
private theorem qseg_297_2 : evalQuadMassHi28Seg 512 55176070 524288 = 5105449817867067774507447 := by decide +kernel
private theorem qseg_297_3 : evalQuadMassHi28Seg 512 55700358 524288 = 5052399654578350370747300 := by decide +kernel
private theorem qseg_297_4 : evalQuadMassHi28Seg 512 56224646 524288 = 5007663247408787330953524 := by decide +kernel
private theorem qseg_297_5 : evalQuadMassHi28Seg 512 56748934 524288 = 4936876540598558897371657 := by decide +kernel
private theorem qseg_297_6 : evalQuadMassHi28Seg 512 57273222 345195 = 3239841163366745239557848 := by decide +kernel
theorem certQuadMassHi28_297 : certQuadMassHi28 297 = 33719529774279192680562344 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 8) (L0 := 54127494) (L1 := 57618417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_0 ?_
  change runQuadMassHi28 512 524288 7 54651782 57618417 5222680353820654928137670 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_1 ?_
  change runQuadMassHi28 512 524288 6 55176070 57618417 10377299350459683067424568 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_2 ?_
  change runQuadMassHi28 512 524288 5 55700358 57618417 15482749168326750841932015 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_3 ?_
  change runQuadMassHi28 512 524288 4 56224646 57618417 20535148822905101212679315 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_4 ?_
  change runQuadMassHi28 512 524288 3 56748934 57618417 25542812070313888543632839 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_5 ?_
  change runQuadMassHi28 512 524288 2 57273222 57618417 30479688610912447441004496 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 345195) (by decide +kernel) (by decide +kernel) qseg_297_6 ?_
  change runQuadMassHi28 512 524288 1 57618417 57618417 33719529774279192680562344 = 33719529774279192680562344
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
