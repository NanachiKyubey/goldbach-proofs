import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_302_0 : evalQuadMassHi28Seg 512 73983512 524288 = 3751950460676552126648871 := by decide +kernel
private theorem qseg_302_1 : evalQuadMassHi28Seg 512 74507800 524288 = 3720351754630232741929599 := by decide +kernel
private theorem qseg_302_2 : evalQuadMassHi28Seg 512 75032088 524288 = 3686372558310139792763904 := by decide +kernel
private theorem qseg_302_3 : evalQuadMassHi28Seg 512 75556376 524288 = 3668333932433325099038724 := by decide +kernel
private theorem qseg_302_4 : evalQuadMassHi28Seg 512 76080664 524288 = 3644608266299641807437352 := by decide +kernel
private theorem qseg_302_5 : evalQuadMassHi28Seg 512 76604952 524288 = 3617045356055309589274044 := by decide +kernel
private theorem qseg_302_6 : evalQuadMassHi28Seg 512 77129240 524288 = 3595315457232454975066161 := by decide +kernel
private theorem qseg_302_7 : evalQuadMassHi28Seg 512 77653528 524288 = 3573989601549727364478190 := by decide +kernel
private theorem qseg_302_8 : evalQuadMassHi28Seg 512 78177816 524288 = 3538193022525375044370129 := by decide +kernel
private theorem qseg_302_9 : evalQuadMassHi28Seg 512 78702104 52935 = 358065180446555722033765 := by decide +kernel
theorem certQuadMassHi28_302 : certQuadMassHi28 302 = 33154225590159314263040739 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 11) (L0 := 73983512) (L1 := 78755039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_0 ?_
  change runQuadMassHi28 512 524288 10 74507800 78755039 3751950460676552126648871 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_1 ?_
  change runQuadMassHi28 512 524288 9 75032088 78755039 7472302215306784868578470 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_2 ?_
  change runQuadMassHi28 512 524288 8 75556376 78755039 11158674773616924661342374 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_3 ?_
  change runQuadMassHi28 512 524288 7 76080664 78755039 14827008706050249760381098 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_4 ?_
  change runQuadMassHi28 512 524288 6 76604952 78755039 18471616972349891567818450 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_5 ?_
  change runQuadMassHi28 512 524288 5 77129240 78755039 22088662328405201157092494 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_6 ?_
  change runQuadMassHi28 512 524288 4 77653528 78755039 25683977785637656132158655 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_7 ?_
  change runQuadMassHi28 512 524288 3 78177816 78755039 29257967387187383496636845 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_8 ?_
  change runQuadMassHi28 512 524288 2 78702104 78755039 32796160409712758541006974 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 52935) (by decide +kernel) (by decide +kernel) qseg_302_9 ?_
  change runQuadMassHi28 512 524288 1 78755039 78755039 33154225590159314263040739 = 33154225590159314263040739
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_303_0 : evalQuadMassHi28Seg 512 78755039 524288 = 3509884588984400419190318 := by decide +kernel
private theorem qseg_303_1 : evalQuadMassHi28Seg 512 79279327 524288 = 3485284157392044361765286 := by decide +kernel
private theorem qseg_303_2 : evalQuadMassHi28Seg 512 79803615 524288 = 3474401081329630951372249 := by decide +kernel
private theorem qseg_303_3 : evalQuadMassHi28Seg 512 80327903 524288 = 3436187571506544737165469 := by decide +kernel
private theorem qseg_303_4 : evalQuadMassHi28Seg 512 80852191 524288 = 3415621442487312877766896 := by decide +kernel
private theorem qseg_303_5 : evalQuadMassHi28Seg 512 81376479 524288 = 3405932623859629832188642 := by decide +kernel
private theorem qseg_303_6 : evalQuadMassHi28Seg 512 81900767 524288 = 3371185991710891563829625 := by decide +kernel
private theorem qseg_303_7 : evalQuadMassHi28Seg 512 82425055 524288 = 3340128101353864894272465 := by decide +kernel
private theorem qseg_303_8 : evalQuadMassHi28Seg 512 82949343 524288 = 3333209838151413907958596 := by decide +kernel
private theorem qseg_303_9 : evalQuadMassHi28Seg 512 83473631 360672 = 2280649883239258720255567 := by decide +kernel
theorem certQuadMassHi28_303 : certQuadMassHi28 303 = 33052485280014992265765113 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 11) (L0 := 78755039) (L1 := 83834303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_0 ?_
  change runQuadMassHi28 512 524288 10 79279327 83834303 3509884588984400419190318 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_1 ?_
  change runQuadMassHi28 512 524288 9 79803615 83834303 6995168746376444780955604 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_2 ?_
  change runQuadMassHi28 512 524288 8 80327903 83834303 10469569827706075732327853 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_3 ?_
  change runQuadMassHi28 512 524288 7 80852191 83834303 13905757399212620469493322 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_4 ?_
  change runQuadMassHi28 512 524288 6 81376479 83834303 17321378841699933347260218 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_5 ?_
  change runQuadMassHi28 512 524288 5 81900767 83834303 20727311465559563179448860 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_6 ?_
  change runQuadMassHi28 512 524288 4 82425055 83834303 24098497457270454743278485 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_7 ?_
  change runQuadMassHi28 512 524288 3 82949343 83834303 27438625558624319637550950 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_8 ?_
  change runQuadMassHi28 512 524288 2 83473631 83834303 30771835396775733545509546 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 360672) (by decide +kernel) (by decide +kernel) qseg_303_9 ?_
  change runQuadMassHi28 512 524288 1 83834303 83834303 33052485280014992265765113 = 33052485280014992265765113
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
