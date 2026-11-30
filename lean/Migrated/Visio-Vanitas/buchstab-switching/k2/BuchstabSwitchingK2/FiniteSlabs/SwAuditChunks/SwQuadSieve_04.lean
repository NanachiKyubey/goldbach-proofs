import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_269_0 : evalQuadMassHi28Seg 256 9405948 524288 = 32321569412573085142398281 := by decide +kernel
private theorem qseg_269_1 : evalQuadMassHi28Seg 256 9930236 82344 = 4920089947100319195757691 := by decide +kernel
theorem certQuadMassHi28_269 : certQuadMassHi28 269 = 37241659359673404338155972 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 9405948) (L1 := 10012580) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_269_0 ?_
  change runQuadMassHi28 256 524288 2 9930236 10012580 32321569412573085142398281 = 37241659359673404338155972
  refine runQuadMassHi28_step (W := 82344) (by decide +kernel) (by decide +kernel) qseg_269_1 ?_
  change runQuadMassHi28 256 524288 1 10012580 10012580 37241659359673404338155972 = 37241659359673404338155972
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_270_0 : evalQuadMassHi28Seg 256 10012580 524288 = 30303158253640365007280535 := by decide +kernel
private theorem qseg_270_1 : evalQuadMassHi28Seg 256 10536868 121467 = 6782561106938214390288109 := by decide +kernel
theorem certQuadMassHi28_270 : certQuadMassHi28 270 = 37085719360578579397568644 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 10012580) (L1 := 10658335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_270_0 ?_
  change runQuadMassHi28 256 524288 2 10536868 10658335 30303158253640365007280535 = 37085719360578579397568644
  refine runQuadMassHi28_step (W := 121467) (by decide +kernel) (by decide +kernel) qseg_270_1 ?_
  change runQuadMassHi28 256 524288 1 10658335 10658335 37085719360578579397568644 = 37085719360578579397568644
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_271_0 : evalQuadMassHi28Seg 256 10658335 524288 = 28383254454484276899113881 := by decide +kernel
private theorem qseg_271_1 : evalQuadMassHi28Seg 256 11182623 163116 = 8562608311845116064999246 := by decide +kernel
theorem certQuadMassHi28_271 : certQuadMassHi28 271 = 36945862766329392964113127 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 10658335) (L1 := 11345739) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_271_0 ?_
  change runQuadMassHi28 256 524288 2 11182623 11345739 28383254454484276899113881 = 36945862766329392964113127
  refine runQuadMassHi28_step (W := 163116) (by decide +kernel) (by decide +kernel) qseg_271_1 ?_
  change runQuadMassHi28 256 524288 1 11345739 11345739 36945862766329392964113127 = 36945862766329392964113127
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_272_0 : evalQuadMassHi28Seg 256 11345739 524288 = 26634257211509614406886602 := by decide +kernel
private theorem qseg_272_1 : evalQuadMassHi28Seg 256 11870027 207449 = 10193800166395577753076315 := by decide +kernel
theorem certQuadMassHi28_272 : certQuadMassHi28 272 = 36828057377905192159962917 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 11345739) (L1 := 12077476) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_272_0 ?_
  change runQuadMassHi28 256 524288 2 11870027 12077476 26634257211509614406886602 = 36828057377905192159962917
  refine runQuadMassHi28_step (W := 207449) (by decide +kernel) (by decide +kernel) qseg_272_1 ?_
  change runQuadMassHi28 256 524288 1 12077476 12077476 36828057377905192159962917 = 36828057377905192159962917
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_273_0 : evalQuadMassHi28Seg 256 12077476 524288 = 24972444917655624001833300 := by decide +kernel
private theorem qseg_273_1 : evalQuadMassHi28Seg 256 12601764 254643 = 11703693619203894401823107 := by decide +kernel
theorem certQuadMassHi28_273 : certQuadMassHi28 273 = 36676138536859518403656407 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 12077476) (L1 := 12856407) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_273_0 ?_
  change runQuadMassHi28 256 524288 2 12601764 12856407 24972444917655624001833300 = 36676138536859518403656407
  refine runQuadMassHi28_step (W := 254643) (by decide +kernel) (by decide +kernel) qseg_273_1 ?_
  change runQuadMassHi28 256 524288 1 12856407 12856407 36676138536859518403656407 = 36676138536859518403656407
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_274_0 : evalQuadMassHi28Seg 256 12856407 524288 = 23410322037353476247088262 := by decide +kernel
private theorem qseg_274_1 : evalQuadMassHi28Seg 256 13380695 304879 = 13166775542361918129556391 := by decide +kernel
theorem certQuadMassHi28_274 : certQuadMassHi28 274 = 36577097579715394376644653 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 12856407) (L1 := 13685574) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_274_0 ?_
  change runQuadMassHi28 256 524288 2 13380695 13685574 23410322037353476247088262 = 36577097579715394376644653
  refine runQuadMassHi28_step (W := 304879) (by decide +kernel) (by decide +kernel) qseg_274_1 ?_
  change runQuadMassHi28 256 524288 1 13685574 13685574 36577097579715394376644653 = 36577097579715394376644653
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_275_0 : evalQuadMassHi28Seg 256 13685574 524288 = 21937258755065559522492913 := by decide +kernel
private theorem qseg_275_1 : evalQuadMassHi28Seg 256 14209862 358355 = 14494774961777187567552822 := by decide +kernel
theorem certQuadMassHi28_275 : certQuadMassHi28 275 = 36432033716842747090045735 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 13685574) (L1 := 14568217) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_275_0 ?_
  change runQuadMassHi28 256 524288 2 14209862 14568217 21937258755065559522492913 = 36432033716842747090045735
  refine runQuadMassHi28_step (W := 358355) (by decide +kernel) (by decide +kernel) qseg_275_1 ?_
  change runQuadMassHi28 256 524288 1 14568217 14568217 36432033716842747090045735 = 36432033716842747090045735
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_276_0 : evalQuadMassHi28Seg 256 14568217 524288 = 20588483389794624551860361 := by decide +kernel
private theorem qseg_276_1 : evalQuadMassHi28Seg 256 15092505 415282 = 15767094557401518890847746 := by decide +kernel
theorem certQuadMassHi28_276 : certQuadMassHi28 276 = 36355577947196143442708107 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 14568217) (L1 := 15507787) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_276_0 ?_
  change runQuadMassHi28 256 524288 2 15092505 15507787 20588483389794624551860361 = 36355577947196143442708107
  refine runQuadMassHi28_step (W := 415282) (by decide +kernel) (by decide +kernel) qseg_276_1 ?_
  change runQuadMassHi28 256 524288 1 15507787 15507787 36355577947196143442708107 = 36355577947196143442708107
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_277_0 : evalQuadMassHi28Seg 256 15507787 524288 = 19215256234295170025410827 := by decide +kernel
private theorem qseg_277_1 : evalQuadMassHi28Seg 256 16032075 475878 = 16928794935071233845990903 := by decide +kernel
theorem certQuadMassHi28_277 : certQuadMassHi28 277 = 36144051169366403871401730 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 15507787) (L1 := 16507953) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_277_0 ?_
  change runQuadMassHi28 256 524288 2 16032075 16507953 19215256234295170025410827 = 36144051169366403871401730
  refine runQuadMassHi28_step (W := 475878) (by decide +kernel) (by decide +kernel) qseg_277_1 ?_
  change runQuadMassHi28 256 524288 1 16507953 16507953 36144051169366403871401730 = 36144051169366403871401730
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
