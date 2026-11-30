import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_300_0 : evalQuadMassHi28Seg 512 65290220 524288 = 4286396573772877433569290 := by decide +kernel
private theorem qseg_300_1 : evalQuadMassHi28Seg 512 65814508 524288 = 4237926429584029819485513 := by decide +kernel
private theorem qseg_300_2 : evalQuadMassHi28Seg 512 66338796 524288 = 4203137091507963955115242 := by decide +kernel
private theorem qseg_300_3 : evalQuadMassHi28Seg 512 66863084 524288 = 4175856682742823294159908 := by decide +kernel
private theorem qseg_300_4 : evalQuadMassHi28Seg 512 67387372 524288 = 4132316502114680634087181 := by decide +kernel
private theorem qseg_300_5 : evalQuadMassHi28Seg 512 67911660 524288 = 4112372327864541645751481 := by decide +kernel
private theorem qseg_300_6 : evalQuadMassHi28Seg 512 68435948 524288 = 4071534204964240699512607 := by decide +kernel
private theorem qseg_300_7 : evalQuadMassHi28Seg 512 68960236 524288 = 4032495763597536474550069 := by decide +kernel
private theorem qseg_300_8 : evalQuadMassHi28Seg 512 69484524 16554 = 129941614931695013178366 := by decide +kernel
theorem certQuadMassHi28_300 : certQuadMassHi28 300 = 33381977191080388969409657 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 10) (L0 := 65290220) (L1 := 69501078) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_0 ?_
  change runQuadMassHi28 512 524288 9 65814508 69501078 4286396573772877433569290 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_1 ?_
  change runQuadMassHi28 512 524288 8 66338796 69501078 8524323003356907253054803 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_2 ?_
  change runQuadMassHi28 512 524288 7 66863084 69501078 12727460094864871208170045 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_3 ?_
  change runQuadMassHi28 512 524288 6 67387372 69501078 16903316777607694502329953 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_4 ?_
  change runQuadMassHi28 512 524288 5 67911660 69501078 21035633279722375136417134 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_5 ?_
  change runQuadMassHi28 512 524288 4 68435948 69501078 25148005607586916782168615 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_6 ?_
  change runQuadMassHi28 512 524288 3 68960236 69501078 29219539812551157481681222 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_7 ?_
  change runQuadMassHi28 512 524288 2 69484524 69501078 33252035576148693956231291 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 16554) (by decide +kernel) (by decide +kernel) qseg_300_8 ?_
  change runQuadMassHi28 512 524288 1 69501078 69501078 33381977191080388969409657 = 33381977191080388969409657
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_301_0 : evalQuadMassHi28Seg 512 69501078 524288 = 4012273281202933037929704 := by decide +kernel
private theorem qseg_301_1 : evalQuadMassHi28Seg 512 70025366 524288 = 3958692254246923734685620 := by decide +kernel
private theorem qseg_301_2 : evalQuadMassHi28Seg 512 70549654 524288 = 3950414574380945902325861 := by decide +kernel
private theorem qseg_301_3 : evalQuadMassHi28Seg 512 71073942 524288 = 3923931735449361230582392 := by decide +kernel
private theorem qseg_301_4 : evalQuadMassHi28Seg 512 71598230 524288 = 3897097131804680330699338 := by decide +kernel
private theorem qseg_301_5 : evalQuadMassHi28Seg 512 72122518 524288 = 3843664684062521102032423 := by decide +kernel
private theorem qseg_301_6 : evalQuadMassHi28Seg 512 72646806 524288 = 3831775441455501724555685 := by decide +kernel
private theorem qseg_301_7 : evalQuadMassHi28Seg 512 73171094 524288 = 3799385758200997729796377 := by decide +kernel
private theorem qseg_301_8 : evalQuadMassHi28Seg 512 73695382 288130 = 2074773394786617591864366 := by decide +kernel
theorem certQuadMassHi28_301 : certQuadMassHi28 301 = 33292008255590482384471766 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 10) (L0 := 69501078) (L1 := 73983512) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_0 ?_
  change runQuadMassHi28 512 524288 9 70025366 73983512 4012273281202933037929704 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_1 ?_
  change runQuadMassHi28 512 524288 8 70549654 73983512 7970965535449856772615324 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_2 ?_
  change runQuadMassHi28 512 524288 7 71073942 73983512 11921380109830802674941185 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_3 ?_
  change runQuadMassHi28 512 524288 6 71598230 73983512 15845311845280163905523577 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_4 ?_
  change runQuadMassHi28 512 524288 5 72122518 73983512 19742408977084844236222915 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_5 ?_
  change runQuadMassHi28 512 524288 4 72646806 73983512 23586073661147365338255338 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_6 ?_
  change runQuadMassHi28 512 524288 3 73171094 73983512 27417849102602867062811023 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_7 ?_
  change runQuadMassHi28 512 524288 2 73695382 73983512 31217234860803864792607400 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 288130) (by decide +kernel) (by decide +kernel) qseg_301_8 ?_
  change runQuadMassHi28 512 524288 1 73983512 73983512 33292008255590482384471766 = 33292008255590482384471766
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
