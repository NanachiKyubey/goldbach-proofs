import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_289_0 : evalQuadMassHi28Seg 256 32829985 524288 = 8832625942188408992520918 := by decide +kernel
private theorem qseg_289_1 : evalQuadMassHi28Seg 256 33354273 524288 = 8660864170058114353072358 := by decide +kernel
private theorem qseg_289_2 : evalQuadMassHi28Seg 256 33878561 524288 = 8499005203850966723540686 := by decide +kernel
private theorem qseg_289_3 : evalQuadMassHi28Seg 256 34402849 524288 = 8391537312763656736270247 := by decide +kernel
private theorem qseg_289_4 : evalQuadMassHi28Seg 256 34927137 20200 = 314134312000238922160453 := by decide +kernel
theorem certQuadMassHi28_289 : certQuadMassHi28 289 = 34698166940861385727564662 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 6) (L0 := 32829985) (L1 := 34947337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_0 ?_
  change runQuadMassHi28 256 524288 5 33354273 34947337 8832625942188408992520918 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_1 ?_
  change runQuadMassHi28 256 524288 4 33878561 34947337 17493490112246523345593276 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_2 ?_
  change runQuadMassHi28 256 524288 3 34402849 34947337 25992495316097490069133962 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_3 ?_
  change runQuadMassHi28 256 524288 2 34927137 34947337 34384032628861146805404209 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 20200) (by decide +kernel) (by decide +kernel) qseg_289_4 ?_
  change runQuadMassHi28 256 524288 1 34947337 34947337 34698166940861385727564662 = 34698166940861385727564662
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_290_0 : evalQuadMassHi28Seg 256 34947337 524288 = 8231333101930715627959265 := by decide +kernel
private theorem qseg_290_1 : evalQuadMassHi28Seg 256 35471625 524288 = 8111449295191574591897918 := by decide +kernel
private theorem qseg_290_2 : evalQuadMassHi28Seg 256 35995913 524288 = 8014147978912230410379729 := by decide +kernel
private theorem qseg_290_3 : evalQuadMassHi28Seg 256 36520201 524288 = 7848365155404773221499192 := by decide +kernel
private theorem qseg_290_4 : evalQuadMassHi28Seg 256 37044489 156757 = 2332795773903179617446122 := by decide +kernel
theorem certQuadMassHi28_290 : certQuadMassHi28 290 = 34538091305342473469182226 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 6) (L0 := 34947337) (L1 := 37201246) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_0 ?_
  change runQuadMassHi28 256 524288 5 35471625 37201246 8231333101930715627959265 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_1 ?_
  change runQuadMassHi28 256 524288 4 35995913 37201246 16342782397122290219857183 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_2 ?_
  change runQuadMassHi28 256 524288 3 36520201 37201246 24356930376034520630236912 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_3 ?_
  change runQuadMassHi28 256 524288 2 37044489 37201246 32205295531439293851736104 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 156757) (by decide +kernel) (by decide +kernel) qseg_290_4 ?_
  change runQuadMassHi28 256 524288 1 37201246 37201246 34538091305342473469182226 = 34538091305342473469182226
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_291_0 : evalQuadMassHi28Seg 512 37201246 524288 = 7725979931150200531037541 := by decide +kernel
private theorem qseg_291_1 : evalQuadMassHi28Seg 512 37725534 524288 = 7600827080298723552951402 := by decide +kernel
private theorem qseg_291_2 : evalQuadMassHi28Seg 512 38249822 524288 = 7490627101079617389439526 := by decide +kernel
private theorem qseg_291_3 : evalQuadMassHi28Seg 512 38774110 524288 = 7381572352110910071367378 := by decide +kernel
private theorem qseg_291_4 : evalQuadMassHi28Seg 512 39298398 302122 = 4207286495713248361123926 := by decide +kernel
theorem certQuadMassHi28_291 : certQuadMassHi28 291 = 34406292960352699905919773 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 6) (L0 := 37201246) (L1 := 39600520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_0 ?_
  change runQuadMassHi28 512 524288 5 37725534 39600520 7725979931150200531037541 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_1 ?_
  change runQuadMassHi28 512 524288 4 38249822 39600520 15326807011448924083988943 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_2 ?_
  change runQuadMassHi28 512 524288 3 38774110 39600520 22817434112528541473428469 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_3 ?_
  change runQuadMassHi28 512 524288 2 39298398 39600520 30199006464639451544795847 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 302122) (by decide +kernel) (by decide +kernel) qseg_291_4 ?_
  change runQuadMassHi28 512 524288 1 39600520 39600520 34406292960352699905919773 = 34406292960352699905919773
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_292_0 : evalQuadMassHi28Seg 512 39600520 524288 = 7218274278808647258506456 := by decide +kernel
private theorem qseg_292_1 : evalQuadMassHi28Seg 512 40124808 524288 = 7156738591979414970814881 := by decide +kernel
private theorem qseg_292_2 : evalQuadMassHi28Seg 512 40649096 524288 = 7028407960488818505681457 := by decide +kernel
private theorem qseg_292_3 : evalQuadMassHi28Seg 512 41173384 524288 = 6934675622313437214929794 := by decide +kernel
private theorem qseg_292_4 : evalQuadMassHi28Seg 512 41697672 456863 = 5973105897483454670585388 := by decide +kernel
theorem certQuadMassHi28_292 : certQuadMassHi28 292 = 34311202351073772620517976 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 6) (L0 := 39600520) (L1 := 42154535) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_0 ?_
  change runQuadMassHi28 512 524288 5 40124808 42154535 7218274278808647258506456 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_1 ?_
  change runQuadMassHi28 512 524288 4 40649096 42154535 14375012870788062229321337 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_2 ?_
  change runQuadMassHi28 512 524288 3 41173384 42154535 21403420831276880735002794 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_3 ?_
  change runQuadMassHi28 512 524288 2 41697672 42154535 28338096453590317949932588 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 456863) (by decide +kernel) (by decide +kernel) qseg_292_4 ?_
  change runQuadMassHi28 512 524288 1 42154535 42154535 34311202351073772620517976 = 34311202351073772620517976
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
