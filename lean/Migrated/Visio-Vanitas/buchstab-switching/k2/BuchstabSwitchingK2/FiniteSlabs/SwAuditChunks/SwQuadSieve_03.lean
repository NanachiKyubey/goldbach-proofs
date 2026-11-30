import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieveCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve

private theorem qseg_260_0 : evalQuadMassHi28Seg 64 5359348 262144 = 29417860047835944613554174 := by decide +kernel
private theorem qseg_260_1 : evalQuadMassHi28Seg 64 5621492 83504 = 9044498852292908007466167 := by decide +kernel
theorem certQuadMassHi28_260 : certQuadMassHi28 260 = 38462358900128852621020341 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5359348) (L1 := 5704996) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_260_0 ?_
  change runQuadMassHi28 64 262144 2 5621492 5704996 29417860047835944613554174 = 38462358900128852621020341
  refine runQuadMassHi28_step (W := 83504) (by decide +kernel) (by decide +kernel) qseg_260_1 ?_
  change runQuadMassHi28 64 262144 1 5704996 5704996 38462358900128852621020341 = 38462358900128852621020341
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_261_0 : evalQuadMassHi28Seg 64 5704996 262144 = 27655743503849301041370899 := by decide +kernel
private theorem qseg_261_1 : evalQuadMassHi28Seg 64 5967140 105797 = 10783416433312480503171640 := by decide +kernel
theorem certQuadMassHi28_261 : certQuadMassHi28 261 = 38439159937161781544542539 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5704996) (L1 := 6072937) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_261_0 ?_
  change runQuadMassHi28 64 262144 2 5967140 6072937 27655743503849301041370899 = 38439159937161781544542539
  refine runQuadMassHi28_step (W := 105797) (by decide +kernel) (by decide +kernel) qseg_261_1 ?_
  change runQuadMassHi28 64 262144 1 6072937 6072937 38439159937161781544542539 = 38439159937161781544542539
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_262_0 : evalQuadMassHi28Seg 64 6072937 262144 = 25866669048547862685602364 := by decide +kernel
private theorem qseg_262_1 : evalQuadMassHi28Seg 64 6335081 129526 = 12389630061379957267556860 := by decide +kernel
theorem certQuadMassHi28_262 : certQuadMassHi28 262 = 38256299109927819953159224 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6072937) (L1 := 6464607) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_262_0 ?_
  change runQuadMassHi28 64 262144 2 6335081 6464607 25866669048547862685602364 = 38256299109927819953159224
  refine runQuadMassHi28_step (W := 129526) (by decide +kernel) (by decide +kernel) qseg_262_1 ?_
  change runQuadMassHi28 64 262144 1 6464607 6464607 38256299109927819953159224 = 38256299109927819953159224
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_263_0 : evalQuadMassHi28Seg 64 6464607 262144 = 24158276782752698423653164 := by decide +kernel
private theorem qseg_263_1 : evalQuadMassHi28Seg 64 6726751 154788 = 13856746258253168583169207 := by decide +kernel
theorem certQuadMassHi28_263 : certQuadMassHi28 263 = 38015023041005867006822371 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6464607) (L1 := 6881539) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_263_0 ?_
  change runQuadMassHi28 64 262144 2 6726751 6881539 24158276782752698423653164 = 38015023041005867006822371
  refine runQuadMassHi28_step (W := 154788) (by decide +kernel) (by decide +kernel) qseg_263_1 ?_
  change runQuadMassHi28 64 262144 1 6881539 6881539 38015023041005867006822371 = 38015023041005867006822371
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_264_0 : evalQuadMassHi28Seg 64 6881539 262144 = 22719331153182686178744736 := by decide +kernel
private theorem qseg_264_1 : evalQuadMassHi28Seg 64 7143683 181677 = 15222329310553202183440075 := by decide +kernel
theorem certQuadMassHi28_264 : certQuadMassHi28 264 = 37941660463735888362184811 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6881539) (L1 := 7325360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_264_0 ?_
  change runQuadMassHi28 64 262144 2 7143683 7325360 22719331153182686178744736 = 37941660463735888362184811
  refine runQuadMassHi28_step (W := 181677) (by decide +kernel) (by decide +kernel) qseg_264_1 ?_
  change runQuadMassHi28 64 262144 1 7325360 7325360 37941660463735888362184811 = 37941660463735888362184811
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_265_0 : evalQuadMassHi28Seg 64 7325360 262144 = 21291171251845994426756894 := by decide +kernel
private theorem qseg_265_1 : evalQuadMassHi28Seg 64 7587504 210301 = 16523324728260555964538449 := by decide +kernel
theorem certQuadMassHi28_265 : certQuadMassHi28 265 = 37814495980106550391295343 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 7325360) (L1 := 7797805) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_265_0 ?_
  change runQuadMassHi28 64 262144 2 7587504 7797805 21291171251845994426756894 = 37814495980106550391295343
  refine runQuadMassHi28_step (W := 210301) (by decide +kernel) (by decide +kernel) qseg_265_1 ?_
  change runQuadMassHi28 64 262144 1 7797805 7797805 37814495980106550391295343 = 37814495980106550391295343
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_266_0 : evalQuadMassHi28Seg 64 7797805 262144 = 19924767845123810965303319 := by decide +kernel
private theorem qseg_266_1 : evalQuadMassHi28Seg 64 8059949 240771 = 17702294152655997273042422 := by decide +kernel
theorem certQuadMassHi28_266 : certQuadMassHi28 266 = 37627061997779808238345741 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 7797805) (L1 := 8300720) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_266_0 ?_
  change runQuadMassHi28 64 262144 2 8059949 8300720 19924767845123810965303319 = 37627061997779808238345741
  refine runQuadMassHi28_step (W := 240771) (by decide +kernel) (by decide +kernel) qseg_266_1 ?_
  change runQuadMassHi28 64 262144 1 8300720 8300720 37627061997779808238345741 = 37627061997779808238345741
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_267_0 : evalQuadMassHi28Seg 64 8300720 262144 = 18749594874223123627078630 := by decide +kernel
private theorem qseg_267_1 : evalQuadMassHi28Seg 64 8562864 262144 = 18117492465982746664011556 := by decide +kernel
private theorem qseg_267_2 : evalQuadMassHi28Seg 64 8825008 11062 = 733251956185264317910599 := by decide +kernel
theorem certQuadMassHi28_267 : certQuadMassHi28 267 = 37600339296391134609000785 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 4) (L0 := 8300720) (L1 := 8836070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_267_0 ?_
  change runQuadMassHi28 64 262144 3 8562864 8836070 18749594874223123627078630 = 37600339296391134609000785
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_267_1 ?_
  change runQuadMassHi28 64 262144 2 8825008 8836070 36867087340205870291090186 = 37600339296391134609000785
  refine runQuadMassHi28_step (W := 11062) (by decide +kernel) (by decide +kernel) qseg_267_2 ?_
  change runQuadMassHi28 64 262144 1 8836070 8836070 37600339296391134609000785 = 37600339296391134609000785
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_268_0 : evalQuadMassHi28Seg 64 8836070 262144 = 17462687009191908972337866 := by decide +kernel
private theorem qseg_268_1 : evalQuadMassHi28Seg 64 9098214 262144 = 16986226575015323714596130 := by decide +kernel
private theorem qseg_268_2 : evalQuadMassHi28Seg 64 9360358 45590 = 2907409746172074203523009 := by decide +kernel
theorem certQuadMassHi28_268 : certQuadMassHi28 268 = 37356323330379306890457005 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 4) (L0 := 8836070) (L1 := 9405948) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_268_0 ?_
  change runQuadMassHi28 64 262144 3 9098214 9405948 17462687009191908972337866 = 37356323330379306890457005
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_268_1 ?_
  change runQuadMassHi28 64 262144 2 9360358 9405948 34448913584207232686933996 = 37356323330379306890457005
  refine runQuadMassHi28_step (W := 45590) (by decide +kernel) (by decide +kernel) qseg_268_2 ?_
  change runQuadMassHi28 64 262144 1 9405948 9405948 37356323330379306890457005 = 37356323330379306890457005
  exact runQuadMassHi28_done (by decide +kernel)

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
