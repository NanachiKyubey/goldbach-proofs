import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2306_0 : evalQuadMassHi28Seg 256 33087473 259509 = 4358901970386158003307741 := by decide +kernel
private theorem bin_2306_ok : certInv128FromL 2306 ((eps128Val (2306 - 1) + 1) / 2) ((eps128Val 2306 + 1) / 2) = 435890197038616 := by
  have hL0 : (eps128Val (2306 - 1) + 1) / 2 = 33087473 := by decide +kernel
  have hL1 : (eps128Val 2306 + 1) / 2 = 33346982 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4358901970386158003307741) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 259509) (by decide +kernel) (by decide +kernel) seg_2306_0 ?_
  change runQuadMassHi28 256 524288 1 33346982 33346982 4358901970386158003307741 = 4358901970386158003307741
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2307_0 : evalQuadMassHi28Seg 256 33346982 261543 = 4323457249019179776039206 := by decide +kernel
private theorem bin_2307_ok : certInv128FromL 2307 ((eps128Val (2307 - 1) + 1) / 2) ((eps128Val 2307 + 1) / 2) = 432345724901918 := by
  have hL0 : (eps128Val (2307 - 1) + 1) / 2 = 33346982 := by decide +kernel
  have hL1 : (eps128Val 2307 + 1) / 2 = 33608525 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4323457249019179776039206) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 261543) (by decide +kernel) (by decide +kernel) seg_2307_0 ?_
  change runQuadMassHi28 256 524288 1 33608525 33608525 4323457249019179776039206 = 4323457249019179776039206
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2308_0 : evalQuadMassHi28Seg 256 33608525 263595 = 4352682093846988659255429 := by decide +kernel
private theorem bin_2308_ok : certInv128FromL 2308 ((eps128Val (2308 - 1) + 1) / 2) ((eps128Val 2308 + 1) / 2) = 435268209384699 := by
  have hL0 : (eps128Val (2308 - 1) + 1) / 2 = 33608525 := by decide +kernel
  have hL1 : (eps128Val 2308 + 1) / 2 = 33872120 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4352682093846988659255429) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 263595) (by decide +kernel) (by decide +kernel) seg_2308_0 ?_
  change runQuadMassHi28 256 524288 1 33872120 33872120 4352682093846988659255429 = 4352682093846988659255429
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2309_0 : evalQuadMassHi28Seg 256 33872120 265662 = 4326003293963787602100120 := by decide +kernel
private theorem bin_2309_ok : certInv128FromL 2309 ((eps128Val (2309 - 1) + 1) / 2) ((eps128Val 2309 + 1) / 2) = 432600329396379 := by
  have hL0 : (eps128Val (2309 - 1) + 1) / 2 = 33872120 := by decide +kernel
  have hL1 : (eps128Val 2309 + 1) / 2 = 34137782 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4326003293963787602100120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 265662) (by decide +kernel) (by decide +kernel) seg_2309_0 ?_
  change runQuadMassHi28 256 524288 1 34137782 34137782 4326003293963787602100120 = 4326003293963787602100120
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2310_0 : evalQuadMassHi28Seg 256 34137782 267746 = 4318620219528152197218145 := by decide +kernel
private theorem bin_2310_ok : certInv128FromL 2310 ((eps128Val (2310 - 1) + 1) / 2) ((eps128Val 2310 + 1) / 2) = 431862021952816 := by
  have hL0 : (eps128Val (2310 - 1) + 1) / 2 = 34137782 := by decide +kernel
  have hL1 : (eps128Val 2310 + 1) / 2 = 34405528 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4318620219528152197218145) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 267746) (by decide +kernel) (by decide +kernel) seg_2310_0 ?_
  change runQuadMassHi28 256 524288 1 34405528 34405528 4318620219528152197218145 = 4318620219528152197218145
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2311_0 : evalQuadMassHi28Seg 256 34405528 269846 = 4319607439657491774857125 := by decide +kernel
private theorem bin_2311_ok : certInv128FromL 2311 ((eps128Val (2311 - 1) + 1) / 2) ((eps128Val 2311 + 1) / 2) = 431960743965750 := by
  have hL0 : (eps128Val (2311 - 1) + 1) / 2 = 34405528 := by decide +kernel
  have hL1 : (eps128Val 2311 + 1) / 2 = 34675374 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4319607439657491774857125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 269846) (by decide +kernel) (by decide +kernel) seg_2311_0 ?_
  change runQuadMassHi28 256 524288 1 34675374 34675374 4319607439657491774857125 = 4319607439657491774857125
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2312_0 : evalQuadMassHi28Seg 256 34675374 271963 = 4344208779706403083873058 := by decide +kernel
private theorem bin_2312_ok : certInv128FromL 2312 ((eps128Val (2312 - 1) + 1) / 2) ((eps128Val 2312 + 1) / 2) = 434420877970641 := by
  have hL0 : (eps128Val (2312 - 1) + 1) / 2 = 34675374 := by decide +kernel
  have hL1 : (eps128Val 2312 + 1) / 2 = 34947337 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4344208779706403083873058) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 271963) (by decide +kernel) (by decide +kernel) seg_2312_0 ?_
  change runQuadMassHi28 256 524288 1 34947337 34947337 4344208779706403083873058 = 4344208779706403083873058
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2313_0 : evalQuadMassHi28Seg 256 34947337 274095 = 4327107853830730528727670 := by decide +kernel
private theorem bin_2313_ok : certInv128FromL 2313 ((eps128Val (2313 - 1) + 1) / 2) ((eps128Val 2313 + 1) / 2) = 432710785383074 := by
  have hL0 : (eps128Val (2313 - 1) + 1) / 2 = 34947337 := by decide +kernel
  have hL1 : (eps128Val 2313 + 1) / 2 = 35221432 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4327107853830730528727670) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 274095) (by decide +kernel) (by decide +kernel) seg_2313_0 ?_
  change runQuadMassHi28 256 524288 1 35221432 35221432 4327107853830730528727670 = 4327107853830730528727670
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2314_0 : evalQuadMassHi28Seg 256 35221432 276245 = 4311443798246819131933394 := by decide +kernel
private theorem bin_2314_ok : certInv128FromL 2314 ((eps128Val (2314 - 1) + 1) / 2) ((eps128Val 2314 + 1) / 2) = 431144379824682 := by
  have hL0 : (eps128Val (2314 - 1) + 1) / 2 = 35221432 := by decide +kernel
  have hL1 : (eps128Val 2314 + 1) / 2 = 35497677 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4311443798246819131933394) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 276245) (by decide +kernel) (by decide +kernel) seg_2314_0 ?_
  change runQuadMassHi28 256 524288 1 35497677 35497677 4311443798246819131933394 = 4311443798246819131933394
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2315_0 : evalQuadMassHi28Seg 256 35497677 278412 = 4330053775969435713118290 := by decide +kernel
private theorem bin_2315_ok : certInv128FromL 2315 ((eps128Val (2315 - 1) + 1) / 2) ((eps128Val 2315 + 1) / 2) = 433005377596944 := by
  have hL0 : (eps128Val (2315 - 1) + 1) / 2 = 35497677 := by decide +kernel
  have hL1 : (eps128Val 2315 + 1) / 2 = 35776089 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4330053775969435713118290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 278412) (by decide +kernel) (by decide +kernel) seg_2315_0 ?_
  change runQuadMassHi28 256 524288 1 35776089 35776089 4330053775969435713118290 = 4330053775969435713118290
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2316_0 : evalQuadMassHi28Seg 256 35776089 280595 = 4314182920426235757958048 := by decide +kernel
private theorem bin_2316_ok : certInv128FromL 2316 ((eps128Val (2316 - 1) + 1) / 2) ((eps128Val 2316 + 1) / 2) = 431418292042624 := by
  have hL0 : (eps128Val (2316 - 1) + 1) / 2 = 35776089 := by decide +kernel
  have hL1 : (eps128Val 2316 + 1) / 2 = 36056684 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4314182920426235757958048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 280595) (by decide +kernel) (by decide +kernel) seg_2316_0 ?_
  change runQuadMassHi28 256 524288 1 36056684 36056684 4314182920426235757958048 = 4314182920426235757958048
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2317_0 : evalQuadMassHi28Seg 256 36056684 282796 = 4322551370292492685306623 := by decide +kernel
private theorem bin_2317_ok : certInv128FromL 2317 ((eps128Val (2317 - 1) + 1) / 2) ((eps128Val 2317 + 1) / 2) = 432255137029250 := by
  have hL0 : (eps128Val (2317 - 1) + 1) / 2 = 36056684 := by decide +kernel
  have hL1 : (eps128Val 2317 + 1) / 2 = 36339480 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4322551370292492685306623) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 282796) (by decide +kernel) (by decide +kernel) seg_2317_0 ?_
  change runQuadMassHi28 256 524288 1 36339480 36339480 4322551370292492685306623 = 4322551370292492685306623
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2318_0 : evalQuadMassHi28Seg 256 36339480 285014 = 4313429390208282034308352 := by decide +kernel
private theorem bin_2318_ok : certInv128FromL 2318 ((eps128Val (2318 - 1) + 1) / 2) ((eps128Val 2318 + 1) / 2) = 431342939020829 := by
  have hL0 : (eps128Val (2318 - 1) + 1) / 2 = 36339480 := by decide +kernel
  have hL1 : (eps128Val 2318 + 1) / 2 = 36624494 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4313429390208282034308352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 285014) (by decide +kernel) (by decide +kernel) seg_2318_0 ?_
  change runQuadMassHi28 256 524288 1 36624494 36624494 4313429390208282034308352 = 4313429390208282034308352
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2319_0 : evalQuadMassHi28Seg 256 36624494 287250 = 4318309071312159771564122 := by decide +kernel
private theorem bin_2319_ok : certInv128FromL 2319 ((eps128Val (2319 - 1) + 1) / 2) ((eps128Val 2319 + 1) / 2) = 431830907131216 := by
  have hL0 : (eps128Val (2319 - 1) + 1) / 2 = 36624494 := by decide +kernel
  have hL1 : (eps128Val 2319 + 1) / 2 = 36911744 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4318309071312159771564122) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 287250) (by decide +kernel) (by decide +kernel) seg_2319_0 ?_
  change runQuadMassHi28 256 524288 1 36911744 36911744 4318309071312159771564122 = 4318309071312159771564122
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2320_0 : evalQuadMassHi28Seg 256 36911744 289502 = 4301013125056317846489129 := by decide +kernel
private theorem bin_2320_ok : certInv128FromL 2320 ((eps128Val (2320 - 1) + 1) / 2) ((eps128Val 2320 + 1) / 2) = 430101312505632 := by
  have hL0 : (eps128Val (2320 - 1) + 1) / 2 = 36911744 := by decide +kernel
  have hL1 : (eps128Val 2320 + 1) / 2 = 37201246 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4301013125056317846489129) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 289502) (by decide +kernel) (by decide +kernel) seg_2320_0 ?_
  change runQuadMassHi28 256 524288 1 37201246 37201246 4301013125056317846489129 = 4301013125056317846489129
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2321_0 : evalQuadMassHi28Seg 512 37201246 291773 = 4303820784631671664249340 := by decide +kernel
private theorem bin_2321_ok : certInv128FromL 2321 ((eps128Val (2321 - 1) + 1) / 2) ((eps128Val 2321 + 1) / 2) = 430382078463168 := by
  have hL0 : (eps128Val (2321 - 1) + 1) / 2 = 37201246 := by decide +kernel
  have hL1 : (eps128Val 2321 + 1) / 2 = 37493019 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4303820784631671664249340) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 291773) (by decide +kernel) (by decide +kernel) seg_2321_0 ?_
  change runQuadMassHi28 512 524288 1 37493019 37493019 4303820784631671664249340 = 4303820784631671664249340
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2322_0 : evalQuadMassHi28Seg 512 37493019 294062 = 4316981106122258766915908 := by decide +kernel
private theorem bin_2322_ok : certInv128FromL 2322 ((eps128Val (2322 - 1) + 1) / 2) ((eps128Val 2322 + 1) / 2) = 431698110612226 := by
  have hL0 : (eps128Val (2322 - 1) + 1) / 2 = 37493019 := by decide +kernel
  have hL1 : (eps128Val 2322 + 1) / 2 = 37787081 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4316981106122258766915908) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 294062) (by decide +kernel) (by decide +kernel) seg_2322_0 ?_
  change runQuadMassHi28 512 524288 1 37787081 37787081 4316981106122258766915908 = 4316981106122258766915908
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2323_0 : evalQuadMassHi28Seg 512 37787081 296367 = 4318574458871580418191222 := by decide +kernel
private theorem bin_2323_ok : certInv128FromL 2323 ((eps128Val (2323 - 1) + 1) / 2) ((eps128Val 2323 + 1) / 2) = 431857445887159 := by
  have hL0 : (eps128Val (2323 - 1) + 1) / 2 = 37787081 := by decide +kernel
  have hL1 : (eps128Val 2323 + 1) / 2 = 38083448 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4318574458871580418191222) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 296367) (by decide +kernel) (by decide +kernel) seg_2323_0 ?_
  change runQuadMassHi28 512 524288 1 38083448 38083448 4318574458871580418191222 = 4318574458871580418191222
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2324_0 : evalQuadMassHi28Seg 512 38083448 298693 = 4276080605022061802617801 := by decide +kernel
private theorem bin_2324_ok : certInv128FromL 2324 ((eps128Val (2324 - 1) + 1) / 2) ((eps128Val 2324 + 1) / 2) = 427608060502207 := by
  have hL0 : (eps128Val (2324 - 1) + 1) / 2 = 38083448 := by decide +kernel
  have hL1 : (eps128Val 2324 + 1) / 2 = 38382141 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4276080605022061802617801) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 298693) (by decide +kernel) (by decide +kernel) seg_2324_0 ?_
  change runQuadMassHi28 512 524288 1 38382141 38382141 4276080605022061802617801 = 4276080605022061802617801
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2325_0 : evalQuadMassHi28Seg 512 38382141 301034 = 4314949670743329274214051 := by decide +kernel
private theorem bin_2325_ok : certInv128FromL 2325 ((eps128Val (2325 - 1) + 1) / 2) ((eps128Val 2325 + 1) / 2) = 431494967074333 := by
  have hL0 : (eps128Val (2325 - 1) + 1) / 2 = 38382141 := by decide +kernel
  have hL1 : (eps128Val 2325 + 1) / 2 = 38683175 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4314949670743329274214051) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 301034) (by decide +kernel) (by decide +kernel) seg_2325_0 ?_
  change runQuadMassHi28 512 524288 1 38683175 38683175 4314949670743329274214051 = 4314949670743329274214051
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_07 : SwNatBst Int := (NI 2316 431418292042624 (NI 2311 431960743965750 (NI 2308 435268209384699 (NI 2307 432345724901918 (NI 2306 435890197038616 EI EI) EI) (NI 2310 431862021952816 (NI 2309 432600329396379 EI EI) EI)) (NI 2314 431144379824682 (NI 2313 432710785383074 (NI 2312 434420877970641 EI EI) EI) (NI 2315 433005377596944 EI EI))) (NI 2321 430382078463168 (NI 2319 431830907131216 (NI 2318 431342939020829 (NI 2317 432255137029250 EI EI) EI) (NI 2320 430101312505632 EI EI)) (NI 2324 427608060502207 (NI 2323 431857445887159 (NI 2322 431698110612226 EI EI) EI) (NI 2325 431494967074333 EI EI))))
theorem inv128Tree_07_range : inv128Tree_07.checkRange 2306 20 = true := by decide +kernel

private theorem node_ok {k : Nat} {v : Int} {l r : SwNatBst Int}
    (hk : certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v)
    (hl : ∀ x y, l.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y)
    (hr : ∀ x y, r.get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y) :
    ∀ x y, (SwNatBst.node k v l r).get x = some y → certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro x y h; simp only [SwNatBst.get] at h
  by_cases h1 : (x == k) = true
  · simp only [h1] at h; simp only [beq_iff_eq] at h1; subst h1; injection h with hy; subst hy; exact hk
  · simp only [h1] at h
    by_cases h2 : x < k
    · simp only [h2, ↓reduceIte] at h; exact hl x y h
    · simp only [h2, ↓reduceIte] at h; exact hr x y h

private theorem empty_ok : ∀ x y, (@SwNatBst.empty Int).get x = some y →
    certInv128FromL x ((eps128Val (x - 1) + 1) / 2) ((eps128Val x + 1) / 2) = y := by
  intro _ _ h; simp [SwNatBst.get] at h

theorem inv128Tree_07_ok {k : Nat} {v : Int} (h : inv128Tree_07.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2316_ok (node_ok bin_2311_ok (node_ok bin_2308_ok (node_ok bin_2307_ok (node_ok bin_2306_ok empty_ok empty_ok) empty_ok) (node_ok bin_2310_ok (node_ok bin_2309_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2314_ok (node_ok bin_2313_ok (node_ok bin_2312_ok empty_ok empty_ok) empty_ok) (node_ok bin_2315_ok empty_ok empty_ok))) (node_ok bin_2321_ok (node_ok bin_2319_ok (node_ok bin_2318_ok (node_ok bin_2317_ok empty_ok empty_ok) empty_ok) (node_ok bin_2320_ok empty_ok empty_ok)) (node_ok bin_2324_ok (node_ok bin_2323_ok (node_ok bin_2322_ok empty_ok empty_ok) empty_ok) (node_ok bin_2325_ok empty_ok empty_ok)))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
