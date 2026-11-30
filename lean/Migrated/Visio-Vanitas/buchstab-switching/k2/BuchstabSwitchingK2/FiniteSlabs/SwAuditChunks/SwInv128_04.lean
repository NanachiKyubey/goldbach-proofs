import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2219_0 : evalQuadMassHi28Seg 256 16767915 131513 = 4513014457540817788272576 := by decide +kernel
private theorem bin_2219_ok : certInv128FromL 2219 ((eps128Val (2219 - 1) + 1) / 2) ((eps128Val 2219 + 1) / 2) = 451301445754082 := by
  have hL0 : (eps128Val (2219 - 1) + 1) / 2 = 16767915 := by decide +kernel
  have hL1 : (eps128Val 2219 + 1) / 2 = 16899428 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4513014457540817788272576) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 131513) (by decide +kernel) (by decide +kernel) seg_2219_0 ?_
  change runQuadMassHi28 256 524288 1 16899428 16899428 4513014457540817788272576 = 4513014457540817788272576
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2220_0 : evalQuadMassHi28Seg 256 16899428 132544 = 4485932674667086202569371 := by decide +kernel
private theorem bin_2220_ok : certInv128FromL 2220 ((eps128Val (2220 - 1) + 1) / 2) ((eps128Val 2220 + 1) / 2) = 448593267466709 := by
  have hL0 : (eps128Val (2220 - 1) + 1) / 2 = 16899428 := by decide +kernel
  have hL1 : (eps128Val 2220 + 1) / 2 = 17031972 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4485932674667086202569371) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 132544) (by decide +kernel) (by decide +kernel) seg_2220_0 ?_
  change runQuadMassHi28 256 524288 1 17031972 17031972 4485932674667086202569371 = 4485932674667086202569371
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2221_0 : evalQuadMassHi28Seg 256 17031972 133583 = 4469079797382773534487146 := by decide +kernel
private theorem bin_2221_ok : certInv128FromL 2221 ((eps128Val (2221 - 1) + 1) / 2) ((eps128Val 2221 + 1) / 2) = 446907979738278 := by
  have hL0 : (eps128Val (2221 - 1) + 1) / 2 = 17031972 := by decide +kernel
  have hL1 : (eps128Val 2221 + 1) / 2 = 17165555 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4469079797382773534487146) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 133583) (by decide +kernel) (by decide +kernel) seg_2221_0 ?_
  change runQuadMassHi28 256 524288 1 17165555 17165555 4469079797382773534487146 = 4469079797382773534487146
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2222_0 : evalQuadMassHi28Seg 256 17165555 134631 = 4500091840264557810364072 := by decide +kernel
private theorem bin_2222_ok : certInv128FromL 2222 ((eps128Val (2222 - 1) + 1) / 2) ((eps128Val 2222 + 1) / 2) = 450009184026456 := by
  have hL0 : (eps128Val (2222 - 1) + 1) / 2 = 17165555 := by decide +kernel
  have hL1 : (eps128Val 2222 + 1) / 2 = 17300186 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4500091840264557810364072) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 134631) (by decide +kernel) (by decide +kernel) seg_2222_0 ?_
  change runQuadMassHi28 256 524288 1 17300186 17300186 4500091840264557810364072 = 4500091840264557810364072
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2223_0 : evalQuadMassHi28Seg 256 17300186 135687 = 4479727184419920475278049 := by decide +kernel
private theorem bin_2223_ok : certInv128FromL 2223 ((eps128Val (2223 - 1) + 1) / 2) ((eps128Val 2223 + 1) / 2) = 447972718441993 := by
  have hL0 : (eps128Val (2223 - 1) + 1) / 2 = 17300186 := by decide +kernel
  have hL1 : (eps128Val 2223 + 1) / 2 = 17435873 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4479727184419920475278049) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 135687) (by decide +kernel) (by decide +kernel) seg_2223_0 ?_
  change runQuadMassHi28 256 524288 1 17435873 17435873 4479727184419920475278049 = 4479727184419920475278049
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2224_0 : evalQuadMassHi28Seg 256 17435873 136751 = 4485844335156267512735959 := by decide +kernel
private theorem bin_2224_ok : certInv128FromL 2224 ((eps128Val (2224 - 1) + 1) / 2) ((eps128Val 2224 + 1) / 2) = 448584433515627 := by
  have hL0 : (eps128Val (2224 - 1) + 1) / 2 = 17435873 := by decide +kernel
  have hL1 : (eps128Val 2224 + 1) / 2 = 17572624 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4485844335156267512735959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 136751) (by decide +kernel) (by decide +kernel) seg_2224_0 ?_
  change runQuadMassHi28 256 524288 1 17572624 17572624 4485844335156267512735959 = 4485844335156267512735959
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2225_0 : evalQuadMassHi28Seg 256 17572624 137824 = 4517472155921932143980998 := by decide +kernel
private theorem bin_2225_ok : certInv128FromL 2225 ((eps128Val (2225 - 1) + 1) / 2) ((eps128Val 2225 + 1) / 2) = 451747215592194 := by
  have hL0 : (eps128Val (2225 - 1) + 1) / 2 = 17572624 := by decide +kernel
  have hL1 : (eps128Val 2225 + 1) / 2 = 17710448 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4517472155921932143980998) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 137824) (by decide +kernel) (by decide +kernel) seg_2225_0 ?_
  change runQuadMassHi28 256 524288 1 17710448 17710448 4517472155921932143980998 = 4517472155921932143980998
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2226_0 : evalQuadMassHi28Seg 256 17710448 138905 = 4485388251161969291794274 := by decide +kernel
private theorem bin_2226_ok : certInv128FromL 2226 ((eps128Val (2226 - 1) + 1) / 2) ((eps128Val 2226 + 1) / 2) = 448538825116197 := by
  have hL0 : (eps128Val (2226 - 1) + 1) / 2 = 17710448 := by decide +kernel
  have hL1 : (eps128Val 2226 + 1) / 2 = 17849353 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4485388251161969291794274) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 138905) (by decide +kernel) (by decide +kernel) seg_2226_0 ?_
  change runQuadMassHi28 256 524288 1 17849353 17849353 4485388251161969291794274 = 4485388251161969291794274
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2227_0 : evalQuadMassHi28Seg 256 17849353 139994 = 4479553314995502632246622 := by decide +kernel
private theorem bin_2227_ok : certInv128FromL 2227 ((eps128Val (2227 - 1) + 1) / 2) ((eps128Val 2227 + 1) / 2) = 447955331499551 := by
  have hL0 : (eps128Val (2227 - 1) + 1) / 2 = 17849353 := by decide +kernel
  have hL1 : (eps128Val 2227 + 1) / 2 = 17989347 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4479553314995502632246622) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 139994) (by decide +kernel) (by decide +kernel) seg_2227_0 ?_
  change runQuadMassHi28 256 524288 1 17989347 17989347 4479553314995502632246622 = 4479553314995502632246622
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2228_0 : evalQuadMassHi28Seg 256 17989347 141092 = 4495084518393417400915956 := by decide +kernel
private theorem bin_2228_ok : certInv128FromL 2228 ((eps128Val (2228 - 1) + 1) / 2) ((eps128Val 2228 + 1) / 2) = 449508451839342 := by
  have hL0 : (eps128Val (2228 - 1) + 1) / 2 = 17989347 := by decide +kernel
  have hL1 : (eps128Val 2228 + 1) / 2 = 18130439 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4495084518393417400915956) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 141092) (by decide +kernel) (by decide +kernel) seg_2228_0 ?_
  change runQuadMassHi28 256 524288 1 18130439 18130439 4495084518393417400915956 = 4495084518393417400915956
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2229_0 : evalQuadMassHi28Seg 256 18130439 142199 = 4496666656956265667444833 := by decide +kernel
private theorem bin_2229_ok : certInv128FromL 2229 ((eps128Val (2229 - 1) + 1) / 2) ((eps128Val 2229 + 1) / 2) = 449666665695627 := by
  have hL0 : (eps128Val (2229 - 1) + 1) / 2 = 18130439 := by decide +kernel
  have hL1 : (eps128Val 2229 + 1) / 2 = 18272638 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4496666656956265667444833) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 142199) (by decide +kernel) (by decide +kernel) seg_2229_0 ?_
  change runQuadMassHi28 256 524288 1 18272638 18272638 4496666656956265667444833 = 4496666656956265667444833
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2230_0 : evalQuadMassHi28Seg 256 18272638 143314 = 4473082925368471383945379 := by decide +kernel
private theorem bin_2230_ok : certInv128FromL 2230 ((eps128Val (2230 - 1) + 1) / 2) ((eps128Val 2230 + 1) / 2) = 447308292536848 := by
  have hL0 : (eps128Val (2230 - 1) + 1) / 2 = 18272638 := by decide +kernel
  have hL1 : (eps128Val 2230 + 1) / 2 = 18415952 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4473082925368471383945379) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 143314) (by decide +kernel) (by decide +kernel) seg_2230_0 ?_
  change runQuadMassHi28 256 524288 1 18415952 18415952 4473082925368471383945379 = 4473082925368471383945379
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2231_0 : evalQuadMassHi28Seg 256 18415952 144438 = 4491691195838260649894601 := by decide +kernel
private theorem bin_2231_ok : certInv128FromL 2231 ((eps128Val (2231 - 1) + 1) / 2) ((eps128Val 2231 + 1) / 2) = 449169119583827 := by
  have hL0 : (eps128Val (2231 - 1) + 1) / 2 = 18415952 := by decide +kernel
  have hL1 : (eps128Val 2231 + 1) / 2 = 18560390 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4491691195838260649894601) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 144438) (by decide +kernel) (by decide +kernel) seg_2231_0 ?_
  change runQuadMassHi28 256 524288 1 18560390 18560390 4491691195838260649894601 = 4491691195838260649894601
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2232_0 : evalQuadMassHi28Seg 256 18560390 145571 = 4476954213256767335785590 := by decide +kernel
private theorem bin_2232_ok : certInv128FromL 2232 ((eps128Val (2232 - 1) + 1) / 2) ((eps128Val 2232 + 1) / 2) = 447695421325677 := by
  have hL0 : (eps128Val (2232 - 1) + 1) / 2 = 18560390 := by decide +kernel
  have hL1 : (eps128Val 2232 + 1) / 2 = 18705961 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4476954213256767335785590) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 145571) (by decide +kernel) (by decide +kernel) seg_2232_0 ?_
  change runQuadMassHi28 256 524288 1 18705961 18705961 4476954213256767335785590 = 4476954213256767335785590
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2233_0 : evalQuadMassHi28Seg 256 18705961 146713 = 4479129318142254921030257 := by decide +kernel
private theorem bin_2233_ok : certInv128FromL 2233 ((eps128Val (2233 - 1) + 1) / 2) ((eps128Val 2233 + 1) / 2) = 447912931814226 := by
  have hL0 : (eps128Val (2233 - 1) + 1) / 2 = 18705961 := by decide +kernel
  have hL1 : (eps128Val 2233 + 1) / 2 = 18852674 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4479129318142254921030257) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 146713) (by decide +kernel) (by decide +kernel) seg_2233_0 ?_
  change runQuadMassHi28 256 524288 1 18852674 18852674 4479129318142254921030257 = 4479129318142254921030257
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2234_0 : evalQuadMassHi28Seg 256 18852674 147863 = 4459099595719699448171212 := by decide +kernel
private theorem bin_2234_ok : certInv128FromL 2234 ((eps128Val (2234 - 1) + 1) / 2) ((eps128Val 2234 + 1) / 2) = 445909959571970 := by
  have hL0 : (eps128Val (2234 - 1) + 1) / 2 = 18852674 := by decide +kernel
  have hL1 : (eps128Val 2234 + 1) / 2 = 19000537 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4459099595719699448171212) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 147863) (by decide +kernel) (by decide +kernel) seg_2234_0 ?_
  change runQuadMassHi28 256 524288 1 19000537 19000537 4459099595719699448171212 = 4459099595719699448171212
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2235_0 : evalQuadMassHi28Seg 256 19000537 149023 = 4516618274082247372637481 := by decide +kernel
private theorem bin_2235_ok : certInv128FromL 2235 ((eps128Val (2235 - 1) + 1) / 2) ((eps128Val 2235 + 1) / 2) = 451661827408225 := by
  have hL0 : (eps128Val (2235 - 1) + 1) / 2 = 19000537 := by decide +kernel
  have hL1 : (eps128Val 2235 + 1) / 2 = 19149560 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4516618274082247372637481) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 149023) (by decide +kernel) (by decide +kernel) seg_2235_0 ?_
  change runQuadMassHi28 256 524288 1 19149560 19149560 4516618274082247372637481 = 4516618274082247372637481
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2236_0 : evalQuadMassHi28Seg 256 19149560 150192 = 4463805813294766922006085 := by decide +kernel
private theorem bin_2236_ok : certInv128FromL 2236 ((eps128Val (2236 - 1) + 1) / 2) ((eps128Val 2236 + 1) / 2) = 446380581329477 := by
  have hL0 : (eps128Val (2236 - 1) + 1) / 2 = 19149560 := by decide +kernel
  have hL1 : (eps128Val 2236 + 1) / 2 = 19299752 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4463805813294766922006085) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 150192) (by decide +kernel) (by decide +kernel) seg_2236_0 ?_
  change runQuadMassHi28 256 524288 1 19299752 19299752 4463805813294766922006085 = 4463805813294766922006085
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2237_0 : evalQuadMassHi28Seg 256 19299752 151370 = 4492250570434490089447582 := by decide +kernel
private theorem bin_2237_ok : certInv128FromL 2237 ((eps128Val (2237 - 1) + 1) / 2) ((eps128Val 2237 + 1) / 2) = 449225057043450 := by
  have hL0 : (eps128Val (2237 - 1) + 1) / 2 = 19299752 := by decide +kernel
  have hL1 : (eps128Val 2237 + 1) / 2 = 19451122 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4492250570434490089447582) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 151370) (by decide +kernel) (by decide +kernel) seg_2237_0 ?_
  change runQuadMassHi28 256 524288 1 19451122 19451122 4492250570434490089447582 = 4492250570434490089447582
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2238_0 : evalQuadMassHi28Seg 256 19451122 152557 = 4464252972647029228352191 := by decide +kernel
private theorem bin_2238_ok : certInv128FromL 2238 ((eps128Val (2238 - 1) + 1) / 2) ((eps128Val 2238 + 1) / 2) = 446425297264703 := by
  have hL0 : (eps128Val (2238 - 1) + 1) / 2 = 19451122 := by decide +kernel
  have hL1 : (eps128Val 2238 + 1) / 2 = 19603679 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4464252972647029228352191) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 152557) (by decide +kernel) (by decide +kernel) seg_2238_0 ?_
  change runQuadMassHi28 256 524288 1 19603679 19603679 4464252972647029228352191 = 4464252972647029228352191
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2239_0 : evalQuadMassHi28Seg 256 19603679 153754 = 4499907951898592672738736 := by decide +kernel
private theorem bin_2239_ok : certInv128FromL 2239 ((eps128Val (2239 - 1) + 1) / 2) ((eps128Val 2239 + 1) / 2) = 449990795189860 := by
  have hL0 : (eps128Val (2239 - 1) + 1) / 2 = 19603679 := by decide +kernel
  have hL1 : (eps128Val 2239 + 1) / 2 = 19757433 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4499907951898592672738736) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 153754) (by decide +kernel) (by decide +kernel) seg_2239_0 ?_
  change runQuadMassHi28 256 524288 1 19757433 19757433 4499907951898592672738736 = 4499907951898592672738736
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2240_0 : evalQuadMassHi28Seg 256 19757433 154959 = 4464673465551932503908577 := by decide +kernel
private theorem bin_2240_ok : certInv128FromL 2240 ((eps128Val (2240 - 1) + 1) / 2) ((eps128Val 2240 + 1) / 2) = 446467346555194 := by
  have hL0 : (eps128Val (2240 - 1) + 1) / 2 = 19757433 := by decide +kernel
  have hL1 : (eps128Val 2240 + 1) / 2 = 19912392 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4464673465551932503908577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 154959) (by decide +kernel) (by decide +kernel) seg_2240_0 ?_
  change runQuadMassHi28 256 524288 1 19912392 19912392 4464673465551932503908577 = 4464673465551932503908577
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2241_0 : evalQuadMassHi28Seg 256 19912392 156175 = 4454368702274017969406118 := by decide +kernel
private theorem bin_2241_ok : certInv128FromL 2241 ((eps128Val (2241 - 1) + 1) / 2) ((eps128Val 2241 + 1) / 2) = 445436870227402 := by
  have hL0 : (eps128Val (2241 - 1) + 1) / 2 = 19912392 := by decide +kernel
  have hL1 : (eps128Val 2241 + 1) / 2 = 20068567 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4454368702274017969406118) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 156175) (by decide +kernel) (by decide +kernel) seg_2241_0 ?_
  change runQuadMassHi28 256 524288 1 20068567 20068567 4454368702274017969406118 = 4454368702274017969406118
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2242_0 : evalQuadMassHi28Seg 256 20068567 157400 = 4466641400407431603254454 := by decide +kernel
private theorem bin_2242_ok : certInv128FromL 2242 ((eps128Val (2242 - 1) + 1) / 2) ((eps128Val 2242 + 1) / 2) = 446664140040744 := by
  have hL0 : (eps128Val (2242 - 1) + 1) / 2 = 20068567 := by decide +kernel
  have hL1 : (eps128Val 2242 + 1) / 2 = 20225967 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4466641400407431603254454) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 157400) (by decide +kernel) (by decide +kernel) seg_2242_0 ?_
  change runQuadMassHi28 256 524288 1 20225967 20225967 4466641400407431603254454 = 4466641400407431603254454
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2243_0 : evalQuadMassHi28Seg 256 20225967 158634 = 4463339349196829831478598 := by decide +kernel
private theorem bin_2243_ok : certInv128FromL 2243 ((eps128Val (2243 - 1) + 1) / 2) ((eps128Val 2243 + 1) / 2) = 446333934919683 := by
  have hL0 : (eps128Val (2243 - 1) + 1) / 2 = 20225967 := by decide +kernel
  have hL1 : (eps128Val 2243 + 1) / 2 = 20384601 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4463339349196829831478598) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 158634) (by decide +kernel) (by decide +kernel) seg_2243_0 ?_
  change runQuadMassHi28 256 524288 1 20384601 20384601 4463339349196829831478598 = 4463339349196829831478598
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2244_0 : evalQuadMassHi28Seg 256 20384601 159878 = 4448219411700230981562143 := by decide +kernel
private theorem bin_2244_ok : certInv128FromL 2244 ((eps128Val (2244 - 1) + 1) / 2) ((eps128Val 2244 + 1) / 2) = 444821941170024 := by
  have hL0 : (eps128Val (2244 - 1) + 1) / 2 = 20384601 := by decide +kernel
  have hL1 : (eps128Val 2244 + 1) / 2 = 20544479 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4448219411700230981562143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 159878) (by decide +kernel) (by decide +kernel) seg_2244_0 ?_
  change runQuadMassHi28 256 524288 1 20544479 20544479 4448219411700230981562143 = 4448219411700230981562143
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2245_0 : evalQuadMassHi28Seg 256 20544479 161133 = 4447574712007851338291090 := by decide +kernel
private theorem bin_2245_ok : certInv128FromL 2245 ((eps128Val (2245 - 1) + 1) / 2) ((eps128Val 2245 + 1) / 2) = 444757471200786 := by
  have hL0 : (eps128Val (2245 - 1) + 1) / 2 = 20544479 := by decide +kernel
  have hL1 : (eps128Val 2245 + 1) / 2 = 20705612 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4447574712007851338291090) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 161133) (by decide +kernel) (by decide +kernel) seg_2245_0 ?_
  change runQuadMassHi28 256 524288 1 20705612 20705612 4447574712007851338291090 = 4447574712007851338291090
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2246_0 : evalQuadMassHi28Seg 256 20705612 162396 = 4437461278373284247482575 := by decide +kernel
private theorem bin_2246_ok : certInv128FromL 2246 ((eps128Val (2246 - 1) + 1) / 2) ((eps128Val 2246 + 1) / 2) = 443746127837329 := by
  have hL0 : (eps128Val (2246 - 1) + 1) / 2 = 20705612 := by decide +kernel
  have hL1 : (eps128Val 2246 + 1) / 2 = 20868008 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4437461278373284247482575) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 162396) (by decide +kernel) (by decide +kernel) seg_2246_0 ?_
  change runQuadMassHi28 256 524288 1 20868008 20868008 4437461278373284247482575 = 4437461278373284247482575
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2247_0 : evalQuadMassHi28Seg 256 20868008 163670 = 4437116563378559292032595 := by decide +kernel
private theorem bin_2247_ok : certInv128FromL 2247 ((eps128Val (2247 - 1) + 1) / 2) ((eps128Val 2247 + 1) / 2) = 443711656337856 := by
  have hL0 : (eps128Val (2247 - 1) + 1) / 2 = 20868008 := by decide +kernel
  have hL1 : (eps128Val 2247 + 1) / 2 = 21031678 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4437116563378559292032595) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 163670) (by decide +kernel) (by decide +kernel) seg_2247_0 ?_
  change runQuadMassHi28 256 524288 1 21031678 21031678 4437116563378559292032595 = 4437116563378559292032595
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2248_0 : evalQuadMassHi28Seg 256 21031678 164953 = 4473336809083767744784816 := by decide +kernel
private theorem bin_2248_ok : certInv128FromL 2248 ((eps128Val (2248 - 1) + 1) / 2) ((eps128Val 2248 + 1) / 2) = 447333680908377 := by
  have hL0 : (eps128Val (2248 - 1) + 1) / 2 = 21031678 := by decide +kernel
  have hL1 : (eps128Val 2248 + 1) / 2 = 21196631 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4473336809083767744784816) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 164953) (by decide +kernel) (by decide +kernel) seg_2248_0 ?_
  change runQuadMassHi28 256 524288 1 21196631 21196631 4473336809083767744784816 = 4473336809083767744784816
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2249_0 : evalQuadMassHi28Seg 256 21196631 166247 = 4443681968555752021561375 := by decide +kernel
private theorem bin_2249_ok : certInv128FromL 2249 ((eps128Val (2249 - 1) + 1) / 2) ((eps128Val 2249 + 1) / 2) = 444368196855576 := by
  have hL0 : (eps128Val (2249 - 1) + 1) / 2 = 21196631 := by decide +kernel
  have hL1 : (eps128Val 2249 + 1) / 2 = 21362878 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4443681968555752021561375) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 166247) (by decide +kernel) (by decide +kernel) seg_2249_0 ?_
  change runQuadMassHi28 256 524288 1 21362878 21362878 4443681968555752021561375 = 4443681968555752021561375
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2250_0 : evalQuadMassHi28Seg 256 21362878 167552 = 4415196669160934191028057 := by decide +kernel
private theorem bin_2250_ok : certInv128FromL 2250 ((eps128Val (2250 - 1) + 1) / 2) ((eps128Val 2250 + 1) / 2) = 441519666916094 := by
  have hL0 : (eps128Val (2250 - 1) + 1) / 2 = 21362878 := by decide +kernel
  have hL1 : (eps128Val 2250 + 1) / 2 = 21530430 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4415196669160934191028057) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 167552) (by decide +kernel) (by decide +kernel) seg_2250_0 ?_
  change runQuadMassHi28 256 524288 1 21530430 21530430 4415196669160934191028057 = 4415196669160934191028057
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2251_0 : evalQuadMassHi28Seg 256 21530430 168865 = 4452316065901853103403481 := by decide +kernel
private theorem bin_2251_ok : certInv128FromL 2251 ((eps128Val (2251 - 1) + 1) / 2) ((eps128Val 2251 + 1) / 2) = 445231606590186 := by
  have hL0 : (eps128Val (2251 - 1) + 1) / 2 = 21530430 := by decide +kernel
  have hL1 : (eps128Val 2251 + 1) / 2 = 21699295 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4452316065901853103403481) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 168865) (by decide +kernel) (by decide +kernel) seg_2251_0 ?_
  change runQuadMassHi28 256 524288 1 21699295 21699295 4452316065901853103403481 = 4452316065901853103403481
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2252_0 : evalQuadMassHi28Seg 256 21699295 170189 = 4438112280503443053632952 := by decide +kernel
private theorem bin_2252_ok : certInv128FromL 2252 ((eps128Val (2252 - 1) + 1) / 2) ((eps128Val 2252 + 1) / 2) = 443811228050345 := by
  have hL0 : (eps128Val (2252 - 1) + 1) / 2 = 21699295 := by decide +kernel
  have hL1 : (eps128Val 2252 + 1) / 2 = 21869484 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4438112280503443053632952) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 170189) (by decide +kernel) (by decide +kernel) seg_2252_0 ?_
  change runQuadMassHi28 256 524288 1 21869484 21869484 4438112280503443053632952 = 4438112280503443053632952
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2253_0 : evalQuadMassHi28Seg 256 21869484 171525 = 4444697244025640637982824 := by decide +kernel
private theorem bin_2253_ok : certInv128FromL 2253 ((eps128Val (2253 - 1) + 1) / 2) ((eps128Val 2253 + 1) / 2) = 444469724402565 := by
  have hL0 : (eps128Val (2253 - 1) + 1) / 2 = 21869484 := by decide +kernel
  have hL1 : (eps128Val 2253 + 1) / 2 = 22041009 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4444697244025640637982824) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 171525) (by decide +kernel) (by decide +kernel) seg_2253_0 ?_
  change runQuadMassHi28 256 524288 1 22041009 22041009 4444697244025640637982824 = 4444697244025640637982824
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2254_0 : evalQuadMassHi28Seg 256 22041009 172870 = 4428864867825417600060928 := by decide +kernel
private theorem bin_2254_ok : certInv128FromL 2254 ((eps128Val (2254 - 1) + 1) / 2) ((eps128Val 2254 + 1) / 2) = 442886486782542 := by
  have hL0 : (eps128Val (2254 - 1) + 1) / 2 = 22041009 := by decide +kernel
  have hL1 : (eps128Val 2254 + 1) / 2 = 22213879 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4428864867825417600060928) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 172870) (by decide +kernel) (by decide +kernel) seg_2254_0 ?_
  change runQuadMassHi28 256 524288 1 22213879 22213879 4428864867825417600060928 = 4428864867825417600060928
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_04 : SwNatBst Int := (NI 2237 449225057043450 (NI 2228 449508451839342 (NI 2223 447972718441993 (NI 2221 446907979738278 (NI 2220 448593267466709 (NI 2219 451301445754082 EI EI) EI) (NI 2222 450009184026456 EI EI)) (NI 2226 448538825116197 (NI 2225 451747215592194 (NI 2224 448584433515627 EI EI) EI) (NI 2227 447955331499551 EI EI))) (NI 2233 447912931814226 (NI 2231 449169119583827 (NI 2230 447308292536848 (NI 2229 449666665695627 EI EI) EI) (NI 2232 447695421325677 EI EI)) (NI 2235 451661827408225 (NI 2234 445909959571970 EI EI) (NI 2236 446380581329477 EI EI)))) (NI 2246 443746127837329 (NI 2242 446664140040744 (NI 2240 446467346555194 (NI 2239 449990795189860 (NI 2238 446425297264703 EI EI) EI) (NI 2241 445436870227402 EI EI)) (NI 2244 444821941170024 (NI 2243 446333934919683 EI EI) (NI 2245 444757471200786 EI EI))) (NI 2251 445231606590186 (NI 2249 444368196855576 (NI 2248 447333680908377 (NI 2247 443711656337856 EI EI) EI) (NI 2250 441519666916094 EI EI)) (NI 2253 444469724402565 (NI 2252 443811228050345 EI EI) (NI 2254 442886486782542 EI EI)))))
theorem inv128Tree_04_range : inv128Tree_04.checkRange 2219 36 = true := by decide +kernel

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

theorem inv128Tree_04_ok {k : Nat} {v : Int} (h : inv128Tree_04.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2237_ok (node_ok bin_2228_ok (node_ok bin_2223_ok (node_ok bin_2221_ok (node_ok bin_2220_ok (node_ok bin_2219_ok empty_ok empty_ok) empty_ok) (node_ok bin_2222_ok empty_ok empty_ok)) (node_ok bin_2226_ok (node_ok bin_2225_ok (node_ok bin_2224_ok empty_ok empty_ok) empty_ok) (node_ok bin_2227_ok empty_ok empty_ok))) (node_ok bin_2233_ok (node_ok bin_2231_ok (node_ok bin_2230_ok (node_ok bin_2229_ok empty_ok empty_ok) empty_ok) (node_ok bin_2232_ok empty_ok empty_ok)) (node_ok bin_2235_ok (node_ok bin_2234_ok empty_ok empty_ok) (node_ok bin_2236_ok empty_ok empty_ok)))) (node_ok bin_2246_ok (node_ok bin_2242_ok (node_ok bin_2240_ok (node_ok bin_2239_ok (node_ok bin_2238_ok empty_ok empty_ok) empty_ok) (node_ok bin_2241_ok empty_ok empty_ok)) (node_ok bin_2244_ok (node_ok bin_2243_ok empty_ok empty_ok) (node_ok bin_2245_ok empty_ok empty_ok))) (node_ok bin_2251_ok (node_ok bin_2249_ok (node_ok bin_2248_ok (node_ok bin_2247_ok empty_ok empty_ok) empty_ok) (node_ok bin_2250_ok empty_ok empty_ok)) (node_ok bin_2253_ok (node_ok bin_2252_ok empty_ok empty_ok) (node_ok bin_2254_ok empty_ok empty_ok))))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
