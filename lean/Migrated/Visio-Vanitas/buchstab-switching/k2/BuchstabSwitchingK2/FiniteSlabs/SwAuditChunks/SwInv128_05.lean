import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2255_0 : evalQuadMassHi28Seg 256 22213879 174225 = 4454039501657639304339409 := by decide +kernel
private theorem bin_2255_ok : certInv128FromL 2255 ((eps128Val (2255 - 1) + 1) / 2) ((eps128Val 2255 + 1) / 2) = 445403950165764 := by
  have hL0 : (eps128Val (2255 - 1) + 1) / 2 = 22213879 := by decide +kernel
  have hL1 : (eps128Val 2255 + 1) / 2 = 22388104 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4454039501657639304339409) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 174225) (by decide +kernel) (by decide +kernel) seg_2255_0 ?_
  change runQuadMassHi28 256 524288 1 22388104 22388104 4454039501657639304339409 = 4454039501657639304339409
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2256_0 : evalQuadMassHi28Seg 256 22388104 175592 = 4430499864469660664487321 := by decide +kernel
private theorem bin_2256_ok : certInv128FromL 2256 ((eps128Val (2256 - 1) + 1) / 2) ((eps128Val 2256 + 1) / 2) = 443049986446967 := by
  have hL0 : (eps128Val (2256 - 1) + 1) / 2 = 22388104 := by decide +kernel
  have hL1 : (eps128Val 2256 + 1) / 2 = 22563696 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4430499864469660664487321) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 175592) (by decide +kernel) (by decide +kernel) seg_2256_0 ?_
  change runQuadMassHi28 256 524288 1 22563696 22563696 4430499864469660664487321 = 4430499864469660664487321
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2257_0 : evalQuadMassHi28Seg 256 22563696 176970 = 4459815373873642630171081 := by decide +kernel
private theorem bin_2257_ok : certInv128FromL 2257 ((eps128Val (2257 - 1) + 1) / 2) ((eps128Val 2257 + 1) / 2) = 445981537387365 := by
  have hL0 : (eps128Val (2257 - 1) + 1) / 2 = 22563696 := by decide +kernel
  have hL1 : (eps128Val 2257 + 1) / 2 = 22740666 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4459815373873642630171081) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 176970) (by decide +kernel) (by decide +kernel) seg_2257_0 ?_
  change runQuadMassHi28 256 524288 1 22740666 22740666 4459815373873642630171081 = 4459815373873642630171081
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2258_0 : evalQuadMassHi28Seg 256 22740666 178357 = 4422125497535147839658150 := by decide +kernel
private theorem bin_2258_ok : certInv128FromL 2258 ((eps128Val (2258 - 1) + 1) / 2) ((eps128Val 2258 + 1) / 2) = 442212549753515 := by
  have hL0 : (eps128Val (2258 - 1) + 1) / 2 = 22740666 := by decide +kernel
  have hL1 : (eps128Val 2258 + 1) / 2 = 22919023 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4422125497535147839658150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 178357) (by decide +kernel) (by decide +kernel) seg_2258_0 ?_
  change runQuadMassHi28 256 524288 1 22919023 22919023 4422125497535147839658150 = 4422125497535147839658150
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2259_0 : evalQuadMassHi28Seg 256 22919023 179756 = 4428810919276144126211541 := by decide +kernel
private theorem bin_2259_ok : certInv128FromL 2259 ((eps128Val (2259 - 1) + 1) / 2) ((eps128Val 2259 + 1) / 2) = 442881091927615 := by
  have hL0 : (eps128Val (2259 - 1) + 1) / 2 = 22919023 := by decide +kernel
  have hL1 : (eps128Val 2259 + 1) / 2 = 23098779 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4428810919276144126211541) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 179756) (by decide +kernel) (by decide +kernel) seg_2259_0 ?_
  change runQuadMassHi28 256 524288 1 23098779 23098779 4428810919276144126211541 = 4428810919276144126211541
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2260_0 : evalQuadMassHi28Seg 256 23098779 181166 = 4419727925951766506952817 := by decide +kernel
private theorem bin_2260_ok : certInv128FromL 2260 ((eps128Val (2260 - 1) + 1) / 2) ((eps128Val 2260 + 1) / 2) = 441972792595177 := by
  have hL0 : (eps128Val (2260 - 1) + 1) / 2 = 23098779 := by decide +kernel
  have hL1 : (eps128Val 2260 + 1) / 2 = 23279945 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4419727925951766506952817) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 181166) (by decide +kernel) (by decide +kernel) seg_2260_0 ?_
  change runQuadMassHi28 256 524288 1 23279945 23279945 4419727925951766506952817 = 4419727925951766506952817
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2261_0 : evalQuadMassHi28Seg 256 23279945 182587 = 4434772937765473467790684 := by decide +kernel
private theorem bin_2261_ok : certInv128FromL 2261 ((eps128Val (2261 - 1) + 1) / 2) ((eps128Val 2261 + 1) / 2) = 443477293776548 := by
  have hL0 : (eps128Val (2261 - 1) + 1) / 2 = 23279945 := by decide +kernel
  have hL1 : (eps128Val 2261 + 1) / 2 = 23462532 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4434772937765473467790684) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 182587) (by decide +kernel) (by decide +kernel) seg_2261_0 ?_
  change runQuadMassHi28 256 524288 1 23462532 23462532 4434772937765473467790684 = 4434772937765473467790684
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2262_0 : evalQuadMassHi28Seg 256 23462532 184019 = 4416780750389598331096446 := by decide +kernel
private theorem bin_2262_ok : certInv128FromL 2262 ((eps128Val (2262 - 1) + 1) / 2) ((eps128Val 2262 + 1) / 2) = 441678075038960 := by
  have hL0 : (eps128Val (2262 - 1) + 1) / 2 = 23462532 := by decide +kernel
  have hL1 : (eps128Val 2262 + 1) / 2 = 23646551 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4416780750389598331096446) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 184019) (by decide +kernel) (by decide +kernel) seg_2262_0 ?_
  change runQuadMassHi28 256 524288 1 23646551 23646551 4416780750389598331096446 = 4416780750389598331096446
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2263_0 : evalQuadMassHi28Seg 256 23646551 185462 = 4406267545228178367660013 := by decide +kernel
private theorem bin_2263_ok : certInv128FromL 2263 ((eps128Val (2263 - 1) + 1) / 2) ((eps128Val 2263 + 1) / 2) = 440626754522818 := by
  have hL0 : (eps128Val (2263 - 1) + 1) / 2 = 23646551 := by decide +kernel
  have hL1 : (eps128Val 2263 + 1) / 2 = 23832013 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4406267545228178367660013) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 185462) (by decide +kernel) (by decide +kernel) seg_2263_0 ?_
  change runQuadMassHi28 256 524288 1 23832013 23832013 4406267545228178367660013 = 4406267545228178367660013
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2264_0 : evalQuadMassHi28Seg 256 23832013 186917 = 4413958025387932832256458 := by decide +kernel
private theorem bin_2264_ok : certInv128FromL 2264 ((eps128Val (2264 - 1) + 1) / 2) ((eps128Val 2264 + 1) / 2) = 441395802538794 := by
  have hL0 : (eps128Val (2264 - 1) + 1) / 2 = 23832013 := by decide +kernel
  have hL1 : (eps128Val 2264 + 1) / 2 = 24018930 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4413958025387932832256458) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 186917) (by decide +kernel) (by decide +kernel) seg_2264_0 ?_
  change runQuadMassHi28 256 524288 1 24018930 24018930 4413958025387932832256458 = 4413958025387932832256458
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2265_0 : evalQuadMassHi28Seg 256 24018930 188383 = 4405465840103227466718920 := by decide +kernel
private theorem bin_2265_ok : certInv128FromL 2265 ((eps128Val (2265 - 1) + 1) / 2) ((eps128Val 2265 + 1) / 2) = 440546584010323 := by
  have hL0 : (eps128Val (2265 - 1) + 1) / 2 = 24018930 := by decide +kernel
  have hL1 : (eps128Val 2265 + 1) / 2 = 24207313 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4405465840103227466718920) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 188383) (by decide +kernel) (by decide +kernel) seg_2265_0 ?_
  change runQuadMassHi28 256 524288 1 24207313 24207313 4405465840103227466718920 = 4405465840103227466718920
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2266_0 : evalQuadMassHi28Seg 256 24207313 189860 = 4393879710262191253142296 := by decide +kernel
private theorem bin_2266_ok : certInv128FromL 2266 ((eps128Val (2266 - 1) + 1) / 2) ((eps128Val 2266 + 1) / 2) = 439387971026220 := by
  have hL0 : (eps128Val (2266 - 1) + 1) / 2 = 24207313 := by decide +kernel
  have hL1 : (eps128Val 2266 + 1) / 2 = 24397173 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4393879710262191253142296) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 189860) (by decide +kernel) (by decide +kernel) seg_2266_0 ?_
  change runQuadMassHi28 256 524288 1 24397173 24397173 4393879710262191253142296 = 4393879710262191253142296
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2267_0 : evalQuadMassHi28Seg 256 24397173 191349 = 4414009146464109710428209 := by decide +kernel
private theorem bin_2267_ok : certInv128FromL 2267 ((eps128Val (2267 - 1) + 1) / 2) ((eps128Val 2267 + 1) / 2) = 441400914646411 := by
  have hL0 : (eps128Val (2267 - 1) + 1) / 2 = 24397173 := by decide +kernel
  have hL1 : (eps128Val 2267 + 1) / 2 = 24588522 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4414009146464109710428209) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 191349) (by decide +kernel) (by decide +kernel) seg_2267_0 ?_
  change runQuadMassHi28 256 524288 1 24588522 24588522 4414009146464109710428209 = 4414009146464109710428209
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2268_0 : evalQuadMassHi28Seg 256 24588522 192850 = 4434921904121157905162859 := by decide +kernel
private theorem bin_2268_ok : certInv128FromL 2268 ((eps128Val (2268 - 1) + 1) / 2) ((eps128Val 2268 + 1) / 2) = 443492190412116 := by
  have hL0 : (eps128Val (2268 - 1) + 1) / 2 = 24588522 := by decide +kernel
  have hL1 : (eps128Val 2268 + 1) / 2 = 24781372 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4434921904121157905162859) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 192850) (by decide +kernel) (by decide +kernel) seg_2268_0 ?_
  change runQuadMassHi28 256 524288 1 24781372 24781372 4434921904121157905162859 = 4434921904121157905162859
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2269_0 : evalQuadMassHi28Seg 256 24781372 194363 = 4416104968271075308626031 := by decide +kernel
private theorem bin_2269_ok : certInv128FromL 2269 ((eps128Val (2269 - 1) + 1) / 2) ((eps128Val 2269 + 1) / 2) = 441610496827108 := by
  have hL0 : (eps128Val (2269 - 1) + 1) / 2 = 24781372 := by decide +kernel
  have hL1 : (eps128Val 2269 + 1) / 2 = 24975735 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4416104968271075308626031) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 194363) (by decide +kernel) (by decide +kernel) seg_2269_0 ?_
  change runQuadMassHi28 256 524288 1 24975735 24975735 4416104968271075308626031 = 4416104968271075308626031
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2270_0 : evalQuadMassHi28Seg 256 24975735 195887 = 4409398283786210507389695 := by decide +kernel
private theorem bin_2270_ok : certInv128FromL 2270 ((eps128Val (2270 - 1) + 1) / 2) ((eps128Val 2270 + 1) / 2) = 440939828378622 := by
  have hL0 : (eps128Val (2270 - 1) + 1) / 2 = 24975735 := by decide +kernel
  have hL1 : (eps128Val 2270 + 1) / 2 = 25171622 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4409398283786210507389695) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 195887) (by decide +kernel) (by decide +kernel) seg_2270_0 ?_
  change runQuadMassHi28 256 524288 1 25171622 25171622 4409398283786210507389695 = 4409398283786210507389695
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2271_0 : evalQuadMassHi28Seg 256 25171622 197424 = 4399827473633794043128751 := by decide +kernel
private theorem bin_2271_ok : certInv128FromL 2271 ((eps128Val (2271 - 1) + 1) / 2) ((eps128Val 2271 + 1) / 2) = 439982747363380 := by
  have hL0 : (eps128Val (2271 - 1) + 1) / 2 = 25171622 := by decide +kernel
  have hL1 : (eps128Val 2271 + 1) / 2 = 25369046 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4399827473633794043128751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 197424) (by decide +kernel) (by decide +kernel) seg_2271_0 ?_
  change runQuadMassHi28 256 524288 1 25369046 25369046 4399827473633794043128751 = 4399827473633794043128751
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2272_0 : evalQuadMassHi28Seg 256 25369046 198972 = 4399990583668685888829177 := by decide +kernel
private theorem bin_2272_ok : certInv128FromL 2272 ((eps128Val (2272 - 1) + 1) / 2) ((eps128Val 2272 + 1) / 2) = 439999058366869 := by
  have hL0 : (eps128Val (2272 - 1) + 1) / 2 = 25369046 := by decide +kernel
  have hL1 : (eps128Val 2272 + 1) / 2 = 25568018 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4399990583668685888829177) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 198972) (by decide +kernel) (by decide +kernel) seg_2272_0 ?_
  change runQuadMassHi28 256 524288 1 25568018 25568018 4399990583668685888829177 = 4399990583668685888829177
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2273_0 : evalQuadMassHi28Seg 256 25568018 200532 = 4401920104527802610817677 := by decide +kernel
private theorem bin_2273_ok : certInv128FromL 2273 ((eps128Val (2273 - 1) + 1) / 2) ((eps128Val 2273 + 1) / 2) = 440192010452781 := by
  have hL0 : (eps128Val (2273 - 1) + 1) / 2 = 25568018 := by decide +kernel
  have hL1 : (eps128Val 2273 + 1) / 2 = 25768550 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4401920104527802610817677) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 200532) (by decide +kernel) (by decide +kernel) seg_2273_0 ?_
  change runQuadMassHi28 256 524288 1 25768550 25768550 4401920104527802610817677 = 4401920104527802610817677
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2274_0 : evalQuadMassHi28Seg 256 25768550 202105 = 4407886064635615875223824 := by decide +kernel
private theorem bin_2274_ok : certInv128FromL 2274 ((eps128Val (2274 - 1) + 1) / 2) ((eps128Val 2274 + 1) / 2) = 440788606463562 := by
  have hL0 : (eps128Val (2274 - 1) + 1) / 2 = 25768550 := by decide +kernel
  have hL1 : (eps128Val 2274 + 1) / 2 = 25970655 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4407886064635615875223824) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 202105) (by decide +kernel) (by decide +kernel) seg_2274_0 ?_
  change runQuadMassHi28 256 524288 1 25970655 25970655 4407886064635615875223824 = 4407886064635615875223824
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2275_0 : evalQuadMassHi28Seg 256 25970655 203691 = 4386266016852826564319317 := by decide +kernel
private theorem bin_2275_ok : certInv128FromL 2275 ((eps128Val (2275 - 1) + 1) / 2) ((eps128Val 2275 + 1) / 2) = 438626601685283 := by
  have hL0 : (eps128Val (2275 - 1) + 1) / 2 = 25970655 := by decide +kernel
  have hL1 : (eps128Val 2275 + 1) / 2 = 26174346 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4386266016852826564319317) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 203691) (by decide +kernel) (by decide +kernel) seg_2275_0 ?_
  change runQuadMassHi28 256 524288 1 26174346 26174346 4386266016852826564319317 = 4386266016852826564319317
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2276_0 : evalQuadMassHi28Seg 256 26174346 205288 = 4390379998191117138595143 := by decide +kernel
private theorem bin_2276_ok : certInv128FromL 2276 ((eps128Val (2276 - 1) + 1) / 2) ((eps128Val 2276 + 1) / 2) = 439037999819112 := by
  have hL0 : (eps128Val (2276 - 1) + 1) / 2 = 26174346 := by decide +kernel
  have hL1 : (eps128Val 2276 + 1) / 2 = 26379634 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4390379998191117138595143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 205288) (by decide +kernel) (by decide +kernel) seg_2276_0 ?_
  change runQuadMassHi28 256 524288 1 26379634 26379634 4390379998191117138595143 = 4390379998191117138595143
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2277_0 : evalQuadMassHi28Seg 256 26379634 206898 = 4405097371663041029653652 := by decide +kernel
private theorem bin_2277_ok : certInv128FromL 2277 ((eps128Val (2277 - 1) + 1) / 2) ((eps128Val 2277 + 1) / 2) = 440509737166305 := by
  have hL0 : (eps128Val (2277 - 1) + 1) / 2 = 26379634 := by decide +kernel
  have hL1 : (eps128Val 2277 + 1) / 2 = 26586532 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4405097371663041029653652) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 206898) (by decide +kernel) (by decide +kernel) seg_2277_0 ?_
  change runQuadMassHi28 256 524288 1 26586532 26586532 4405097371663041029653652 = 4405097371663041029653652
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2278_0 : evalQuadMassHi28Seg 256 26586532 208520 = 4369546963877050616693247 := by decide +kernel
private theorem bin_2278_ok : certInv128FromL 2278 ((eps128Val (2278 - 1) + 1) / 2) ((eps128Val 2278 + 1) / 2) = 436954696387706 := by
  have hL0 : (eps128Val (2278 - 1) + 1) / 2 = 26586532 := by decide +kernel
  have hL1 : (eps128Val 2278 + 1) / 2 = 26795052 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4369546963877050616693247) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 208520) (by decide +kernel) (by decide +kernel) seg_2278_0 ?_
  change runQuadMassHi28 256 524288 1 26795052 26795052 4369546963877050616693247 = 4369546963877050616693247
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2279_0 : evalQuadMassHi28Seg 256 26795052 210157 = 4392930622283919926208398 := by decide +kernel
private theorem bin_2279_ok : certInv128FromL 2279 ((eps128Val (2279 - 1) + 1) / 2) ((eps128Val 2279 + 1) / 2) = 439293062228392 := by
  have hL0 : (eps128Val (2279 - 1) + 1) / 2 = 26795052 := by decide +kernel
  have hL1 : (eps128Val 2279 + 1) / 2 = 27005209 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4392930622283919926208398) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 210157) (by decide +kernel) (by decide +kernel) seg_2279_0 ?_
  change runQuadMassHi28 256 524288 1 27005209 27005209 4392930622283919926208398 = 4392930622283919926208398
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2280_0 : evalQuadMassHi28Seg 256 27005209 211804 = 4368355636352275274352605 := by decide +kernel
private theorem bin_2280_ok : certInv128FromL 2280 ((eps128Val (2280 - 1) + 1) / 2) ((eps128Val 2280 + 1) / 2) = 436835563635228 := by
  have hL0 : (eps128Val (2280 - 1) + 1) / 2 = 27005209 := by decide +kernel
  have hL1 : (eps128Val 2280 + 1) / 2 = 27217013 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4368355636352275274352605) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 211804) (by decide +kernel) (by decide +kernel) seg_2280_0 ?_
  change runQuadMassHi28 256 524288 1 27217013 27217013 4368355636352275274352605 = 4368355636352275274352605
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2281_0 : evalQuadMassHi28Seg 256 27217013 213466 = 4382308718848632323134647 := by decide +kernel
private theorem bin_2281_ok : certInv128FromL 2281 ((eps128Val (2281 - 1) + 1) / 2) ((eps128Val 2281 + 1) / 2) = 438230871884864 := by
  have hL0 : (eps128Val (2281 - 1) + 1) / 2 = 27217013 := by decide +kernel
  have hL1 : (eps128Val 2281 + 1) / 2 = 27430479 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4382308718848632323134647) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 213466) (by decide +kernel) (by decide +kernel) seg_2281_0 ?_
  change runQuadMassHi28 256 524288 1 27430479 27430479 4382308718848632323134647 = 4382308718848632323134647
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2282_0 : evalQuadMassHi28Seg 256 27430479 215140 = 4382688028238814171111112 := by decide +kernel
private theorem bin_2282_ok : certInv128FromL 2282 ((eps128Val (2282 - 1) + 1) / 2) ((eps128Val 2282 + 1) / 2) = 438268802823882 := by
  have hL0 : (eps128Val (2282 - 1) + 1) / 2 = 27430479 := by decide +kernel
  have hL1 : (eps128Val 2282 + 1) / 2 = 27645619 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4382688028238814171111112) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 215140) (by decide +kernel) (by decide +kernel) seg_2282_0 ?_
  change runQuadMassHi28 256 524288 1 27645619 27645619 4382688028238814171111112 = 4382688028238814171111112
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_05 : SwNatBst Int := (NI 2269 441610496827108 (NI 2262 441678075038960 (NI 2258 442212549753515 (NI 2256 443049986446967 (NI 2255 445403950165764 EI EI) (NI 2257 445981537387365 EI EI)) (NI 2260 441972792595177 (NI 2259 442881091927615 EI EI) (NI 2261 443477293776548 EI EI))) (NI 2266 439387971026220 (NI 2264 441395802538794 (NI 2263 440626754522818 EI EI) (NI 2265 440546584010323 EI EI)) (NI 2268 443492190412116 (NI 2267 441400914646411 EI EI) EI))) (NI 2276 439037999819112 (NI 2273 440192010452781 (NI 2271 439982747363380 (NI 2270 440939828378622 EI EI) (NI 2272 439999058366869 EI EI)) (NI 2275 438626601685283 (NI 2274 440788606463562 EI EI) EI)) (NI 2280 436835563635228 (NI 2278 436954696387706 (NI 2277 440509737166305 EI EI) (NI 2279 439293062228392 EI EI)) (NI 2282 438268802823882 (NI 2281 438230871884864 EI EI) EI))))
theorem inv128Tree_05_range : inv128Tree_05.checkRange 2255 28 = true := by decide +kernel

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

theorem inv128Tree_05_ok {k : Nat} {v : Int} (h : inv128Tree_05.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2269_ok (node_ok bin_2262_ok (node_ok bin_2258_ok (node_ok bin_2256_ok (node_ok bin_2255_ok empty_ok empty_ok) (node_ok bin_2257_ok empty_ok empty_ok)) (node_ok bin_2260_ok (node_ok bin_2259_ok empty_ok empty_ok) (node_ok bin_2261_ok empty_ok empty_ok))) (node_ok bin_2266_ok (node_ok bin_2264_ok (node_ok bin_2263_ok empty_ok empty_ok) (node_ok bin_2265_ok empty_ok empty_ok)) (node_ok bin_2268_ok (node_ok bin_2267_ok empty_ok empty_ok) empty_ok))) (node_ok bin_2276_ok (node_ok bin_2273_ok (node_ok bin_2271_ok (node_ok bin_2270_ok empty_ok empty_ok) (node_ok bin_2272_ok empty_ok empty_ok)) (node_ok bin_2275_ok (node_ok bin_2274_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2280_ok (node_ok bin_2278_ok (node_ok bin_2277_ok empty_ok empty_ok) (node_ok bin_2279_ok empty_ok empty_ok)) (node_ok bin_2282_ok (node_ok bin_2281_ok empty_ok empty_ok) empty_ok)))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
