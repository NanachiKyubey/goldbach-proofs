import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2283_0 : evalQuadMassHi28Seg 256 27645619 216827 = 4382618305187183147688461 := by decide +kernel
private theorem bin_2283_ok : certInv128FromL 2283 ((eps128Val (2283 - 1) + 1) / 2) ((eps128Val 2283 + 1) / 2) = 438261830518719 := by
  have hL0 : (eps128Val (2283 - 1) + 1) / 2 = 27645619 := by decide +kernel
  have hL1 : (eps128Val 2283 + 1) / 2 = 27862446 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4382618305187183147688461) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 216827) (by decide +kernel) (by decide +kernel) seg_2283_0 ?_
  change runQuadMassHi28 256 524288 1 27862446 27862446 4382618305187183147688461 = 4382618305187183147688461
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2284_0 : evalQuadMassHi28Seg 256 27862446 218528 = 4396414206077993587114096 := by decide +kernel
private theorem bin_2284_ok : certInv128FromL 2284 ((eps128Val (2284 - 1) + 1) / 2) ((eps128Val 2284 + 1) / 2) = 439641420607800 := by
  have hL0 : (eps128Val (2284 - 1) + 1) / 2 = 27862446 := by decide +kernel
  have hL1 : (eps128Val 2284 + 1) / 2 = 28080974 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4396414206077993587114096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 218528) (by decide +kernel) (by decide +kernel) seg_2284_0 ?_
  change runQuadMassHi28 256 524288 1 28080974 28080974 4396414206077993587114096 = 4396414206077993587114096
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2285_0 : evalQuadMassHi28Seg 256 28080974 220242 = 4367177857994567379666019 := by decide +kernel
private theorem bin_2285_ok : certInv128FromL 2285 ((eps128Val (2285 - 1) + 1) / 2) ((eps128Val 2285 + 1) / 2) = 436717785799457 := by
  have hL0 : (eps128Val (2285 - 1) + 1) / 2 = 28080974 := by decide +kernel
  have hL1 : (eps128Val 2285 + 1) / 2 = 28301216 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4367177857994567379666019) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 220242) (by decide +kernel) (by decide +kernel) seg_2285_0 ?_
  change runQuadMassHi28 256 524288 1 28301216 28301216 4367177857994567379666019 = 4367177857994567379666019
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2286_0 : evalQuadMassHi28Seg 256 28301216 221969 = 4386226150657001952414877 := by decide +kernel
private theorem bin_2286_ok : certInv128FromL 2286 ((eps128Val (2286 - 1) + 1) / 2) ((eps128Val 2286 + 1) / 2) = 438622615065701 := by
  have hL0 : (eps128Val (2286 - 1) + 1) / 2 = 28301216 := by decide +kernel
  have hL1 : (eps128Val 2286 + 1) / 2 = 28523185 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4386226150657001952414877) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 221969) (by decide +kernel) (by decide +kernel) seg_2286_0 ?_
  change runQuadMassHi28 256 524288 1 28523185 28523185 4386226150657001952414877 = 4386226150657001952414877
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2287_0 : evalQuadMassHi28Seg 256 28523185 223710 = 4382274502016541143467564 := by decide +kernel
private theorem bin_2287_ok : certInv128FromL 2287 ((eps128Val (2287 - 1) + 1) / 2) ((eps128Val 2287 + 1) / 2) = 438227450201655 := by
  have hL0 : (eps128Val (2287 - 1) + 1) / 2 = 28523185 := by decide +kernel
  have hL1 : (eps128Val 2287 + 1) / 2 = 28746895 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4382274502016541143467564) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 223710) (by decide +kernel) (by decide +kernel) seg_2287_0 ?_
  change runQuadMassHi28 256 524288 1 28746895 28746895 4382274502016541143467564 = 4382274502016541143467564
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2288_0 : evalQuadMassHi28Seg 256 28746895 225465 = 4361657457096215485166242 := by decide +kernel
private theorem bin_2288_ok : certInv128FromL 2288 ((eps128Val (2288 - 1) + 1) / 2) ((eps128Val 2288 + 1) / 2) = 436165745709622 := by
  have hL0 : (eps128Val (2288 - 1) + 1) / 2 = 28746895 := by decide +kernel
  have hL1 : (eps128Val 2288 + 1) / 2 = 28972360 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4361657457096215485166242) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 225465) (by decide +kernel) (by decide +kernel) seg_2288_0 ?_
  change runQuadMassHi28 256 524288 1 28972360 28972360 4361657457096215485166242 = 4361657457096215485166242
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2289_0 : evalQuadMassHi28Seg 256 28972360 227233 = 4370480122533160398961042 := by decide +kernel
private theorem bin_2289_ok : certInv128FromL 2289 ((eps128Val (2289 - 1) + 1) / 2) ((eps128Val 2289 + 1) / 2) = 437048012253317 := by
  have hL0 : (eps128Val (2289 - 1) + 1) / 2 = 28972360 := by decide +kernel
  have hL1 : (eps128Val 2289 + 1) / 2 = 29199593 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4370480122533160398961042) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 227233) (by decide +kernel) (by decide +kernel) seg_2289_0 ?_
  change runQuadMassHi28 256 524288 1 29199593 29199593 4370480122533160398961042 = 4370480122533160398961042
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2290_0 : evalQuadMassHi28Seg 256 29199593 229015 = 4379946556554901795012444 := by decide +kernel
private theorem bin_2290_ok : certInv128FromL 2290 ((eps128Val (2290 - 1) + 1) / 2) ((eps128Val 2290 + 1) / 2) = 437994655655491 := by
  have hL0 : (eps128Val (2290 - 1) + 1) / 2 = 29199593 := by decide +kernel
  have hL1 : (eps128Val 2290 + 1) / 2 = 29428608 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4379946556554901795012444) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 229015) (by decide +kernel) (by decide +kernel) seg_2290_0 ?_
  change runQuadMassHi28 256 524288 1 29428608 29428608 4379946556554901795012444 = 4379946556554901795012444
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2291_0 : evalQuadMassHi28Seg 256 29428608 230811 = 4345404835243209431099893 := by decide +kernel
private theorem bin_2291_ok : certInv128FromL 2291 ((eps128Val (2291 - 1) + 1) / 2) ((eps128Val 2291 + 1) / 2) = 434540483524321 := by
  have hL0 : (eps128Val (2291 - 1) + 1) / 2 = 29428608 := by decide +kernel
  have hL1 : (eps128Val 2291 + 1) / 2 = 29659419 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4345404835243209431099893) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 230811) (by decide +kernel) (by decide +kernel) seg_2291_0 ?_
  change runQuadMassHi28 256 524288 1 29659419 29659419 4345404835243209431099893 = 4345404835243209431099893
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2292_0 : evalQuadMassHi28Seg 256 29659419 232622 = 4363961496440986104376581 := by decide +kernel
private theorem bin_2292_ok : certInv128FromL 2292 ((eps128Val (2292 - 1) + 1) / 2) ((eps128Val 2292 + 1) / 2) = 436396149644099 := by
  have hL0 : (eps128Val (2292 - 1) + 1) / 2 = 29659419 := by decide +kernel
  have hL1 : (eps128Val 2292 + 1) / 2 = 29892041 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4363961496440986104376581) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 232622) (by decide +kernel) (by decide +kernel) seg_2292_0 ?_
  change runQuadMassHi28 256 524288 1 29892041 29892041 4363961496440986104376581 = 4363961496440986104376581
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2293_0 : evalQuadMassHi28Seg 256 29892041 234446 = 4362991640734939845856032 := by decide +kernel
private theorem bin_2293_ok : certInv128FromL 2293 ((eps128Val (2293 - 1) + 1) / 2) ((eps128Val 2293 + 1) / 2) = 436299164073494 := by
  have hL0 : (eps128Val (2293 - 1) + 1) / 2 = 29892041 := by decide +kernel
  have hL1 : (eps128Val 2293 + 1) / 2 = 30126487 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4362991640734939845856032) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 234446) (by decide +kernel) (by decide +kernel) seg_2293_0 ?_
  change runQuadMassHi28 256 524288 1 30126487 30126487 4362991640734939845856032 = 4362991640734939845856032
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2294_0 : evalQuadMassHi28Seg 256 30126487 236285 = 4359642094161212607746040 := by decide +kernel
private theorem bin_2294_ok : certInv128FromL 2294 ((eps128Val (2294 - 1) + 1) / 2) ((eps128Val 2294 + 1) / 2) = 435964209416122 := by
  have hL0 : (eps128Val (2294 - 1) + 1) / 2 = 30126487 := by decide +kernel
  have hL1 : (eps128Val 2294 + 1) / 2 = 30362772 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4359642094161212607746040) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 236285) (by decide +kernel) (by decide +kernel) seg_2294_0 ?_
  change runQuadMassHi28 256 524288 1 30362772 30362772 4359642094161212607746040 = 4359642094161212607746040
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2295_0 : evalQuadMassHi28Seg 256 30362772 238138 = 4360576823832396918080213 := by decide +kernel
private theorem bin_2295_ok : certInv128FromL 2295 ((eps128Val (2295 - 1) + 1) / 2) ((eps128Val 2295 + 1) / 2) = 436057682383240 := by
  have hL0 : (eps128Val (2295 - 1) + 1) / 2 = 30362772 := by decide +kernel
  have hL1 : (eps128Val 2295 + 1) / 2 = 30600910 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4360576823832396918080213) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 238138) (by decide +kernel) (by decide +kernel) seg_2295_0 ?_
  change runQuadMassHi28 256 524288 1 30600910 30600910 4360576823832396918080213 = 4360576823832396918080213
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2296_0 : evalQuadMassHi28Seg 256 30600910 240006 = 4342331276082996816990418 := by decide +kernel
private theorem bin_2296_ok : certInv128FromL 2296 ((eps128Val (2296 - 1) + 1) / 2) ((eps128Val 2296 + 1) / 2) = 434233127608300 := by
  have hL0 : (eps128Val (2296 - 1) + 1) / 2 = 30600910 := by decide +kernel
  have hL1 : (eps128Val 2296 + 1) / 2 = 30840916 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4342331276082996816990418) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 240006) (by decide +kernel) (by decide +kernel) seg_2296_0 ?_
  change runQuadMassHi28 256 524288 1 30840916 30840916 4342331276082996816990418 = 4342331276082996816990418
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2297_0 : evalQuadMassHi28Seg 256 30840916 241889 = 4361483739078786643339012 := by decide +kernel
private theorem bin_2297_ok : certInv128FromL 2297 ((eps128Val (2297 - 1) + 1) / 2) ((eps128Val 2297 + 1) / 2) = 436148373907879 := by
  have hL0 : (eps128Val (2297 - 1) + 1) / 2 = 30840916 := by decide +kernel
  have hL1 : (eps128Val 2297 + 1) / 2 = 31082805 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4361483739078786643339012) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 241889) (by decide +kernel) (by decide +kernel) seg_2297_0 ?_
  change runQuadMassHi28 256 524288 1 31082805 31082805 4361483739078786643339012 = 4361483739078786643339012
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2298_0 : evalQuadMassHi28Seg 256 31082805 243785 = 4335454974387472705169902 := by decide +kernel
private theorem bin_2298_ok : certInv128FromL 2298 ((eps128Val (2298 - 1) + 1) / 2) ((eps128Val 2298 + 1) / 2) = 433545497438748 := by
  have hL0 : (eps128Val (2298 - 1) + 1) / 2 = 31082805 := by decide +kernel
  have hL1 : (eps128Val 2298 + 1) / 2 = 31326590 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4335454974387472705169902) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 243785) (by decide +kernel) (by decide +kernel) seg_2298_0 ?_
  change runQuadMassHi28 256 524288 1 31326590 31326590 4335454974387472705169902 = 4335454974387472705169902
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2299_0 : evalQuadMassHi28Seg 256 31326590 245698 = 4353408601275694351119808 := by decide +kernel
private theorem bin_2299_ok : certInv128FromL 2299 ((eps128Val (2299 - 1) + 1) / 2) ((eps128Val 2299 + 1) / 2) = 435340860127570 := by
  have hL0 : (eps128Val (2299 - 1) + 1) / 2 = 31326590 := by decide +kernel
  have hL1 : (eps128Val 2299 + 1) / 2 = 31572288 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4353408601275694351119808) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 245698) (by decide +kernel) (by decide +kernel) seg_2299_0 ?_
  change runQuadMassHi28 256 524288 1 31572288 31572288 4353408601275694351119808 = 4353408601275694351119808
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2300_0 : evalQuadMassHi28Seg 256 31572288 247624 = 4358773057944511646662154 := by decide +kernel
private theorem bin_2300_ok : certInv128FromL 2300 ((eps128Val (2300 - 1) + 1) / 2) ((eps128Val 2300 + 1) / 2) = 435877305794452 := by
  have hL0 : (eps128Val (2300 - 1) + 1) / 2 = 31572288 := by decide +kernel
  have hL1 : (eps128Val 2300 + 1) / 2 = 31819912 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4358773057944511646662154) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 247624) (by decide +kernel) (by decide +kernel) seg_2300_0 ?_
  change runQuadMassHi28 256 524288 1 31819912 31819912 4358773057944511646662154 = 4358773057944511646662154
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2301_0 : evalQuadMassHi28Seg 256 31819912 249567 = 4361780963916673827610482 := by decide +kernel
private theorem bin_2301_ok : certInv128FromL 2301 ((eps128Val (2301 - 1) + 1) / 2) ((eps128Val 2301 + 1) / 2) = 436178096391668 := by
  have hL0 : (eps128Val (2301 - 1) + 1) / 2 = 31819912 := by decide +kernel
  have hL1 : (eps128Val 2301 + 1) / 2 = 32069479 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4361780963916673827610482) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 249567) (by decide +kernel) (by decide +kernel) seg_2301_0 ?_
  change runQuadMassHi28 256 524288 1 32069479 32069479 4361780963916673827610482 = 4361780963916673827610482
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2302_0 : evalQuadMassHi28Seg 256 32069479 251524 = 4328502134748407669446690 := by decide +kernel
private theorem bin_2302_ok : certInv128FromL 2302 ((eps128Val (2302 - 1) + 1) / 2) ((eps128Val 2302 + 1) / 2) = 432850213474841 := by
  have hL0 : (eps128Val (2302 - 1) + 1) / 2 = 32069479 := by decide +kernel
  have hL1 : (eps128Val 2302 + 1) / 2 = 32321003 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4328502134748407669446690) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 251524) (by decide +kernel) (by decide +kernel) seg_2302_0 ?_
  change runQuadMassHi28 256 524288 1 32321003 32321003 4328502134748407669446690 = 4328502134748407669446690
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2303_0 : evalQuadMassHi28Seg 256 32321003 253497 = 4330075478355119100722410 := by decide +kernel
private theorem bin_2303_ok : certInv128FromL 2303 ((eps128Val (2303 - 1) + 1) / 2) ((eps128Val 2303 + 1) / 2) = 433007547835512 := by
  have hL0 : (eps128Val (2303 - 1) + 1) / 2 = 32321003 := by decide +kernel
  have hL1 : (eps128Val 2303 + 1) / 2 = 32574500 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4330075478355119100722410) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 253497) (by decide +kernel) (by decide +kernel) seg_2303_0 ?_
  change runQuadMassHi28 256 524288 1 32574500 32574500 4330075478355119100722410 = 4330075478355119100722410
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2304_0 : evalQuadMassHi28Seg 256 32574500 255485 = 4341037870318201273965193 := by decide +kernel
private theorem bin_2304_ok : certInv128FromL 2304 ((eps128Val (2304 - 1) + 1) / 2) ((eps128Val 2304 + 1) / 2) = 434103787031821 := by
  have hL0 : (eps128Val (2304 - 1) + 1) / 2 = 32574500 := by decide +kernel
  have hL1 : (eps128Val 2304 + 1) / 2 = 32829985 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4341037870318201273965193) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 255485) (by decide +kernel) (by decide +kernel) seg_2304_0 ?_
  change runQuadMassHi28 256 524288 1 32829985 32829985 4341037870318201273965193 = 4341037870318201273965193
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2305_0 : evalQuadMassHi28Seg 256 32829985 257488 = 4354685894753224630055520 := by decide +kernel
private theorem bin_2305_ok : certInv128FromL 2305 ((eps128Val (2305 - 1) + 1) / 2) ((eps128Val 2305 + 1) / 2) = 435468589475323 := by
  have hL0 : (eps128Val (2305 - 1) + 1) / 2 = 32829985 := by decide +kernel
  have hL1 : (eps128Val 2305 + 1) / 2 = 33087473 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4354685894753224630055520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 257488) (by decide +kernel) (by decide +kernel) seg_2305_0 ?_
  change runQuadMassHi28 256 524288 1 33087473 33087473 4354685894753224630055520 = 4354685894753224630055520
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_06 : SwNatBst Int := (NI 2294 435964209416122 (NI 2288 436165745709622 (NI 2285 436717785799457 (NI 2284 439641420607800 (NI 2283 438261830518719 EI EI) EI) (NI 2287 438227450201655 (NI 2286 438622615065701 EI EI) EI)) (NI 2291 434540483524321 (NI 2290 437994655655491 (NI 2289 437048012253317 EI EI) EI) (NI 2293 436299164073494 (NI 2292 436396149644099 EI EI) EI))) (NI 2300 435877305794452 (NI 2297 436148373907879 (NI 2296 434233127608300 (NI 2295 436057682383240 EI EI) EI) (NI 2299 435340860127570 (NI 2298 433545497438748 EI EI) EI)) (NI 2303 433007547835512 (NI 2302 432850213474841 (NI 2301 436178096391668 EI EI) EI) (NI 2305 435468589475323 (NI 2304 434103787031821 EI EI) EI))))
theorem inv128Tree_06_range : inv128Tree_06.checkRange 2283 23 = true := by decide +kernel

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

theorem inv128Tree_06_ok {k : Nat} {v : Int} (h : inv128Tree_06.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2294_ok (node_ok bin_2288_ok (node_ok bin_2285_ok (node_ok bin_2284_ok (node_ok bin_2283_ok empty_ok empty_ok) empty_ok) (node_ok bin_2287_ok (node_ok bin_2286_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2291_ok (node_ok bin_2290_ok (node_ok bin_2289_ok empty_ok empty_ok) empty_ok) (node_ok bin_2293_ok (node_ok bin_2292_ok empty_ok empty_ok) empty_ok))) (node_ok bin_2300_ok (node_ok bin_2297_ok (node_ok bin_2296_ok (node_ok bin_2295_ok empty_ok empty_ok) empty_ok) (node_ok bin_2299_ok (node_ok bin_2298_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2303_ok (node_ok bin_2302_ok (node_ok bin_2301_ok empty_ok empty_ok) empty_ok) (node_ok bin_2305_ok (node_ok bin_2304_ok empty_ok empty_ok) empty_ok)))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
