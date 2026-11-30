import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2080_0 : evalQuadMassHi28Seg 64 5660599 44397 = 4784630799053007385225373 := by decide +kernel
private theorem bin_2080_ok : certInv128FromL 2080 ((eps128Val (2080 - 1) + 1) / 2) ((eps128Val 2080 + 1) / 2) = 478463079905301 := by
  have hL0 : (eps128Val (2080 - 1) + 1) / 2 = 5660599 := by decide +kernel
  have hL1 : (eps128Val 2080 + 1) / 2 = 5704996 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4784630799053007385225373) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 44397) (by decide +kernel) (by decide +kernel) seg_2080_0 ?_
  change runQuadMassHi28 64 262144 1 5704996 5704996 4784630799053007385225373 = 4784630799053007385225373
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2081_0 : evalQuadMassHi28Seg 64 5704996 44745 = 4809386911972110439590354 := by decide +kernel
private theorem bin_2081_ok : certInv128FromL 2081 ((eps128Val (2081 - 1) + 1) / 2) ((eps128Val 2081 + 1) / 2) = 480938691197212 := by
  have hL0 : (eps128Val (2081 - 1) + 1) / 2 = 5704996 := by decide +kernel
  have hL1 : (eps128Val 2081 + 1) / 2 = 5749741 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4809386911972110439590354) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 44745) (by decide +kernel) (by decide +kernel) seg_2081_0 ?_
  change runQuadMassHi28 64 262144 1 5749741 5749741 4809386911972110439590354 = 4809386911972110439590354
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2082_0 : evalQuadMassHi28Seg 64 5749741 45095 = 4829135638722498199425967 := by decide +kernel
private theorem bin_2082_ok : certInv128FromL 2082 ((eps128Val (2082 - 1) + 1) / 2) ((eps128Val 2082 + 1) / 2) = 482913563872250 := by
  have hL0 : (eps128Val (2082 - 1) + 1) / 2 = 5749741 := by decide +kernel
  have hL1 : (eps128Val 2082 + 1) / 2 = 5794836 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4829135638722498199425967) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 45095) (by decide +kernel) (by decide +kernel) seg_2082_0 ?_
  change runQuadMassHi28 64 262144 1 5794836 5794836 4829135638722498199425967 = 4829135638722498199425967
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2083_0 : evalQuadMassHi28Seg 64 5794836 45450 = 4801198081384082041899585 := by decide +kernel
private theorem bin_2083_ok : certInv128FromL 2083 ((eps128Val (2083 - 1) + 1) / 2) ((eps128Val 2083 + 1) / 2) = 480119808138409 := by
  have hL0 : (eps128Val (2083 - 1) + 1) / 2 = 5794836 := by decide +kernel
  have hL1 : (eps128Val 2083 + 1) / 2 = 5840286 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4801198081384082041899585) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 45450) (by decide +kernel) (by decide +kernel) seg_2083_0 ?_
  change runQuadMassHi28 64 262144 1 5840286 5840286 4801198081384082041899585 = 4801198081384082041899585
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2084_0 : evalQuadMassHi28Seg 64 5840286 45806 = 4802131690295373596341466 := by decide +kernel
private theorem bin_2084_ok : certInv128FromL 2084 ((eps128Val (2084 - 1) + 1) / 2) ((eps128Val 2084 + 1) / 2) = 480213169029538 := by
  have hL0 : (eps128Val (2084 - 1) + 1) / 2 = 5840286 := by decide +kernel
  have hL1 : (eps128Val 2084 + 1) / 2 = 5886092 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4802131690295373596341466) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 45806) (by decide +kernel) (by decide +kernel) seg_2084_0 ?_
  change runQuadMassHi28 64 262144 1 5886092 5886092 4802131690295373596341466 = 4802131690295373596341466
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2085_0 : evalQuadMassHi28Seg 64 5886092 46165 = 4805302428638481605884199 := by decide +kernel
private theorem bin_2085_ok : certInv128FromL 2085 ((eps128Val (2085 - 1) + 1) / 2) ((eps128Val 2085 + 1) / 2) = 480530242863849 := by
  have hL0 : (eps128Val (2085 - 1) + 1) / 2 = 5886092 := by decide +kernel
  have hL1 : (eps128Val 2085 + 1) / 2 = 5932257 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4805302428638481605884199) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 46165) (by decide +kernel) (by decide +kernel) seg_2085_0 ?_
  change runQuadMassHi28 64 262144 1 5932257 5932257 4805302428638481605884199 = 4805302428638481605884199
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2086_0 : evalQuadMassHi28Seg 64 5932257 46527 = 4824060283601877919292363 := by decide +kernel
private theorem bin_2086_ok : certInv128FromL 2086 ((eps128Val (2086 - 1) + 1) / 2) ((eps128Val 2086 + 1) / 2) = 482406028360188 := by
  have hL0 : (eps128Val (2086 - 1) + 1) / 2 = 5932257 := by decide +kernel
  have hL1 : (eps128Val 2086 + 1) / 2 = 5978784 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4824060283601877919292363) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 46527) (by decide +kernel) (by decide +kernel) seg_2086_0 ?_
  change runQuadMassHi28 64 262144 1 5978784 5978784 4824060283601877919292363 = 4824060283601877919292363
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2087_0 : evalQuadMassHi28Seg 64 5978784 46893 = 4769913533826148842250827 := by decide +kernel
private theorem bin_2087_ok : certInv128FromL 2087 ((eps128Val (2087 - 1) + 1) / 2) ((eps128Val 2087 + 1) / 2) = 476991353382615 := by
  have hL0 : (eps128Val (2087 - 1) + 1) / 2 = 5978784 := by decide +kernel
  have hL1 : (eps128Val 2087 + 1) / 2 = 6025677 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4769913533826148842250827) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 46893) (by decide +kernel) (by decide +kernel) seg_2087_0 ?_
  change runQuadMassHi28 64 262144 1 6025677 6025677 4769913533826148842250827 = 4769913533826148842250827
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2088_0 : evalQuadMassHi28Seg 64 6025677 47260 = 4798031368721208888039943 := by decide +kernel
private theorem bin_2088_ok : certInv128FromL 2088 ((eps128Val (2088 - 1) + 1) / 2) ((eps128Val 2088 + 1) / 2) = 479803136872121 := by
  have hL0 : (eps128Val (2088 - 1) + 1) / 2 = 6025677 := by decide +kernel
  have hL1 : (eps128Val 2088 + 1) / 2 = 6072937 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4798031368721208888039943) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 47260) (by decide +kernel) (by decide +kernel) seg_2088_0 ?_
  change runQuadMassHi28 64 262144 1 6072937 6072937 4798031368721208888039943 = 4798031368721208888039943
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2089_0 : evalQuadMassHi28Seg 64 6072937 47630 = 4774618885015751216035828 := by decide +kernel
private theorem bin_2089_ok : certInv128FromL 2089 ((eps128Val (2089 - 1) + 1) / 2) ((eps128Val 2089 + 1) / 2) = 477461888501576 := by
  have hL0 : (eps128Val (2089 - 1) + 1) / 2 = 6072937 := by decide +kernel
  have hL1 : (eps128Val 2089 + 1) / 2 = 6120567 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4774618885015751216035828) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 47630) (by decide +kernel) (by decide +kernel) seg_2089_0 ?_
  change runQuadMassHi28 64 262144 1 6120567 6120567 4774618885015751216035828 = 4774618885015751216035828
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2090_0 : evalQuadMassHi28Seg 64 6120567 48004 = 4795298535047249440403800 := by decide +kernel
private theorem bin_2090_ok : certInv128FromL 2090 ((eps128Val (2090 - 1) + 1) / 2) ((eps128Val 2090 + 1) / 2) = 479529853504725 := by
  have hL0 : (eps128Val (2090 - 1) + 1) / 2 = 6120567 := by decide +kernel
  have hL1 : (eps128Val 2090 + 1) / 2 = 6168571 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4795298535047249440403800) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 48004) (by decide +kernel) (by decide +kernel) seg_2090_0 ?_
  change runQuadMassHi28 64 262144 1 6168571 6168571 4795298535047249440403800 = 4795298535047249440403800
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2091_0 : evalQuadMassHi28Seg 64 6168571 48381 = 4821004591157886940715571 := by decide +kernel
private theorem bin_2091_ok : certInv128FromL 2091 ((eps128Val (2091 - 1) + 1) / 2) ((eps128Val 2091 + 1) / 2) = 482100459115789 := by
  have hL0 : (eps128Val (2091 - 1) + 1) / 2 = 6168571 := by decide +kernel
  have hL1 : (eps128Val 2091 + 1) / 2 = 6216952 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4821004591157886940715571) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 48381) (by decide +kernel) (by decide +kernel) seg_2091_0 ?_
  change runQuadMassHi28 64 262144 1 6216952 6216952 4821004591157886940715571 = 4821004591157886940715571
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2092_0 : evalQuadMassHi28Seg 64 6216952 48760 = 4773801110658324909582446 := by decide +kernel
private theorem bin_2092_ok : certInv128FromL 2092 ((eps128Val (2092 - 1) + 1) / 2) ((eps128Val 2092 + 1) / 2) = 477380111065833 := by
  have hL0 : (eps128Val (2092 - 1) + 1) / 2 = 6216952 := by decide +kernel
  have hL1 : (eps128Val 2092 + 1) / 2 = 6265712 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4773801110658324909582446) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 48760) (by decide +kernel) (by decide +kernel) seg_2092_0 ?_
  change runQuadMassHi28 64 262144 1 6265712 6265712 4773801110658324909582446 = 4773801110658324909582446
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2093_0 : evalQuadMassHi28Seg 64 6265712 49143 = 4759622880953997772355000 := by decide +kernel
private theorem bin_2093_ok : certInv128FromL 2093 ((eps128Val (2093 - 1) + 1) / 2) ((eps128Val 2093 + 1) / 2) = 475962288095400 := by
  have hL0 : (eps128Val (2093 - 1) + 1) / 2 = 6265712 := by decide +kernel
  have hL1 : (eps128Val 2093 + 1) / 2 = 6314855 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4759622880953997772355000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 49143) (by decide +kernel) (by decide +kernel) seg_2093_0 ?_
  change runQuadMassHi28 64 262144 1 6314855 6314855 4759622880953997772355000 = 4759622880953997772355000
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2094_0 : evalQuadMassHi28Seg 64 6314855 49528 = 4794399584631656212262944 := by decide +kernel
private theorem bin_2094_ok : certInv128FromL 2094 ((eps128Val (2094 - 1) + 1) / 2) ((eps128Val 2094 + 1) / 2) = 479439958463166 := by
  have hL0 : (eps128Val (2094 - 1) + 1) / 2 = 6314855 := by decide +kernel
  have hL1 : (eps128Val 2094 + 1) / 2 = 6364383 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4794399584631656212262944) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 49528) (by decide +kernel) (by decide +kernel) seg_2094_0 ?_
  change runQuadMassHi28 64 262144 1 6364383 6364383 4794399584631656212262944 = 4794399584631656212262944
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2095_0 : evalQuadMassHi28Seg 64 6364383 49916 = 4793215795397661036866415 := by decide +kernel
private theorem bin_2095_ok : certInv128FromL 2095 ((eps128Val (2095 - 1) + 1) / 2) ((eps128Val 2095 + 1) / 2) = 479321579539767 := by
  have hL0 : (eps128Val (2095 - 1) + 1) / 2 = 6364383 := by decide +kernel
  have hL1 : (eps128Val 2095 + 1) / 2 = 6414299 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4793215795397661036866415) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 49916) (by decide +kernel) (by decide +kernel) seg_2095_0 ?_
  change runQuadMassHi28 64 262144 1 6414299 6414299 4793215795397661036866415 = 4793215795397661036866415
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2096_0 : evalQuadMassHi28Seg 64 6414299 50308 = 4744337727065292435185527 := by decide +kernel
private theorem bin_2096_ok : certInv128FromL 2096 ((eps128Val (2096 - 1) + 1) / 2) ((eps128Val 2096 + 1) / 2) = 474433772706530 := by
  have hL0 : (eps128Val (2096 - 1) + 1) / 2 = 6414299 := by decide +kernel
  have hL1 : (eps128Val 2096 + 1) / 2 = 6464607 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4744337727065292435185527) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 50308) (by decide +kernel) (by decide +kernel) seg_2096_0 ?_
  change runQuadMassHi28 64 262144 1 6464607 6464607 4744337727065292435185527 = 4744337727065292435185527
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2097_0 : evalQuadMassHi28Seg 64 6464607 50703 = 4755020780429945192735885 := by decide +kernel
private theorem bin_2097_ok : certInv128FromL 2097 ((eps128Val (2097 - 1) + 1) / 2) ((eps128Val 2097 + 1) / 2) = 475502078042995 := by
  have hL0 : (eps128Val (2097 - 1) + 1) / 2 = 6464607 := by decide +kernel
  have hL1 : (eps128Val 2097 + 1) / 2 = 6515310 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4755020780429945192735885) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 50703) (by decide +kernel) (by decide +kernel) seg_2097_0 ?_
  change runQuadMassHi28 64 262144 1 6515310 6515310 4755020780429945192735885 = 4755020780429945192735885
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2098_0 : evalQuadMassHi28Seg 64 6515310 51100 = 4714170503560963825920319 := by decide +kernel
private theorem bin_2098_ok : certInv128FromL 2098 ((eps128Val (2098 - 1) + 1) / 2) ((eps128Val 2098 + 1) / 2) = 471417050356097 := by
  have hL0 : (eps128Val (2098 - 1) + 1) / 2 = 6515310 := by decide +kernel
  have hL1 : (eps128Val 2098 + 1) / 2 = 6566410 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4714170503560963825920319) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 51100) (by decide +kernel) (by decide +kernel) seg_2098_0 ?_
  change runQuadMassHi28 64 262144 1 6566410 6566410 4714170503560963825920319 = 4714170503560963825920319
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2099_0 : evalQuadMassHi28Seg 64 6566410 51501 = 4778409817862061511242204 := by decide +kernel
private theorem bin_2099_ok : certInv128FromL 2099 ((eps128Val (2099 - 1) + 1) / 2) ((eps128Val 2099 + 1) / 2) = 477840981786207 := by
  have hL0 : (eps128Val (2099 - 1) + 1) / 2 = 6566410 := by decide +kernel
  have hL1 : (eps128Val 2099 + 1) / 2 = 6617911 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4778409817862061511242204) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 51501) (by decide +kernel) (by decide +kernel) seg_2099_0 ?_
  change runQuadMassHi28 64 262144 1 6617911 6617911 4778409817862061511242204 = 4778409817862061511242204
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2100_0 : evalQuadMassHi28Seg 64 6617911 51905 = 4755487583907035981143765 := by decide +kernel
private theorem bin_2100_ok : certInv128FromL 2100 ((eps128Val (2100 - 1) + 1) / 2) ((eps128Val 2100 + 1) / 2) = 475548758390704 := by
  have hL0 : (eps128Val (2100 - 1) + 1) / 2 = 6617911 := by decide +kernel
  have hL1 : (eps128Val 2100 + 1) / 2 = 6669816 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4755487583907035981143765) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 51905) (by decide +kernel) (by decide +kernel) seg_2100_0 ?_
  change runQuadMassHi28 64 262144 1 6669816 6669816 4755487583907035981143765 = 4755487583907035981143765
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2101_0 : evalQuadMassHi28Seg 64 6669816 52312 = 4754411004239654209220360 := by decide +kernel
private theorem bin_2101_ok : certInv128FromL 2101 ((eps128Val (2101 - 1) + 1) / 2) ((eps128Val 2101 + 1) / 2) = 475441100423966 := by
  have hL0 : (eps128Val (2101 - 1) + 1) / 2 = 6669816 := by decide +kernel
  have hL1 : (eps128Val 2101 + 1) / 2 = 6722128 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4754411004239654209220360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 52312) (by decide +kernel) (by decide +kernel) seg_2101_0 ?_
  change runQuadMassHi28 64 262144 1 6722128 6722128 4754411004239654209220360 = 4754411004239654209220360
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2102_0 : evalQuadMassHi28Seg 64 6722128 52722 = 4713646839261620145959374 := by decide +kernel
private theorem bin_2102_ok : certInv128FromL 2102 ((eps128Val (2102 - 1) + 1) / 2) ((eps128Val 2102 + 1) / 2) = 471364683926163 := by
  have hL0 : (eps128Val (2102 - 1) + 1) / 2 = 6722128 := by decide +kernel
  have hL1 : (eps128Val 2102 + 1) / 2 = 6774850 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4713646839261620145959374) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 52722) (by decide +kernel) (by decide +kernel) seg_2102_0 ?_
  change runQuadMassHi28 64 262144 1 6774850 6774850 4713646839261620145959374 = 4713646839261620145959374
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2103_0 : evalQuadMassHi28Seg 64 6774850 53136 = 4782848709051234070825842 := by decide +kernel
private theorem bin_2103_ok : certInv128FromL 2103 ((eps128Val (2103 - 1) + 1) / 2) ((eps128Val 2103 + 1) / 2) = 478284870905124 := by
  have hL0 : (eps128Val (2103 - 1) + 1) / 2 = 6774850 := by decide +kernel
  have hL1 : (eps128Val 2103 + 1) / 2 = 6827986 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4782848709051234070825842) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 53136) (by decide +kernel) (by decide +kernel) seg_2103_0 ?_
  change runQuadMassHi28 64 262144 1 6827986 6827986 4782848709051234070825842 = 4782848709051234070825842
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2104_0 : evalQuadMassHi28Seg 64 6827986 53553 = 4761027802693352058406223 := by decide +kernel
private theorem bin_2104_ok : certInv128FromL 2104 ((eps128Val (2104 - 1) + 1) / 2) ((eps128Val 2104 + 1) / 2) = 476102780269336 := by
  have hL0 : (eps128Val (2104 - 1) + 1) / 2 = 6827986 := by decide +kernel
  have hL1 : (eps128Val 2104 + 1) / 2 = 6881539 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4761027802693352058406223) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 53553) (by decide +kernel) (by decide +kernel) seg_2104_0 ?_
  change runQuadMassHi28 64 262144 1 6881539 6881539 4761027802693352058406223 = 4761027802693352058406223
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2105_0 : evalQuadMassHi28Seg 64 6881539 53972 = 4776013803953330496232655 := by decide +kernel
private theorem bin_2105_ok : certInv128FromL 2105 ((eps128Val (2105 - 1) + 1) / 2) ((eps128Val 2105 + 1) / 2) = 477601380395334 := by
  have hL0 : (eps128Val (2105 - 1) + 1) / 2 = 6881539 := by decide +kernel
  have hL1 : (eps128Val 2105 + 1) / 2 = 6935511 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4776013803953330496232655) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 53972) (by decide +kernel) (by decide +kernel) seg_2105_0 ?_
  change runQuadMassHi28 64 262144 1 6935511 6935511 4776013803953330496232655 = 4776013803953330496232655
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2106_0 : evalQuadMassHi28Seg 64 6935511 54396 = 4741859014314106227640959 := by decide +kernel
private theorem bin_2106_ok : certInv128FromL 2106 ((eps128Val (2106 - 1) + 1) / 2) ((eps128Val 2106 + 1) / 2) = 474185901431411 := by
  have hL0 : (eps128Val (2106 - 1) + 1) / 2 = 6935511 := by decide +kernel
  have hL1 : (eps128Val 2106 + 1) / 2 = 6989907 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4741859014314106227640959) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 54396) (by decide +kernel) (by decide +kernel) seg_2106_0 ?_
  change runQuadMassHi28 64 262144 1 6989907 6989907 4741859014314106227640959 = 4741859014314106227640959
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2107_0 : evalQuadMassHi28Seg 64 6989907 54823 = 4728961355258428619528682 := by decide +kernel
private theorem bin_2107_ok : certInv128FromL 2107 ((eps128Val (2107 - 1) + 1) / 2) ((eps128Val 2107 + 1) / 2) = 472896135525843 := by
  have hL0 : (eps128Val (2107 - 1) + 1) / 2 = 6989907 := by decide +kernel
  have hL1 : (eps128Val 2107 + 1) / 2 = 7044730 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4728961355258428619528682) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 54823) (by decide +kernel) (by decide +kernel) seg_2107_0 ?_
  change runQuadMassHi28 64 262144 1 7044730 7044730 4728961355258428619528682 = 4728961355258428619528682
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2108_0 : evalQuadMassHi28Seg 64 7044730 55252 = 4725587831352666883896648 := by decide +kernel
private theorem bin_2108_ok : certInv128FromL 2108 ((eps128Val (2108 - 1) + 1) / 2) ((eps128Val 2108 + 1) / 2) = 472558783135267 := by
  have hL0 : (eps128Val (2108 - 1) + 1) / 2 = 7044730 := by decide +kernel
  have hL1 : (eps128Val 2108 + 1) / 2 = 7099982 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4725587831352666883896648) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 55252) (by decide +kernel) (by decide +kernel) seg_2108_0 ?_
  change runQuadMassHi28 64 262144 1 7099982 7099982 4725587831352666883896648 = 4725587831352666883896648
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2109_0 : evalQuadMassHi28Seg 64 7099982 55686 = 4760945607332814011341753 := by decide +kernel
private theorem bin_2109_ok : certInv128FromL 2109 ((eps128Val (2109 - 1) + 1) / 2) ((eps128Val 2109 + 1) / 2) = 476094560733282 := by
  have hL0 : (eps128Val (2109 - 1) + 1) / 2 = 7099982 := by decide +kernel
  have hL1 : (eps128Val 2109 + 1) / 2 = 7155668 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4760945607332814011341753) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 55686) (by decide +kernel) (by decide +kernel) seg_2109_0 ?_
  change runQuadMassHi28 64 262144 1 7155668 7155668 4760945607332814011341753 = 4760945607332814011341753
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2110_0 : evalQuadMassHi28Seg 64 7155668 56123 = 4784497774220908660249731 := by decide +kernel
private theorem bin_2110_ok : certInv128FromL 2110 ((eps128Val (2110 - 1) + 1) / 2) ((eps128Val 2110 + 1) / 2) = 478449777422091 := by
  have hL0 : (eps128Val (2110 - 1) + 1) / 2 = 7155668 := by decide +kernel
  have hL1 : (eps128Val 2110 + 1) / 2 = 7211791 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4784497774220908660249731) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 56123) (by decide +kernel) (by decide +kernel) seg_2110_0 ?_
  change runQuadMassHi28 64 262144 1 7211791 7211791 4784497774220908660249731 = 4784497774220908660249731
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2111_0 : evalQuadMassHi28Seg 64 7211791 56562 = 4710630089762730592247474 := by decide +kernel
private theorem bin_2111_ok : certInv128FromL 2111 ((eps128Val (2111 - 1) + 1) / 2) ((eps128Val 2111 + 1) / 2) = 471063008976274 := by
  have hL0 : (eps128Val (2111 - 1) + 1) / 2 = 7211791 := by decide +kernel
  have hL1 : (eps128Val 2111 + 1) / 2 = 7268353 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4710630089762730592247474) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 56562) (by decide +kernel) (by decide +kernel) seg_2111_0 ?_
  change runQuadMassHi28 64 262144 1 7268353 7268353 4710630089762730592247474 = 4710630089762730592247474
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2112_0 : evalQuadMassHi28Seg 64 7268353 57007 = 4713164987540902866138073 := by decide +kernel
private theorem bin_2112_ok : certInv128FromL 2112 ((eps128Val (2112 - 1) + 1) / 2) ((eps128Val 2112 + 1) / 2) = 471316498754091 := by
  have hL0 : (eps128Val (2112 - 1) + 1) / 2 = 7268353 := by decide +kernel
  have hL1 : (eps128Val 2112 + 1) / 2 = 7325360 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4713164987540902866138073) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 57007) (by decide +kernel) (by decide +kernel) seg_2112_0 ?_
  change runQuadMassHi28 64 262144 1 7325360 7325360 4713164987540902866138073 = 4713164987540902866138073
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2113_0 : evalQuadMassHi28Seg 64 7325360 57453 = 4760011001902607388428681 := by decide +kernel
private theorem bin_2113_ok : certInv128FromL 2113 ((eps128Val (2113 - 1) + 1) / 2) ((eps128Val 2113 + 1) / 2) = 476001100190261 := by
  have hL0 : (eps128Val (2113 - 1) + 1) / 2 = 7325360 := by decide +kernel
  have hL1 : (eps128Val 2113 + 1) / 2 = 7382813 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4760011001902607388428681) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 57453) (by decide +kernel) (by decide +kernel) seg_2113_0 ?_
  change runQuadMassHi28 64 262144 1 7382813 7382813 4760011001902607388428681 = 4760011001902607388428681
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2114_0 : evalQuadMassHi28Seg 64 7382813 57904 = 4741902745449240900422174 := by decide +kernel
private theorem bin_2114_ok : certInv128FromL 2114 ((eps128Val (2114 - 1) + 1) / 2) ((eps128Val 2114 + 1) / 2) = 474190274544925 := by
  have hL0 : (eps128Val (2114 - 1) + 1) / 2 = 7382813 := by decide +kernel
  have hL1 : (eps128Val 2114 + 1) / 2 = 7440717 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4741902745449240900422174) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 57904) (by decide +kernel) (by decide +kernel) seg_2114_0 ?_
  change runQuadMassHi28 64 262144 1 7440717 7440717 4741902745449240900422174 = 4741902745449240900422174
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2115_0 : evalQuadMassHi28Seg 64 7440717 58359 = 4695506001079498270184092 := by decide +kernel
private theorem bin_2115_ok : certInv128FromL 2115 ((eps128Val (2115 - 1) + 1) / 2) ((eps128Val 2115 + 1) / 2) = 469550600107950 := by
  have hL0 : (eps128Val (2115 - 1) + 1) / 2 = 7440717 := by decide +kernel
  have hL1 : (eps128Val 2115 + 1) / 2 = 7499076 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4695506001079498270184092) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 58359) (by decide +kernel) (by decide +kernel) seg_2115_0 ?_
  change runQuadMassHi28 64 262144 1 7499076 7499076 4695506001079498270184092 = 4695506001079498270184092
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2116_0 : evalQuadMassHi28Seg 64 7499076 58816 = 4719449795099599584631908 := by decide +kernel
private theorem bin_2116_ok : certInv128FromL 2116 ((eps128Val (2116 - 1) + 1) / 2) ((eps128Val 2116 + 1) / 2) = 471944979509960 := by
  have hL0 : (eps128Val (2116 - 1) + 1) / 2 = 7499076 := by decide +kernel
  have hL1 : (eps128Val 2116 + 1) / 2 = 7557892 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4719449795099599584631908) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 58816) (by decide +kernel) (by decide +kernel) seg_2116_0 ?_
  change runQuadMassHi28 64 262144 1 7557892 7557892 4719449795099599584631908 = 4719449795099599584631908
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2117_0 : evalQuadMassHi28Seg 64 7557892 59277 = 4709076903226115668673599 := by decide +kernel
private theorem bin_2117_ok : certInv128FromL 2117 ((eps128Val (2117 - 1) + 1) / 2) ((eps128Val 2117 + 1) / 2) = 470907690322612 := by
  have hL0 : (eps128Val (2117 - 1) + 1) / 2 = 7557892 := by decide +kernel
  have hL1 : (eps128Val 2117 + 1) / 2 = 7617169 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4709076903226115668673599) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 59277) (by decide +kernel) (by decide +kernel) seg_2117_0 ?_
  change runQuadMassHi28 64 262144 1 7617169 7617169 4709076903226115668673599 = 4709076903226115668673599
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2118_0 : evalQuadMassHi28Seg 64 7617169 59742 = 4744409174138771959194484 := by decide +kernel
private theorem bin_2118_ok : certInv128FromL 2118 ((eps128Val (2118 - 1) + 1) / 2) ((eps128Val 2118 + 1) / 2) = 474440917413878 := by
  have hL0 : (eps128Val (2118 - 1) + 1) / 2 = 7617169 := by decide +kernel
  have hL1 : (eps128Val 2118 + 1) / 2 = 7676911 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4744409174138771959194484) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 59742) (by decide +kernel) (by decide +kernel) seg_2118_0 ?_
  change runQuadMassHi28 64 262144 1 7676911 7676911 4744409174138771959194484 = 4744409174138771959194484
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2119_0 : evalQuadMassHi28Seg 64 7676911 60211 = 4666502919282425194854790 := by decide +kernel
private theorem bin_2119_ok : certInv128FromL 2119 ((eps128Val (2119 - 1) + 1) / 2) ((eps128Val 2119 + 1) / 2) = 466650291928243 := by
  have hL0 : (eps128Val (2119 - 1) + 1) / 2 = 7676911 := by decide +kernel
  have hL1 : (eps128Val 2119 + 1) / 2 = 7737122 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4666502919282425194854790) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 60211) (by decide +kernel) (by decide +kernel) seg_2119_0 ?_
  change runQuadMassHi28 64 262144 1 7737122 7737122 4666502919282425194854790 = 4666502919282425194854790
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2120_0 : evalQuadMassHi28Seg 64 7737122 60683 = 4777637439928291422169291 := by decide +kernel
private theorem bin_2120_ok : certInv128FromL 2120 ((eps128Val (2120 - 1) + 1) / 2) ((eps128Val 2120 + 1) / 2) = 477763743992830 := by
  have hL0 : (eps128Val (2120 - 1) + 1) / 2 = 7737122 := by decide +kernel
  have hL1 : (eps128Val 2120 + 1) / 2 = 7797805 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4777637439928291422169291) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 60683) (by decide +kernel) (by decide +kernel) seg_2120_0 ?_
  change runQuadMassHi28 64 262144 1 7797805 7797805 4777637439928291422169291 = 4777637439928291422169291
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2121_0 : evalQuadMassHi28Seg 64 7797805 61159 = 4722517217069690668589797 := by decide +kernel
private theorem bin_2121_ok : certInv128FromL 2121 ((eps128Val (2121 - 1) + 1) / 2) ((eps128Val 2121 + 1) / 2) = 472251721706970 := by
  have hL0 : (eps128Val (2121 - 1) + 1) / 2 = 7797805 := by decide +kernel
  have hL1 : (eps128Val 2121 + 1) / 2 = 7858964 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4722517217069690668589797) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 61159) (by decide +kernel) (by decide +kernel) seg_2121_0 ?_
  change runQuadMassHi28 64 262144 1 7858964 7858964 4722517217069690668589797 = 4722517217069690668589797
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2122_0 : evalQuadMassHi28Seg 64 7858964 61638 = 4684493916199750772010916 := by decide +kernel
private theorem bin_2122_ok : certInv128FromL 2122 ((eps128Val (2122 - 1) + 1) / 2) ((eps128Val 2122 + 1) / 2) = 468449391619976 := by
  have hL0 : (eps128Val (2122 - 1) + 1) / 2 = 7858964 := by decide +kernel
  have hL1 : (eps128Val 2122 + 1) / 2 = 7920602 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4684493916199750772010916) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 61638) (by decide +kernel) (by decide +kernel) seg_2122_0 ?_
  change runQuadMassHi28 64 262144 1 7920602 7920602 4684493916199750772010916 = 4684493916199750772010916
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2123_0 : evalQuadMassHi28Seg 64 7920602 62122 = 4740629137799325284351139 := by decide +kernel
private theorem bin_2123_ok : certInv128FromL 2123 ((eps128Val (2123 - 1) + 1) / 2) ((eps128Val 2123 + 1) / 2) = 474062913779933 := by
  have hL0 : (eps128Val (2123 - 1) + 1) / 2 = 7920602 := by decide +kernel
  have hL1 : (eps128Val 2123 + 1) / 2 = 7982724 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4740629137799325284351139) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 62122) (by decide +kernel) (by decide +kernel) seg_2123_0 ?_
  change runQuadMassHi28 64 262144 1 7982724 7982724 4740629137799325284351139 = 4740629137799325284351139
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2124_0 : evalQuadMassHi28Seg 64 7982724 62610 = 4688666531280801840831789 := by decide +kernel
private theorem bin_2124_ok : certInv128FromL 2124 ((eps128Val (2124 - 1) + 1) / 2) ((eps128Val 2124 + 1) / 2) = 468866653128081 := by
  have hL0 : (eps128Val (2124 - 1) + 1) / 2 = 7982724 := by decide +kernel
  have hL1 : (eps128Val 2124 + 1) / 2 = 8045334 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4688666531280801840831789) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 62610) (by decide +kernel) (by decide +kernel) seg_2124_0 ?_
  change runQuadMassHi28 64 262144 1 8045334 8045334 4688666531280801840831789 = 4688666531280801840831789
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2125_0 : evalQuadMassHi28Seg 64 8045334 63100 = 4703514539485628604716199 := by decide +kernel
private theorem bin_2125_ok : certInv128FromL 2125 ((eps128Val (2125 - 1) + 1) / 2) ((eps128Val 2125 + 1) / 2) = 470351453948563 := by
  have hL0 : (eps128Val (2125 - 1) + 1) / 2 = 8045334 := by decide +kernel
  have hL1 : (eps128Val 2125 + 1) / 2 = 8108434 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4703514539485628604716199) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 63100) (by decide +kernel) (by decide +kernel) seg_2125_0 ?_
  change runQuadMassHi28 64 262144 1 8108434 8108434 4703514539485628604716199 = 4703514539485628604716199
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2126_0 : evalQuadMassHi28Seg 64 8108434 63595 = 4678752956974537483018676 := by decide +kernel
private theorem bin_2126_ok : certInv128FromL 2126 ((eps128Val (2126 - 1) + 1) / 2) ((eps128Val 2126 + 1) / 2) = 467875295697454 := by
  have hL0 : (eps128Val (2126 - 1) + 1) / 2 = 8108434 := by decide +kernel
  have hL1 : (eps128Val 2126 + 1) / 2 = 8172029 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4678752956974537483018676) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 63595) (by decide +kernel) (by decide +kernel) seg_2126_0 ?_
  change runQuadMassHi28 64 262144 1 8172029 8172029 4678752956974537483018676 = 4678752956974537483018676
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2127_0 : evalQuadMassHi28Seg 64 8172029 64094 = 4705630781659853055032026 := by decide +kernel
private theorem bin_2127_ok : certInv128FromL 2127 ((eps128Val (2127 - 1) + 1) / 2) ((eps128Val 2127 + 1) / 2) = 470563078165986 := by
  have hL0 : (eps128Val (2127 - 1) + 1) / 2 = 8172029 := by decide +kernel
  have hL1 : (eps128Val 2127 + 1) / 2 = 8236123 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4705630781659853055032026) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 64094) (by decide +kernel) (by decide +kernel) seg_2127_0 ?_
  change runQuadMassHi28 64 262144 1 8236123 8236123 4705630781659853055032026 = 4705630781659853055032026
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2128_0 : evalQuadMassHi28Seg 64 8236123 64597 = 4702856917310220527147074 := by decide +kernel
private theorem bin_2128_ok : certInv128FromL 2128 ((eps128Val (2128 - 1) + 1) / 2) ((eps128Val 2128 + 1) / 2) = 470285691731023 := by
  have hL0 : (eps128Val (2128 - 1) + 1) / 2 = 8236123 := by decide +kernel
  have hL1 : (eps128Val 2128 + 1) / 2 = 8300720 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4702856917310220527147074) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 64597) (by decide +kernel) (by decide +kernel) seg_2128_0 ?_
  change runQuadMassHi28 64 262144 1 8300720 8300720 4702856917310220527147074 = 4702856917310220527147074
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2129_0 : evalQuadMassHi28Seg 64 8300720 65103 = 4701683661864289296613678 := by decide +kernel
private theorem bin_2129_ok : certInv128FromL 2129 ((eps128Val (2129 - 1) + 1) / 2) ((eps128Val 2129 + 1) / 2) = 470168366186429 := by
  have hL0 : (eps128Val (2129 - 1) + 1) / 2 = 8300720 := by decide +kernel
  have hL1 : (eps128Val 2129 + 1) / 2 = 8365823 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4701683661864289296613678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 65103) (by decide +kernel) (by decide +kernel) seg_2129_0 ?_
  change runQuadMassHi28 64 262144 1 8365823 8365823 4701683661864289296613678 = 4701683661864289296613678
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2130_0 : evalQuadMassHi28Seg 64 8365823 65614 = 4719893419764180525230492 := by decide +kernel
private theorem bin_2130_ok : certInv128FromL 2130 ((eps128Val (2130 - 1) + 1) / 2) ((eps128Val 2130 + 1) / 2) = 471989341976419 := by
  have hL0 : (eps128Val (2130 - 1) + 1) / 2 = 8365823 := by decide +kernel
  have hL1 : (eps128Val 2130 + 1) / 2 = 8431437 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4719893419764180525230492) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 65614) (by decide +kernel) (by decide +kernel) seg_2130_0 ?_
  change runQuadMassHi28 64 262144 1 8431437 8431437 4719893419764180525230492 = 4719893419764180525230492
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2131_0 : evalQuadMassHi28Seg 64 8431437 66129 = 4723756854171388282630514 := by decide +kernel
private theorem bin_2131_ok : certInv128FromL 2131 ((eps128Val (2131 - 1) + 1) / 2) ((eps128Val 2131 + 1) / 2) = 472375685417139 := by
  have hL0 : (eps128Val (2131 - 1) + 1) / 2 = 8431437 := by decide +kernel
  have hL1 : (eps128Val 2131 + 1) / 2 = 8497566 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4723756854171388282630514) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 66129) (by decide +kernel) (by decide +kernel) seg_2131_0 ?_
  change runQuadMassHi28 64 262144 1 8497566 8497566 4723756854171388282630514 = 4723756854171388282630514
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2132_0 : evalQuadMassHi28Seg 64 8497566 66647 = 4698847637393572727190281 := by decide +kernel
private theorem bin_2132_ok : certInv128FromL 2132 ((eps128Val (2132 - 1) + 1) / 2) ((eps128Val 2132 + 1) / 2) = 469884763739358 := by
  have hL0 : (eps128Val (2132 - 1) + 1) / 2 = 8497566 := by decide +kernel
  have hL1 : (eps128Val 2132 + 1) / 2 = 8564213 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4698847637393572727190281) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 66647) (by decide +kernel) (by decide +kernel) seg_2132_0 ?_
  change runQuadMassHi28 64 262144 1 8564213 8564213 4698847637393572727190281 = 4698847637393572727190281
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2133_0 : evalQuadMassHi28Seg 64 8564213 67170 = 4641242728683031504295991 := by decide +kernel
private theorem bin_2133_ok : certInv128FromL 2133 ((eps128Val (2133 - 1) + 1) / 2) ((eps128Val 2133 + 1) / 2) = 464124272868304 := by
  have hL0 : (eps128Val (2133 - 1) + 1) / 2 = 8564213 := by decide +kernel
  have hL1 : (eps128Val 2133 + 1) / 2 = 8631383 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4641242728683031504295991) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 67170) (by decide +kernel) (by decide +kernel) seg_2133_0 ?_
  change runQuadMassHi28 64 262144 1 8631383 8631383 4641242728683031504295991 = 4641242728683031504295991
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2134_0 : evalQuadMassHi28Seg 64 8631383 67697 = 4721808796311452411476562 := by decide +kernel
private theorem bin_2134_ok : certInv128FromL 2134 ((eps128Val (2134 - 1) + 1) / 2) ((eps128Val 2134 + 1) / 2) = 472180879631146 := by
  have hL0 : (eps128Val (2134 - 1) + 1) / 2 = 8631383 := by decide +kernel
  have hL1 : (eps128Val 2134 + 1) / 2 = 8699080 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4721808796311452411476562) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 67697) (by decide +kernel) (by decide +kernel) seg_2134_0 ?_
  change runQuadMassHi28 64 262144 1 8699080 8699080 4721808796311452411476562 = 4721808796311452411476562
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2135_0 : evalQuadMassHi28Seg 64 8699080 68228 = 4721709442051484003056772 := by decide +kernel
private theorem bin_2135_ok : certInv128FromL 2135 ((eps128Val (2135 - 1) + 1) / 2) ((eps128Val 2135 + 1) / 2) = 472170944205149 := by
  have hL0 : (eps128Val (2135 - 1) + 1) / 2 = 8699080 := by decide +kernel
  have hL1 : (eps128Val 2135 + 1) / 2 = 8767308 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4721709442051484003056772) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 68228) (by decide +kernel) (by decide +kernel) seg_2135_0 ?_
  change runQuadMassHi28 64 262144 1 8767308 8767308 4721709442051484003056772 = 4721709442051484003056772
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2136_0 : evalQuadMassHi28Seg 64 8767308 68762 = 4671396756151735858786073 := by decide +kernel
private theorem bin_2136_ok : certInv128FromL 2136 ((eps128Val (2136 - 1) + 1) / 2) ((eps128Val 2136 + 1) / 2) = 467139675615174 := by
  have hL0 : (eps128Val (2136 - 1) + 1) / 2 = 8767308 := by decide +kernel
  have hL1 : (eps128Val 2136 + 1) / 2 = 8836070 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4671396756151735858786073) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 68762) (by decide +kernel) (by decide +kernel) seg_2136_0 ?_
  change runQuadMassHi28 64 262144 1 8836070 8836070 4671396756151735858786073 = 4671396756151735858786073
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2137_0 : evalQuadMassHi28Seg 64 8836070 69303 = 4684490353547216708198355 := by decide +kernel
private theorem bin_2137_ok : certInv128FromL 2137 ((eps128Val (2137 - 1) + 1) / 2) ((eps128Val 2137 + 1) / 2) = 468449035354722 := by
  have hL0 : (eps128Val (2137 - 1) + 1) / 2 = 8836070 := by decide +kernel
  have hL1 : (eps128Val 2137 + 1) / 2 = 8905373 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4684490353547216708198355) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 69303) (by decide +kernel) (by decide +kernel) seg_2137_0 ?_
  change runQuadMassHi28 64 262144 1 8905373 8905373 4684490353547216708198355 = 4684490353547216708198355
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2138_0 : evalQuadMassHi28Seg 64 8905373 69845 = 4670890979568147129047572 := by decide +kernel
private theorem bin_2138_ok : certInv128FromL 2138 ((eps128Val (2138 - 1) + 1) / 2) ((eps128Val 2138 + 1) / 2) = 467089097956815 := by
  have hL0 : (eps128Val (2138 - 1) + 1) / 2 = 8905373 := by decide +kernel
  have hL1 : (eps128Val 2138 + 1) / 2 = 8975218 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4670890979568147129047572) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 69845) (by decide +kernel) (by decide +kernel) seg_2138_0 ?_
  change runQuadMassHi28 64 262144 1 8975218 8975218 4670890979568147129047572 = 4670890979568147129047572
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2139_0 : evalQuadMassHi28Seg 64 8975218 70394 = 4649843786545555022120776 := by decide +kernel
private theorem bin_2139_ok : certInv128FromL 2139 ((eps128Val (2139 - 1) + 1) / 2) ((eps128Val 2139 + 1) / 2) = 464984378654556 := by
  have hL0 : (eps128Val (2139 - 1) + 1) / 2 = 8975218 := by decide +kernel
  have hL1 : (eps128Val 2139 + 1) / 2 = 9045612 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4649843786545555022120776) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 70394) (by decide +kernel) (by decide +kernel) seg_2139_0 ?_
  change runQuadMassHi28 64 262144 1 9045612 9045612 4649843786545555022120776 = 4649843786545555022120776
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2140_0 : evalQuadMassHi28Seg 64 9045612 70945 = 4674590660235432292696170 := by decide +kernel
private theorem bin_2140_ok : certInv128FromL 2140 ((eps128Val (2140 - 1) + 1) / 2) ((eps128Val 2140 + 1) / 2) = 467459066023544 := by
  have hL0 : (eps128Val (2140 - 1) + 1) / 2 = 9045612 := by decide +kernel
  have hL1 : (eps128Val 2140 + 1) / 2 = 9116557 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4674590660235432292696170) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 70945) (by decide +kernel) (by decide +kernel) seg_2140_0 ?_
  change runQuadMassHi28 64 262144 1 9116557 9116557 4674590660235432292696170 = 4674590660235432292696170
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2141_0 : evalQuadMassHi28Seg 64 9116557 71503 = 4684789849128771948965009 := by decide +kernel
private theorem bin_2141_ok : certInv128FromL 2141 ((eps128Val (2141 - 1) + 1) / 2) ((eps128Val 2141 + 1) / 2) = 468478984912878 := by
  have hL0 : (eps128Val (2141 - 1) + 1) / 2 = 9116557 := by decide +kernel
  have hL1 : (eps128Val 2141 + 1) / 2 = 9188060 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4684789849128771948965009) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 71503) (by decide +kernel) (by decide +kernel) seg_2141_0 ?_
  change runQuadMassHi28 64 262144 1 9188060 9188060 4684789849128771948965009 = 4684789849128771948965009
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2142_0 : evalQuadMassHi28Seg 64 9188060 72062 = 4642835315129354438806500 := by decide +kernel
private theorem bin_2142_ok : certInv128FromL 2142 ((eps128Val (2142 - 1) + 1) / 2) ((eps128Val 2142 + 1) / 2) = 464283531512936 := by
  have hL0 : (eps128Val (2142 - 1) + 1) / 2 = 9188060 := by decide +kernel
  have hL1 : (eps128Val 2142 + 1) / 2 = 9260122 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4642835315129354438806500) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 72062) (by decide +kernel) (by decide +kernel) seg_2142_0 ?_
  change runQuadMassHi28 64 262144 1 9260122 9260122 4642835315129354438806500 = 4642835315129354438806500
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2143_0 : evalQuadMassHi28Seg 64 9260122 72628 = 4703933388570080656300397 := by decide +kernel
private theorem bin_2143_ok : certInv128FromL 2143 ((eps128Val (2143 - 1) + 1) / 2) ((eps128Val 2143 + 1) / 2) = 470393338857009 := by
  have hL0 : (eps128Val (2143 - 1) + 1) / 2 = 9260122 := by decide +kernel
  have hL1 : (eps128Val 2143 + 1) / 2 = 9332750 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4703933388570080656300397) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 72628) (by decide +kernel) (by decide +kernel) seg_2143_0 ?_
  change runQuadMassHi28 64 262144 1 9332750 9332750 4703933388570080656300397 = 4703933388570080656300397
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2144_0 : evalQuadMassHi28Seg 64 9332750 73198 = 4644948997654748692227365 := by decide +kernel
private theorem bin_2144_ok : certInv128FromL 2144 ((eps128Val (2144 - 1) + 1) / 2) ((eps128Val 2144 + 1) / 2) = 464494899765475 := by
  have hL0 : (eps128Val (2144 - 1) + 1) / 2 = 9332750 := by decide +kernel
  have hL1 : (eps128Val 2144 + 1) / 2 = 9405948 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 64) (sw := 262144) (fuel := 2) (m28 := 4644948997654748692227365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 73198) (by decide +kernel) (by decide +kernel) seg_2144_0 ?_
  change runQuadMassHi28 64 262144 1 9405948 9405948 4644948997654748692227365 = 4644948997654748692227365
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2145_0 : evalQuadMassHi28Seg 256 9405948 73772 = 4674447639354062265883075 := by decide +kernel
private theorem bin_2145_ok : certInv128FromL 2145 ((eps128Val (2145 - 1) + 1) / 2) ((eps128Val 2145 + 1) / 2) = 467444763935407 := by
  have hL0 : (eps128Val (2145 - 1) + 1) / 2 = 9405948 := by decide +kernel
  have hL1 : (eps128Val 2145 + 1) / 2 = 9479720 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4674447639354062265883075) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 73772) (by decide +kernel) (by decide +kernel) seg_2145_0 ?_
  change runQuadMassHi28 256 524288 1 9479720 9479720 4674447639354062265883075 = 4674447639354062265883075
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2146_0 : evalQuadMassHi28Seg 256 9479720 74350 = 4641764372641106217489352 := by decide +kernel
private theorem bin_2146_ok : certInv128FromL 2146 ((eps128Val (2146 - 1) + 1) / 2) ((eps128Val 2146 + 1) / 2) = 464176437264111 := by
  have hL0 : (eps128Val (2146 - 1) + 1) / 2 = 9479720 := by decide +kernel
  have hL1 : (eps128Val 2146 + 1) / 2 = 9554070 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4641764372641106217489352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 74350) (by decide +kernel) (by decide +kernel) seg_2146_0 ?_
  change runQuadMassHi28 256 524288 1 9554070 9554070 4641764372641106217489352 = 4641764372641106217489352
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2147_0 : evalQuadMassHi28Seg 256 9554070 74934 = 4650983827373213661196496 := by decide +kernel
private theorem bin_2147_ok : certInv128FromL 2147 ((eps128Val (2147 - 1) + 1) / 2) ((eps128Val 2147 + 1) / 2) = 465098382737322 := by
  have hL0 : (eps128Val (2147 - 1) + 1) / 2 = 9554070 := by decide +kernel
  have hL1 : (eps128Val 2147 + 1) / 2 = 9629004 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4650983827373213661196496) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 74934) (by decide +kernel) (by decide +kernel) seg_2147_0 ?_
  change runQuadMassHi28 256 524288 1 9629004 9629004 4650983827373213661196496 = 4650983827373213661196496
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2148_0 : evalQuadMassHi28Seg 256 9629004 75521 = 4673722921159214388466701 := by decide +kernel
private theorem bin_2148_ok : certInv128FromL 2148 ((eps128Val (2148 - 1) + 1) / 2) ((eps128Val 2148 + 1) / 2) = 467372292115922 := by
  have hL0 : (eps128Val (2148 - 1) + 1) / 2 = 9629004 := by decide +kernel
  have hL1 : (eps128Val 2148 + 1) / 2 = 9704525 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4673722921159214388466701) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 75521) (by decide +kernel) (by decide +kernel) seg_2148_0 ?_
  change runQuadMassHi28 256 524288 1 9704525 9704525 4673722921159214388466701 = 4673722921159214388466701
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2149_0 : evalQuadMassHi28Seg 256 9704525 76113 = 4623157737296067420630022 := by decide +kernel
private theorem bin_2149_ok : certInv128FromL 2149 ((eps128Val (2149 - 1) + 1) / 2) ((eps128Val 2149 + 1) / 2) = 462315773729607 := by
  have hL0 : (eps128Val (2149 - 1) + 1) / 2 = 9704525 := by decide +kernel
  have hL1 : (eps128Val 2149 + 1) / 2 = 9780638 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4623157737296067420630022) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 76113) (by decide +kernel) (by decide +kernel) seg_2149_0 ?_
  change runQuadMassHi28 256 524288 1 9780638 9780638 4623157737296067420630022 = 4623157737296067420630022
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2150_0 : evalQuadMassHi28Seg 256 9780638 76711 = 4658785275766793685154435 := by decide +kernel
private theorem bin_2150_ok : certInv128FromL 2150 ((eps128Val (2150 - 1) + 1) / 2) ((eps128Val 2150 + 1) / 2) = 465878527576680 := by
  have hL0 : (eps128Val (2150 - 1) + 1) / 2 = 9780638 := by decide +kernel
  have hL1 : (eps128Val 2150 + 1) / 2 = 9857349 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4658785275766793685154435) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 76711) (by decide +kernel) (by decide +kernel) seg_2150_0 ?_
  change runQuadMassHi28 256 524288 1 9857349 9857349 4658785275766793685154435 = 4658785275766793685154435
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2151_0 : evalQuadMassHi28Seg 256 9857349 77312 = 4657456271593182925130585 := by decide +kernel
private theorem bin_2151_ok : certInv128FromL 2151 ((eps128Val (2151 - 1) + 1) / 2) ((eps128Val 2151 + 1) / 2) = 465745627159319 := by
  have hL0 : (eps128Val (2151 - 1) + 1) / 2 = 9857349 := by decide +kernel
  have hL1 : (eps128Val 2151 + 1) / 2 = 9934661 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4657456271593182925130585) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 77312) (by decide +kernel) (by decide +kernel) seg_2151_0 ?_
  change runQuadMassHi28 256 524288 1 9934661 9934661 4657456271593182925130585 = 4657456271593182925130585
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2152_0 : evalQuadMassHi28Seg 256 9934661 77919 = 4661341314489763502717829 := by decide +kernel
private theorem bin_2152_ok : certInv128FromL 2152 ((eps128Val (2152 - 1) + 1) / 2) ((eps128Val 2152 + 1) / 2) = 466134131448977 := by
  have hL0 : (eps128Val (2152 - 1) + 1) / 2 = 9934661 := by decide +kernel
  have hL1 : (eps128Val 2152 + 1) / 2 = 10012580 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4661341314489763502717829) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 77919) (by decide +kernel) (by decide +kernel) seg_2152_0 ?_
  change runQuadMassHi28 256 524288 1 10012580 10012580 4661341314489763502717829 = 4661341314489763502717829
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2153_0 : evalQuadMassHi28Seg 256 10012580 78529 = 4666331709079956345136111 := by decide +kernel
private theorem bin_2153_ok : certInv128FromL 2153 ((eps128Val (2153 - 1) + 1) / 2) ((eps128Val 2153 + 1) / 2) = 466633170907996 := by
  have hL0 : (eps128Val (2153 - 1) + 1) / 2 = 10012580 := by decide +kernel
  have hL1 : (eps128Val 2153 + 1) / 2 = 10091109 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4666331709079956345136111) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 78529) (by decide +kernel) (by decide +kernel) seg_2153_0 ?_
  change runQuadMassHi28 256 524288 1 10091109 10091109 4666331709079956345136111 = 4666331709079956345136111
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2154_0 : evalQuadMassHi28Seg 256 10091109 79146 = 4597912304283016229327770 := by decide +kernel
private theorem bin_2154_ok : certInv128FromL 2154 ((eps128Val (2154 - 1) + 1) / 2) ((eps128Val 2154 + 1) / 2) = 459791230428302 := by
  have hL0 : (eps128Val (2154 - 1) + 1) / 2 = 10091109 := by decide +kernel
  have hL1 : (eps128Val 2154 + 1) / 2 = 10170255 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4597912304283016229327770) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 79146) (by decide +kernel) (by decide +kernel) seg_2154_0 ?_
  change runQuadMassHi28 256 524288 1 10170255 10170255 4597912304283016229327770 = 4597912304283016229327770
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2155_0 : evalQuadMassHi28Seg 256 10170255 79766 = 4627345385917990034364586 := by decide +kernel
private theorem bin_2155_ok : certInv128FromL 2155 ((eps128Val (2155 - 1) + 1) / 2) ((eps128Val 2155 + 1) / 2) = 462734538591800 := by
  have hL0 : (eps128Val (2155 - 1) + 1) / 2 = 10170255 := by decide +kernel
  have hL1 : (eps128Val 2155 + 1) / 2 = 10250021 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4627345385917990034364586) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 79766) (by decide +kernel) (by decide +kernel) seg_2155_0 ?_
  change runQuadMassHi28 256 524288 1 10250021 10250021 4627345385917990034364586 = 4627345385917990034364586
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2156_0 : evalQuadMassHi28Seg 256 10250021 80392 = 4647191659171920644674392 := by decide +kernel
private theorem bin_2156_ok : certInv128FromL 2156 ((eps128Val (2156 - 1) + 1) / 2) ((eps128Val 2156 + 1) / 2) = 464719165917193 := by
  have hL0 : (eps128Val (2156 - 1) + 1) / 2 = 10250021 := by decide +kernel
  have hL1 : (eps128Val 2156 + 1) / 2 = 10330413 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4647191659171920644674392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 80392) (by decide +kernel) (by decide +kernel) seg_2156_0 ?_
  change runQuadMassHi28 256 524288 1 10330413 10330413 4647191659171920644674392 = 4647191659171920644674392
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2157_0 : evalQuadMassHi28Seg 256 10330413 81022 = 4646806755067117589944507 := by decide +kernel
private theorem bin_2157_ok : certInv128FromL 2157 ((eps128Val (2157 - 1) + 1) / 2) ((eps128Val 2157 + 1) / 2) = 464680675506712 := by
  have hL0 : (eps128Val (2157 - 1) + 1) / 2 = 10330413 := by decide +kernel
  have hL1 : (eps128Val 2157 + 1) / 2 = 10411435 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4646806755067117589944507) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 81022) (by decide +kernel) (by decide +kernel) seg_2157_0 ?_
  change runQuadMassHi28 256 524288 1 10411435 10411435 4646806755067117589944507 = 4646806755067117589944507
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2158_0 : evalQuadMassHi28Seg 256 10411435 81658 = 4633481635002076984395399 := by decide +kernel
private theorem bin_2158_ok : certInv128FromL 2158 ((eps128Val (2158 - 1) + 1) / 2) ((eps128Val 2158 + 1) / 2) = 463348163500208 := by
  have hL0 : (eps128Val (2158 - 1) + 1) / 2 = 10411435 := by decide +kernel
  have hL1 : (eps128Val 2158 + 1) / 2 = 10493093 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4633481635002076984395399) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 81658) (by decide +kernel) (by decide +kernel) seg_2158_0 ?_
  change runQuadMassHi28 256 524288 1 10493093 10493093 4633481635002076984395399 = 4633481635002076984395399
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2159_0 : evalQuadMassHi28Seg 256 10493093 82299 = 4639686958503925659118274 := by decide +kernel
private theorem bin_2159_ok : certInv128FromL 2159 ((eps128Val (2159 - 1) + 1) / 2) ((eps128Val 2159 + 1) / 2) = 463968695850393 := by
  have hL0 : (eps128Val (2159 - 1) + 1) / 2 = 10493093 := by decide +kernel
  have hL1 : (eps128Val 2159 + 1) / 2 = 10575392 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4639686958503925659118274) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 82299) (by decide +kernel) (by decide +kernel) seg_2159_0 ?_
  change runQuadMassHi28 256 524288 1 10575392 10575392 4639686958503925659118274 = 4639686958503925659118274
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2160_0 : evalQuadMassHi28Seg 256 10575392 82943 = 4626962953552575937384962 := by decide +kernel
private theorem bin_2160_ok : certInv128FromL 2160 ((eps128Val (2160 - 1) + 1) / 2) ((eps128Val 2160 + 1) / 2) = 462696295355258 := by
  have hL0 : (eps128Val (2160 - 1) + 1) / 2 = 10575392 := by decide +kernel
  have hL1 : (eps128Val 2160 + 1) / 2 = 10658335 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4626962953552575937384962) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 82943) (by decide +kernel) (by decide +kernel) seg_2160_0 ?_
  change runQuadMassHi28 256 524288 1 10658335 10658335 4626962953552575937384962 = 4626962953552575937384962
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2161_0 : evalQuadMassHi28Seg 256 10658335 83595 = 4644242645800481357862639 := by decide +kernel
private theorem bin_2161_ok : certInv128FromL 2161 ((eps128Val (2161 - 1) + 1) / 2) ((eps128Val 2161 + 1) / 2) = 464424264580049 := by
  have hL0 : (eps128Val (2161 - 1) + 1) / 2 = 10658335 := by decide +kernel
  have hL1 : (eps128Val 2161 + 1) / 2 = 10741930 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4644242645800481357862639) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 83595) (by decide +kernel) (by decide +kernel) seg_2161_0 ?_
  change runQuadMassHi28 256 524288 1 10741930 10741930 4644242645800481357862639 = 4644242645800481357862639
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2162_0 : evalQuadMassHi28Seg 256 10741930 84250 = 4595199819529597922253033 := by decide +kernel
private theorem bin_2162_ok : certInv128FromL 2162 ((eps128Val (2162 - 1) + 1) / 2) ((eps128Val 2162 + 1) / 2) = 459519981952960 := by
  have hL0 : (eps128Val (2162 - 1) + 1) / 2 = 10741930 := by decide +kernel
  have hL1 : (eps128Val 2162 + 1) / 2 = 10826180 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4595199819529597922253033) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 84250) (by decide +kernel) (by decide +kernel) seg_2162_0 ?_
  change runQuadMassHi28 256 524288 1 10826180 10826180 4595199819529597922253033 = 4595199819529597922253033
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2163_0 : evalQuadMassHi28Seg 256 10826180 84911 = 4648308241281800152802419 := by decide +kernel
private theorem bin_2163_ok : certInv128FromL 2163 ((eps128Val (2163 - 1) + 1) / 2) ((eps128Val 2163 + 1) / 2) = 464830824128181 := by
  have hL0 : (eps128Val (2163 - 1) + 1) / 2 = 10826180 := by decide +kernel
  have hL1 : (eps128Val 2163 + 1) / 2 = 10911091 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4648308241281800152802419) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 84911) (by decide +kernel) (by decide +kernel) seg_2163_0 ?_
  change runQuadMassHi28 256 524288 1 10911091 10911091 4648308241281800152802419 = 4648308241281800152802419
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2164_0 : evalQuadMassHi28Seg 256 10911091 85576 = 4650877643075193463792996 := by decide +kernel
private theorem bin_2164_ok : certInv128FromL 2164 ((eps128Val (2164 - 1) + 1) / 2) ((eps128Val 2164 + 1) / 2) = 465087764307520 := by
  have hL0 : (eps128Val (2164 - 1) + 1) / 2 = 10911091 := by decide +kernel
  have hL1 : (eps128Val 2164 + 1) / 2 = 10996667 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4650877643075193463792996) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 85576) (by decide +kernel) (by decide +kernel) seg_2164_0 ?_
  change runQuadMassHi28 256 524288 1 10996667 10996667 4650877643075193463792996 = 4650877643075193463792996
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2165_0 : evalQuadMassHi28Seg 256 10996667 86248 = 4592096764194621061514278 := by decide +kernel
private theorem bin_2165_ok : certInv128FromL 2165 ((eps128Val (2165 - 1) + 1) / 2) ((eps128Val 2165 + 1) / 2) = 459209676419463 := by
  have hL0 : (eps128Val (2165 - 1) + 1) / 2 = 10996667 := by decide +kernel
  have hL1 : (eps128Val 2165 + 1) / 2 = 11082915 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4592096764194621061514278) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 86248) (by decide +kernel) (by decide +kernel) seg_2165_0 ?_
  change runQuadMassHi28 256 524288 1 11082915 11082915 4592096764194621061514278 = 4592096764194621061514278
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2166_0 : evalQuadMassHi28Seg 256 11082915 86925 = 4592202433414931105404100 := by decide +kernel
private theorem bin_2166_ok : certInv128FromL 2166 ((eps128Val (2166 - 1) + 1) / 2) ((eps128Val 2166 + 1) / 2) = 459220243341494 := by
  have hL0 : (eps128Val (2166 - 1) + 1) / 2 = 11082915 := by decide +kernel
  have hL1 : (eps128Val 2166 + 1) / 2 = 11169840 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4592202433414931105404100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 86925) (by decide +kernel) (by decide +kernel) seg_2166_0 ?_
  change runQuadMassHi28 256 524288 1 11169840 11169840 4592202433414931105404100 = 4592202433414931105404100
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2167_0 : evalQuadMassHi28Seg 256 11169840 87606 = 4585899041337020868685940 := by decide +kernel
private theorem bin_2167_ok : certInv128FromL 2167 ((eps128Val (2167 - 1) + 1) / 2) ((eps128Val 2167 + 1) / 2) = 458589904133703 := by
  have hL0 : (eps128Val (2167 - 1) + 1) / 2 = 11169840 := by decide +kernel
  have hL1 : (eps128Val 2167 + 1) / 2 = 11257446 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 256) (sw := 524288) (fuel := 2) (m28 := 4585899041337020868685940) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 87606) (by decide +kernel) (by decide +kernel) seg_2167_0 ?_
  change runQuadMassHi28 256 524288 1 11257446 11257446 4585899041337020868685940 = 4585899041337020868685940
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_02 : SwNatBst Int := (NI 2124 468866653128081 (NI 2102 471364683926163 (NI 2091 482100459115789 (NI 2085 480530242863849 (NI 2082 482913563872250 (NI 2081 480938691197212 (NI 2080 478463079905301 EI EI) EI) (NI 2084 480213169029538 (NI 2083 480119808138409 EI EI) EI)) (NI 2088 479803136872121 (NI 2087 476991353382615 (NI 2086 482406028360188 EI EI) EI) (NI 2090 479529853504725 (NI 2089 477461888501576 EI EI) EI))) (NI 2097 475502078042995 (NI 2094 479439958463166 (NI 2093 475962288095400 (NI 2092 477380111065833 EI EI) EI) (NI 2096 474433772706530 (NI 2095 479321579539767 EI EI) EI)) (NI 2100 475548758390704 (NI 2099 477840981786207 (NI 2098 471417050356097 EI EI) EI) (NI 2101 475441100423966 EI EI)))) (NI 2113 476001100190261 (NI 2108 472558783135267 (NI 2105 477601380395334 (NI 2104 476102780269336 (NI 2103 478284870905124 EI EI) EI) (NI 2107 472896135525843 (NI 2106 474185901431411 EI EI) EI)) (NI 2111 471063008976274 (NI 2110 478449777422091 (NI 2109 476094560733282 EI EI) EI) (NI 2112 471316498754091 EI EI))) (NI 2119 466650291928243 (NI 2116 471944979509960 (NI 2115 469550600107950 (NI 2114 474190274544925 EI EI) EI) (NI 2118 474440917413878 (NI 2117 470907690322612 EI EI) EI)) (NI 2122 468449391619976 (NI 2121 472251721706970 (NI 2120 477763743992830 EI EI) EI) (NI 2123 474062913779933 EI EI))))) (NI 2146 464176437264111 (NI 2135 472170944205149 (NI 2130 471989341976419 (NI 2127 470563078165986 (NI 2126 467875295697454 (NI 2125 470351453948563 EI EI) EI) (NI 2129 470168366186429 (NI 2128 470285691731023 EI EI) EI)) (NI 2133 464124272868304 (NI 2132 469884763739358 (NI 2131 472375685417139 EI EI) EI) (NI 2134 472180879631146 EI EI))) (NI 2141 468478984912878 (NI 2138 467089097956815 (NI 2137 468449035354722 (NI 2136 467139675615174 EI EI) EI) (NI 2140 467459066023544 (NI 2139 464984378654556 EI EI) EI)) (NI 2144 464494899765475 (NI 2143 470393338857009 (NI 2142 464283531512936 EI EI) EI) (NI 2145 467444763935407 EI EI)))) (NI 2157 464680675506712 (NI 2152 466134131448977 (NI 2149 462315773729607 (NI 2148 467372292115922 (NI 2147 465098382737322 EI EI) EI) (NI 2151 465745627159319 (NI 2150 465878527576680 EI EI) EI)) (NI 2155 462734538591800 (NI 2154 459791230428302 (NI 2153 466633170907996 EI EI) EI) (NI 2156 464719165917193 EI EI))) (NI 2163 464830824128181 (NI 2160 462696295355258 (NI 2159 463968695850393 (NI 2158 463348163500208 EI EI) EI) (NI 2162 459519981952960 (NI 2161 464424264580049 EI EI) EI)) (NI 2166 459220243341494 (NI 2165 459209676419463 (NI 2164 465087764307520 EI EI) EI) (NI 2167 458589904133703 EI EI))))))
theorem inv128Tree_02_range : inv128Tree_02.checkRange 2080 88 = true := by decide +kernel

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

theorem inv128Tree_02_ok {k : Nat} {v : Int} (h : inv128Tree_02.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2124_ok (node_ok bin_2102_ok (node_ok bin_2091_ok (node_ok bin_2085_ok (node_ok bin_2082_ok (node_ok bin_2081_ok (node_ok bin_2080_ok empty_ok empty_ok) empty_ok) (node_ok bin_2084_ok (node_ok bin_2083_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2088_ok (node_ok bin_2087_ok (node_ok bin_2086_ok empty_ok empty_ok) empty_ok) (node_ok bin_2090_ok (node_ok bin_2089_ok empty_ok empty_ok) empty_ok))) (node_ok bin_2097_ok (node_ok bin_2094_ok (node_ok bin_2093_ok (node_ok bin_2092_ok empty_ok empty_ok) empty_ok) (node_ok bin_2096_ok (node_ok bin_2095_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2100_ok (node_ok bin_2099_ok (node_ok bin_2098_ok empty_ok empty_ok) empty_ok) (node_ok bin_2101_ok empty_ok empty_ok)))) (node_ok bin_2113_ok (node_ok bin_2108_ok (node_ok bin_2105_ok (node_ok bin_2104_ok (node_ok bin_2103_ok empty_ok empty_ok) empty_ok) (node_ok bin_2107_ok (node_ok bin_2106_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2111_ok (node_ok bin_2110_ok (node_ok bin_2109_ok empty_ok empty_ok) empty_ok) (node_ok bin_2112_ok empty_ok empty_ok))) (node_ok bin_2119_ok (node_ok bin_2116_ok (node_ok bin_2115_ok (node_ok bin_2114_ok empty_ok empty_ok) empty_ok) (node_ok bin_2118_ok (node_ok bin_2117_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2122_ok (node_ok bin_2121_ok (node_ok bin_2120_ok empty_ok empty_ok) empty_ok) (node_ok bin_2123_ok empty_ok empty_ok))))) (node_ok bin_2146_ok (node_ok bin_2135_ok (node_ok bin_2130_ok (node_ok bin_2127_ok (node_ok bin_2126_ok (node_ok bin_2125_ok empty_ok empty_ok) empty_ok) (node_ok bin_2129_ok (node_ok bin_2128_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2133_ok (node_ok bin_2132_ok (node_ok bin_2131_ok empty_ok empty_ok) empty_ok) (node_ok bin_2134_ok empty_ok empty_ok))) (node_ok bin_2141_ok (node_ok bin_2138_ok (node_ok bin_2137_ok (node_ok bin_2136_ok empty_ok empty_ok) empty_ok) (node_ok bin_2140_ok (node_ok bin_2139_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2144_ok (node_ok bin_2143_ok (node_ok bin_2142_ok empty_ok empty_ok) empty_ok) (node_ok bin_2145_ok empty_ok empty_ok)))) (node_ok bin_2157_ok (node_ok bin_2152_ok (node_ok bin_2149_ok (node_ok bin_2148_ok (node_ok bin_2147_ok empty_ok empty_ok) empty_ok) (node_ok bin_2151_ok (node_ok bin_2150_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2155_ok (node_ok bin_2154_ok (node_ok bin_2153_ok empty_ok empty_ok) empty_ok) (node_ok bin_2156_ok empty_ok empty_ok))) (node_ok bin_2163_ok (node_ok bin_2160_ok (node_ok bin_2159_ok (node_ok bin_2158_ok empty_ok empty_ok) empty_ok) (node_ok bin_2162_ok (node_ok bin_2161_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2166_ok (node_ok bin_2165_ok (node_ok bin_2164_ok empty_ok empty_ok) empty_ok) (node_ok bin_2167_ok empty_ok empty_ok)))))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
