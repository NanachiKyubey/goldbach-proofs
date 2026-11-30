import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2422_0 : evalQuadMassHi28Seg 512 81892283 524288 = 3372143387813084780138637 := by decide +kernel
private theorem seg_2422_1 : evalQuadMassHi28Seg 512 82416571 118001 = 753193046809760904296045 := by decide +kernel
private theorem bin_2422_ok : certInv128FromL 2422 ((eps128Val (2422 - 1) + 1) / 2) ((eps128Val 2422 + 1) / 2) = 412533643462285 := by
  have hL0 : (eps128Val (2422 - 1) + 1) / 2 = 81892283 := by decide +kernel
  have hL1 : (eps128Val 2422 + 1) / 2 = 82534572 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4125336434622845684434682) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2422_0 ?_
  refine runQuadMassHi28_step (W := 118001) (by decide +kernel) (by decide +kernel) seg_2422_1 ?_
  change runQuadMassHi28 512 524288 1 82534572 82534572 4125336434622845684434682 = 4125336434622845684434682
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2423_0 : evalQuadMassHi28Seg 512 82534572 524288 = 3336918133247682390162803 := by decide +kernel
private theorem seg_2423_1 : evalQuadMassHi28Seg 512 83058860 123039 = 785608153584916415698487 := by decide +kernel
private theorem bin_2423_ok : certInv128FromL 2423 ((eps128Val (2423 - 1) + 1) / 2) ((eps128Val 2423 + 1) / 2) = 412252628683260 := by
  have hL0 : (eps128Val (2423 - 1) + 1) / 2 = 82534572 := by decide +kernel
  have hL1 : (eps128Val 2423 + 1) / 2 = 83181899 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4122526286832598805861290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2423_0 ?_
  refine runQuadMassHi28_step (W := 123039) (by decide +kernel) (by decide +kernel) seg_2423_1 ?_
  change runQuadMassHi28 512 524288 1 83181899 83181899 4122526286832598805861290 = 4122526286832598805861290
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2424_0 : evalQuadMassHi28Seg 512 83181899 524288 = 3323860805198338150518712 := by decide +kernel
private theorem seg_2424_1 : evalQuadMassHi28Seg 512 83706187 128116 = 808580864844235392034880 := by decide +kernel
private theorem bin_2424_ok : certInv128FromL 2424 ((eps128Val (2424 - 1) + 1) / 2) ((eps128Val 2424 + 1) / 2) = 413244167004258 := by
  have hL0 : (eps128Val (2424 - 1) + 1) / 2 = 83181899 := by decide +kernel
  have hL1 : (eps128Val 2424 + 1) / 2 = 83834303 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4132441670042573542553592) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2424_0 ?_
  refine runQuadMassHi28_step (W := 128116) (by decide +kernel) (by decide +kernel) seg_2424_1 ?_
  change runQuadMassHi28 512 524288 1 83834303 83834303 4132441670042573542553592 = 4132441670042573542553592
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2425_0 : evalQuadMassHi28Seg 512 83834303 524288 = 3293899812308783679927307 := by decide +kernel
private theorem seg_2425_1 : evalQuadMassHi28Seg 512 84358591 133232 = 831385405368497692865986 := by decide +kernel
private theorem bin_2425_ok : certInv128FromL 2425 ((eps128Val (2425 - 1) + 1) / 2) ((eps128Val 2425 + 1) / 2) = 412528521767729 := by
  have hL0 : (eps128Val (2425 - 1) + 1) / 2 = 83834303 := by decide +kernel
  have hL1 : (eps128Val 2425 + 1) / 2 = 84491823 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4125285217677281372793293) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2425_0 ?_
  refine runQuadMassHi28_step (W := 133232) (by decide +kernel) (by decide +kernel) seg_2425_1 ?_
  change runQuadMassHi28 512 524288 1 84491823 84491823 4125285217677281372793293 = 4125285217677281372793293
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2426_0 : evalQuadMassHi28Seg 512 84491823 524288 = 3269783813683330136202618 := by decide +kernel
private theorem seg_2426_1 : evalQuadMassHi28Seg 512 85016111 138390 = 863194364066539016883514 := by decide +kernel
private theorem bin_2426_ok : certInv128FromL 2426 ((eps128Val (2426 - 1) + 1) / 2) ((eps128Val 2426 + 1) / 2) = 413297817774987 := by
  have hL0 : (eps128Val (2426 - 1) + 1) / 2 = 84491823 := by decide +kernel
  have hL1 : (eps128Val 2426 + 1) / 2 = 85154501 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4132978177749869153086132) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2426_0 ?_
  refine runQuadMassHi28_step (W := 138390) (by decide +kernel) (by decide +kernel) seg_2426_1 ?_
  change runQuadMassHi28 512 524288 1 85154501 85154501 4132978177749869153086132 = 4132978177749869153086132
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2427_0 : evalQuadMassHi28Seg 512 85154501 524288 = 3239291752113537549388204 := by decide +kernel
private theorem seg_2427_1 : evalQuadMassHi28Seg 512 85678789 143587 = 881979843615313944853470 := by decide +kernel
private theorem bin_2427_ok : certInv128FromL 2427 ((eps128Val (2427 - 1) + 1) / 2) ((eps128Val 2427 + 1) / 2) = 412127159572886 := by
  have hL0 : (eps128Val (2427 - 1) + 1) / 2 = 85154501 := by decide +kernel
  have hL1 : (eps128Val 2427 + 1) / 2 = 85822376 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4121271595728851494241674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2427_0 ?_
  refine runQuadMassHi28_step (W := 143587) (by decide +kernel) (by decide +kernel) seg_2427_1 ?_
  change runQuadMassHi28 512 524288 1 85822376 85822376 4121271595728851494241674 = 4121271595728851494241674
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2428_0 : evalQuadMassHi28Seg 512 85822376 524288 = 3213951874589613725512553 := by decide +kernel
private theorem seg_2428_1 : evalQuadMassHi28Seg 512 86346664 148825 = 902906838175406021557398 := by decide +kernel
private theorem bin_2428_ok : certInv128FromL 2428 ((eps128Val (2428 - 1) + 1) / 2) ((eps128Val 2428 + 1) / 2) = 411685871276502 := by
  have hL0 : (eps128Val (2428 - 1) + 1) / 2 = 85822376 := by decide +kernel
  have hL1 : (eps128Val 2428 + 1) / 2 = 86495489 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4116858712765019747069951) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2428_0 ?_
  refine runQuadMassHi28_step (W := 148825) (by decide +kernel) (by decide +kernel) seg_2428_1 ?_
  change runQuadMassHi28 512 524288 1 86495489 86495489 4116858712765019747069951 = 4116858712765019747069951
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2429_0 : evalQuadMassHi28Seg 512 86495489 524288 = 3192654693447334762034677 := by decide +kernel
private theorem seg_2429_1 : evalQuadMassHi28Seg 512 87019777 154104 = 933387019149505968360195 := by decide +kernel
private theorem bin_2429_ok : certInv128FromL 2429 ((eps128Val (2429 - 1) + 1) / 2) ((eps128Val 2429 + 1) / 2) = 412604171259685 := by
  have hL0 : (eps128Val (2429 - 1) + 1) / 2 = 86495489 := by decide +kernel
  have hL1 : (eps128Val 2429 + 1) / 2 = 87173881 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4126041712596840730394872) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2429_0 ?_
  refine runQuadMassHi28_step (W := 154104) (by decide +kernel) (by decide +kernel) seg_2429_1 ?_
  change runQuadMassHi28 512 524288 1 87173881 87173881 4126041712596840730394872 = 4126041712596840730394872
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2430_0 : evalQuadMassHi28Seg 512 87173881 524288 = 3157376429938873144679344 := by decide +kernel
private theorem seg_2430_1 : evalQuadMassHi28Seg 512 87698169 159426 = 958558329719851879236024 := by decide +kernel
private theorem bin_2430_ok : certInv128FromL 2430 ((eps128Val (2430 - 1) + 1) / 2) ((eps128Val 2430 + 1) / 2) = 411593475965873 := by
  have hL0 : (eps128Val (2430 - 1) + 1) / 2 = 87173881 := by decide +kernel
  have hL1 : (eps128Val 2430 + 1) / 2 = 87857595 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4115934759658725023915368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2430_0 ?_
  refine runQuadMassHi28_step (W := 159426) (by decide +kernel) (by decide +kernel) seg_2430_1 ?_
  change runQuadMassHi28 512 524288 1 87857595 87857595 4115934759658725023915368 = 4115934759658725023915368
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2431_0 : evalQuadMassHi28Seg 512 87857595 524288 = 3132333643487595759699388 := by decide +kernel
private theorem seg_2431_1 : evalQuadMassHi28Seg 512 88381883 164787 = 985313629573334255250337 := by decide +kernel
private theorem bin_2431_ok : certInv128FromL 2431 ((eps128Val (2431 - 1) + 1) / 2) ((eps128Val 2431 + 1) / 2) = 411764727306094 := by
  have hL0 : (eps128Val (2431 - 1) + 1) / 2 = 87857595 := by decide +kernel
  have hL1 : (eps128Val 2431 + 1) / 2 = 88546670 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4117647273060930014949725) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2431_0 ?_
  refine runQuadMassHi28_step (W := 164787) (by decide +kernel) (by decide +kernel) seg_2431_1 ?_
  change runQuadMassHi28 512 524288 1 88546670 88546670 4117647273060930014949725 = 4117647273060930014949725
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2432_0 : evalQuadMassHi28Seg 512 88546670 524288 = 3114550386697778466224506 := by decide +kernel
private theorem seg_2432_1 : evalQuadMassHi28Seg 512 89070958 170192 = 999037375977694542122864 := by decide +kernel
private theorem bin_2432_ok : certInv128FromL 2432 ((eps128Val (2432 - 1) + 1) / 2) ((eps128Val 2432 + 1) / 2) = 411358776267548 := by
  have hL0 : (eps128Val (2432 - 1) + 1) / 2 = 88546670 := by decide +kernel
  have hL1 : (eps128Val 2432 + 1) / 2 = 89241150 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4113587762675473008347370) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2432_0 ?_
  refine runQuadMassHi28_step (W := 170192) (by decide +kernel) (by decide +kernel) seg_2432_1 ?_
  change runQuadMassHi28 512 524288 1 89241150 89241150 4113587762675473008347370 = 4113587762675473008347370
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_16 : SwNatBst Int := (NI 2427 412127159572886 (NI 2424 413244167004258 (NI 2423 412252628683260 (NI 2422 412533643462285 EI EI) EI) (NI 2426 413297817774987 (NI 2425 412528521767729 EI EI) EI)) (NI 2430 411593475965873 (NI 2429 412604171259685 (NI 2428 411685871276502 EI EI) EI) (NI 2432 411358776267548 (NI 2431 411764727306094 EI EI) EI)))
theorem inv128Tree_16_range : inv128Tree_16.checkRange 2422 11 = true := by decide +kernel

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

theorem inv128Tree_16_ok {k : Nat} {v : Int} (h : inv128Tree_16.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2427_ok (node_ok bin_2424_ok (node_ok bin_2423_ok (node_ok bin_2422_ok empty_ok empty_ok) empty_ok) (node_ok bin_2426_ok (node_ok bin_2425_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2430_ok (node_ok bin_2429_ok (node_ok bin_2428_ok empty_ok empty_ok) empty_ok) (node_ok bin_2432_ok (node_ok bin_2431_ok empty_ok empty_ok) empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
