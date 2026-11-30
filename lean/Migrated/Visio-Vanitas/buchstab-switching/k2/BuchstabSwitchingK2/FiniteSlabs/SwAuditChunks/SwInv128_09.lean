import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2343_0 : evalQuadMassHi28Seg 512 44177573 346489 = 4262030614738075453824570 := by decide +kernel
private theorem bin_2343_ok : certInv128FromL 2343 ((eps128Val (2343 - 1) + 1) / 2) ((eps128Val 2343 + 1) / 2) = 426203061473808 := by
  have hL0 : (eps128Val (2343 - 1) + 1) / 2 = 44177573 := by decide +kernel
  have hL1 : (eps128Val 2343 + 1) / 2 = 44524062 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4262030614738075453824570) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 346489) (by decide +kernel) (by decide +kernel) seg_2343_0 ?_
  change runQuadMassHi28 512 524288 1 44524062 44524062 4262030614738075453824570 = 4262030614738075453824570
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2344_0 : evalQuadMassHi28Seg 512 44524062 349207 = 4251548893956267492173039 := by decide +kernel
private theorem bin_2344_ok : certInv128FromL 2344 ((eps128Val (2344 - 1) + 1) / 2) ((eps128Val 2344 + 1) / 2) = 425154889395627 := by
  have hL0 : (eps128Val (2344 - 1) + 1) / 2 = 44524062 := by decide +kernel
  have hL1 : (eps128Val 2344 + 1) / 2 = 44873269 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4251548893956267492173039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 349207) (by decide +kernel) (by decide +kernel) seg_2344_0 ?_
  change runQuadMassHi28 512 524288 1 44873269 44873269 4251548893956267492173039 = 4251548893956267492173039
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2345_0 : evalQuadMassHi28Seg 512 44873269 351945 = 4273542702311184121233512 := by decide +kernel
private theorem bin_2345_ok : certInv128FromL 2345 ((eps128Val (2345 - 1) + 1) / 2) ((eps128Val 2345 + 1) / 2) = 427354270231119 := by
  have hL0 : (eps128Val (2345 - 1) + 1) / 2 = 44873269 := by decide +kernel
  have hL1 : (eps128Val 2345 + 1) / 2 = 45225214 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4273542702311184121233512) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 351945) (by decide +kernel) (by decide +kernel) seg_2345_0 ?_
  change runQuadMassHi28 512 524288 1 45225214 45225214 4273542702311184121233512 = 4273542702311184121233512
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2346_0 : evalQuadMassHi28Seg 512 45225214 354706 = 4261025640558722227362465 := by decide +kernel
private theorem bin_2346_ok : certInv128FromL 2346 ((eps128Val (2346 - 1) + 1) / 2) ((eps128Val 2346 + 1) / 2) = 426102564055873 := by
  have hL0 : (eps128Val (2346 - 1) + 1) / 2 = 45225214 := by decide +kernel
  have hL1 : (eps128Val 2346 + 1) / 2 = 45579920 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4261025640558722227362465) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 354706) (by decide +kernel) (by decide +kernel) seg_2346_0 ?_
  change runQuadMassHi28 512 524288 1 45579920 45579920 4261025640558722227362465 = 4261025640558722227362465
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2347_0 : evalQuadMassHi28Seg 512 45579920 357487 = 4263744443935030464006323 := by decide +kernel
private theorem bin_2347_ok : certInv128FromL 2347 ((eps128Val (2347 - 1) + 1) / 2) ((eps128Val 2347 + 1) / 2) = 426374444393504 := by
  have hL0 : (eps128Val (2347 - 1) + 1) / 2 = 45579920 := by decide +kernel
  have hL1 : (eps128Val 2347 + 1) / 2 = 45937407 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4263744443935030464006323) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 357487) (by decide +kernel) (by decide +kernel) seg_2347_0 ?_
  change runQuadMassHi28 512 524288 1 45937407 45937407 4263744443935030464006323 = 4263744443935030464006323
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2348_0 : evalQuadMassHi28Seg 512 45937407 360292 = 4252769028218672581597798 := by decide +kernel
private theorem bin_2348_ok : certInv128FromL 2348 ((eps128Val (2348 - 1) + 1) / 2) ((eps128Val 2348 + 1) / 2) = 425276902821868 := by
  have hL0 : (eps128Val (2348 - 1) + 1) / 2 = 45937407 := by decide +kernel
  have hL1 : (eps128Val 2348 + 1) / 2 = 46297699 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4252769028218672581597798) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 360292) (by decide +kernel) (by decide +kernel) seg_2348_0 ?_
  change runQuadMassHi28 512 524288 1 46297699 46297699 4252769028218672581597798 = 4252769028218672581597798
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2349_0 : evalQuadMassHi28Seg 512 46297699 363117 = 4255939667171852526586468 := by decide +kernel
private theorem bin_2349_ok : certInv128FromL 2349 ((eps128Val (2349 - 1) + 1) / 2) ((eps128Val 2349 + 1) / 2) = 425593966717186 := by
  have hL0 : (eps128Val (2349 - 1) + 1) / 2 = 46297699 := by decide +kernel
  have hL1 : (eps128Val 2349 + 1) / 2 = 46660816 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4255939667171852526586468) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 363117) (by decide +kernel) (by decide +kernel) seg_2349_0 ?_
  change runQuadMassHi28 512 524288 1 46660816 46660816 4255939667171852526586468 = 4255939667171852526586468
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2350_0 : evalQuadMassHi28Seg 512 46660816 365966 = 4259701719117406249189296 := by decide +kernel
private theorem bin_2350_ok : certInv128FromL 2350 ((eps128Val (2350 - 1) + 1) / 2) ((eps128Val 2350 + 1) / 2) = 425970171911741 := by
  have hL0 : (eps128Val (2350 - 1) + 1) / 2 = 46660816 := by decide +kernel
  have hL1 : (eps128Val 2350 + 1) / 2 = 47026782 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4259701719117406249189296) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 365966) (by decide +kernel) (by decide +kernel) seg_2350_0 ?_
  change runQuadMassHi28 512 524288 1 47026782 47026782 4259701719117406249189296 = 4259701719117406249189296
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2351_0 : evalQuadMassHi28Seg 512 47026782 368835 = 4251772379076040997921564 := by decide +kernel
private theorem bin_2351_ok : certInv128FromL 2351 ((eps128Val (2351 - 1) + 1) / 2) ((eps128Val 2351 + 1) / 2) = 425177237907605 := by
  have hL0 : (eps128Val (2351 - 1) + 1) / 2 = 47026782 := by decide +kernel
  have hL1 : (eps128Val 2351 + 1) / 2 = 47395617 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4251772379076040997921564) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 368835) (by decide +kernel) (by decide +kernel) seg_2351_0 ?_
  change runQuadMassHi28 512 524288 1 47395617 47395617 4251772379076040997921564 = 4251772379076040997921564
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2352_0 : evalQuadMassHi28Seg 512 47395617 371729 = 4273345952926654282941413 := by decide +kernel
private theorem bin_2352_ok : certInv128FromL 2352 ((eps128Val (2352 - 1) + 1) / 2) ((eps128Val 2352 + 1) / 2) = 427334595292666 := by
  have hL0 : (eps128Val (2352 - 1) + 1) / 2 = 47395617 := by decide +kernel
  have hL1 : (eps128Val 2352 + 1) / 2 = 47767346 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4273345952926654282941413) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 371729) (by decide +kernel) (by decide +kernel) seg_2352_0 ?_
  change runQuadMassHi28 512 524288 1 47767346 47767346 4273345952926654282941413 = 4273345952926654282941413
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2353_0 : evalQuadMassHi28Seg 512 47767346 374644 = 4240894109932280243768465 := by decide +kernel
private theorem bin_2353_ok : certInv128FromL 2353 ((eps128Val (2353 - 1) + 1) / 2) ((eps128Val 2353 + 1) / 2) = 424089410993229 := by
  have hL0 : (eps128Val (2353 - 1) + 1) / 2 = 47767346 := by decide +kernel
  have hL1 : (eps128Val 2353 + 1) / 2 = 48141990 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4240894109932280243768465) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 374644) (by decide +kernel) (by decide +kernel) seg_2353_0 ?_
  change runQuadMassHi28 512 524288 1 48141990 48141990 4240894109932280243768465 = 4240894109932280243768465
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2354_0 : evalQuadMassHi28Seg 512 48141990 377582 = 4254136425378419250953828 := by decide +kernel
private theorem bin_2354_ok : certInv128FromL 2354 ((eps128Val (2354 - 1) + 1) / 2) ((eps128Val 2354 + 1) / 2) = 425413642537842 := by
  have hL0 : (eps128Val (2354 - 1) + 1) / 2 = 48141990 := by decide +kernel
  have hL1 : (eps128Val 2354 + 1) / 2 = 48519572 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4254136425378419250953828) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 377582) (by decide +kernel) (by decide +kernel) seg_2354_0 ?_
  change runQuadMassHi28 512 524288 1 48519572 48519572 4254136425378419250953828 = 4254136425378419250953828
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2355_0 : evalQuadMassHi28Seg 512 48519572 380544 = 4252112111259695337054914 := by decide +kernel
private theorem bin_2355_ok : certInv128FromL 2355 ((eps128Val (2355 - 1) + 1) / 2) ((eps128Val 2355 + 1) / 2) = 425211211125970 := by
  have hL0 : (eps128Val (2355 - 1) + 1) / 2 = 48519572 := by decide +kernel
  have hL1 : (eps128Val 2355 + 1) / 2 = 48900116 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4252112111259695337054914) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 380544) (by decide +kernel) (by decide +kernel) seg_2355_0 ?_
  change runQuadMassHi28 512 524288 1 48900116 48900116 4252112111259695337054914 = 4252112111259695337054914
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2356_0 : evalQuadMassHi28Seg 512 48900116 383528 = 4247648882390815737442469 := by decide +kernel
private theorem bin_2356_ok : certInv128FromL 2356 ((eps128Val (2356 - 1) + 1) / 2) ((eps128Val 2356 + 1) / 2) = 424764888239082 := by
  have hL0 : (eps128Val (2356 - 1) + 1) / 2 = 48900116 := by decide +kernel
  have hL1 : (eps128Val 2356 + 1) / 2 = 49283644 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4247648882390815737442469) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 383528) (by decide +kernel) (by decide +kernel) seg_2356_0 ?_
  change runQuadMassHi28 512 524288 1 49283644 49283644 4247648882390815737442469 = 4247648882390815737442469
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2357_0 : evalQuadMassHi28Seg 512 49283644 386536 = 4220370956309177282575058 := by decide +kernel
private theorem bin_2357_ok : certInv128FromL 2357 ((eps128Val (2357 - 1) + 1) / 2) ((eps128Val 2357 + 1) / 2) = 422037095630918 := by
  have hL0 : (eps128Val (2357 - 1) + 1) / 2 = 49283644 := by decide +kernel
  have hL1 : (eps128Val 2357 + 1) / 2 = 49670180 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4220370956309177282575058) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 386536) (by decide +kernel) (by decide +kernel) seg_2357_0 ?_
  change runQuadMassHi28 512 524288 1 49670180 49670180 4220370956309177282575058 = 4220370956309177282575058
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_09 : SwNatBst Int := (NI 2350 425970171911741 (NI 2346 426102564055873 (NI 2344 425154889395627 (NI 2343 426203061473808 EI EI) (NI 2345 427354270231119 EI EI)) (NI 2348 425276902821868 (NI 2347 426374444393504 EI EI) (NI 2349 425593966717186 EI EI))) (NI 2354 425413642537842 (NI 2352 427334595292666 (NI 2351 425177237907605 EI EI) (NI 2353 424089410993229 EI EI)) (NI 2356 424764888239082 (NI 2355 425211211125970 EI EI) (NI 2357 422037095630918 EI EI))))
theorem inv128Tree_09_range : inv128Tree_09.checkRange 2343 15 = true := by decide +kernel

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

theorem inv128Tree_09_ok {k : Nat} {v : Int} (h : inv128Tree_09.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2350_ok (node_ok bin_2346_ok (node_ok bin_2344_ok (node_ok bin_2343_ok empty_ok empty_ok) (node_ok bin_2345_ok empty_ok empty_ok)) (node_ok bin_2348_ok (node_ok bin_2347_ok empty_ok empty_ok) (node_ok bin_2349_ok empty_ok empty_ok))) (node_ok bin_2354_ok (node_ok bin_2352_ok (node_ok bin_2351_ok empty_ok empty_ok) (node_ok bin_2353_ok empty_ok empty_ok)) (node_ok bin_2356_ok (node_ok bin_2355_ok empty_ok empty_ok) (node_ok bin_2357_ok empty_ok empty_ok)))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
