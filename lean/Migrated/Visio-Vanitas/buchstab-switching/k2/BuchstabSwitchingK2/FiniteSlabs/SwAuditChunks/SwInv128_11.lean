import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2371_0 : evalQuadMassHi28Seg 512 54979878 431212 = 4205632720664235012547593 := by decide +kernel
private theorem bin_2371_ok : certInv128FromL 2371 ((eps128Val (2371 - 1) + 1) / 2) ((eps128Val 2371 + 1) / 2) = 420563272066424 := by
  have hL0 : (eps128Val (2371 - 1) + 1) / 2 = 54979878 := by decide +kernel
  have hL1 : (eps128Val 2371 + 1) / 2 = 55411090 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4205632720664235012547593) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 431212) (by decide +kernel) (by decide +kernel) seg_2371_0 ?_
  change runQuadMassHi28 512 524288 1 55411090 55411090 4205632720664235012547593 = 4205632720664235012547593
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2372_0 : evalQuadMassHi28Seg 512 55411090 434595 = 4208164850231017563689527 := by decide +kernel
private theorem bin_2372_ok : certInv128FromL 2372 ((eps128Val (2372 - 1) + 1) / 2) ((eps128Val 2372 + 1) / 2) = 420816485023102 := by
  have hL0 : (eps128Val (2372 - 1) + 1) / 2 = 55411090 := by decide +kernel
  have hL1 : (eps128Val 2372 + 1) / 2 = 55845685 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4208164850231017563689527) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 434595) (by decide +kernel) (by decide +kernel) seg_2372_0 ?_
  change runQuadMassHi28 512 524288 1 55845685 55845685 4208164850231017563689527 = 4208164850231017563689527
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2373_0 : evalQuadMassHi28Seg 512 55845685 438003 = 4222672654636862278544284 := by decide +kernel
private theorem bin_2373_ok : certInv128FromL 2373 ((eps128Val (2373 - 1) + 1) / 2) ((eps128Val 2373 + 1) / 2) = 422267265463687 := by
  have hL0 : (eps128Val (2373 - 1) + 1) / 2 = 55845685 := by decide +kernel
  have hL1 : (eps128Val 2373 + 1) / 2 = 56283688 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4222672654636862278544284) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 438003) (by decide +kernel) (by decide +kernel) seg_2373_0 ?_
  change runQuadMassHi28 512 524288 1 56283688 56283688 4222672654636862278544284 = 4222672654636862278544284
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2374_0 : evalQuadMassHi28Seg 512 56283688 441439 = 4215017044473676028704870 := by decide +kernel
private theorem bin_2374_ok : certInv128FromL 2374 ((eps128Val (2374 - 1) + 1) / 2) ((eps128Val 2374 + 1) / 2) = 421501704447368 := by
  have hL0 : (eps128Val (2374 - 1) + 1) / 2 = 56283688 := by decide +kernel
  have hL1 : (eps128Val 2374 + 1) / 2 = 56725127 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4215017044473676028704870) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 441439) (by decide +kernel) (by decide +kernel) seg_2374_0 ?_
  change runQuadMassHi28 512 524288 1 56725127 56725127 4215017044473676028704870 = 4215017044473676028704870
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2375_0 : evalQuadMassHi28Seg 512 56725127 444900 = 4204206955361257233720271 := by decide +kernel
private theorem bin_2375_ok : certInv128FromL 2375 ((eps128Val (2375 - 1) + 1) / 2) ((eps128Val 2375 + 1) / 2) = 420420695536126 := by
  have hL0 : (eps128Val (2375 - 1) + 1) / 2 = 56725127 := by decide +kernel
  have hL1 : (eps128Val 2375 + 1) / 2 = 57170027 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4204206955361257233720271) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 444900) (by decide +kernel) (by decide +kernel) seg_2375_0 ?_
  change runQuadMassHi28 512 524288 1 57170027 57170027 4204206955361257233720271 = 4204206955361257233720271
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2376_0 : evalQuadMassHi28Seg 512 57170027 448390 = 4200756468518460838884100 := by decide +kernel
private theorem bin_2376_ok : certInv128FromL 2376 ((eps128Val (2376 - 1) + 1) / 2) ((eps128Val 2376 + 1) / 2) = 420075646851847 := by
  have hL0 : (eps128Val (2376 - 1) + 1) / 2 = 57170027 := by decide +kernel
  have hL1 : (eps128Val 2376 + 1) / 2 = 57618417 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4200756468518460838884100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 448390) (by decide +kernel) (by decide +kernel) seg_2376_0 ?_
  change runQuadMassHi28 512 524288 1 57618417 57618417 4200756468518460838884100 = 4200756468518460838884100
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2377_0 : evalQuadMassHi28Seg 512 57618417 451907 = 4213693564220933365063091 := by decide +kernel
private theorem bin_2377_ok : certInv128FromL 2377 ((eps128Val (2377 - 1) + 1) / 2) ((eps128Val 2377 + 1) / 2) = 421369356422094 := by
  have hL0 : (eps128Val (2377 - 1) + 1) / 2 = 57618417 := by decide +kernel
  have hL1 : (eps128Val 2377 + 1) / 2 = 58070324 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4213693564220933365063091) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 451907) (by decide +kernel) (by decide +kernel) seg_2377_0 ?_
  change runQuadMassHi28 512 524288 1 58070324 58070324 4213693564220933365063091 = 4213693564220933365063091
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2378_0 : evalQuadMassHi28Seg 512 58070324 455451 = 4203164623756665450278282 := by decide +kernel
private theorem bin_2378_ok : certInv128FromL 2378 ((eps128Val (2378 - 1) + 1) / 2) ((eps128Val 2378 + 1) / 2) = 420316462375667 := by
  have hL0 : (eps128Val (2378 - 1) + 1) / 2 = 58070324 := by decide +kernel
  have hL1 : (eps128Val 2378 + 1) / 2 = 58525775 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4203164623756665450278282) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 455451) (by decide +kernel) (by decide +kernel) seg_2378_0 ?_
  change runQuadMassHi28 512 524288 1 58525775 58525775 4203164623756665450278282 = 4203164623756665450278282
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2379_0 : evalQuadMassHi28Seg 512 58525775 459024 = 4203884669941816450240772 := by decide +kernel
private theorem bin_2379_ok : certInv128FromL 2379 ((eps128Val (2379 - 1) + 1) / 2) ((eps128Val 2379 + 1) / 2) = 420388466994182 := by
  have hL0 : (eps128Val (2379 - 1) + 1) / 2 = 58525775 := by decide +kernel
  have hL1 : (eps128Val 2379 + 1) / 2 = 58984799 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4203884669941816450240772) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 459024) (by decide +kernel) (by decide +kernel) seg_2379_0 ?_
  change runQuadMassHi28 512 524288 1 58984799 58984799 4203884669941816450240772 = 4203884669941816450240772
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2380_0 : evalQuadMassHi28Seg 512 58984799 462623 = 4196610748886616343630783 := by decide +kernel
private theorem bin_2380_ok : certInv128FromL 2380 ((eps128Val (2380 - 1) + 1) / 2) ((eps128Val 2380 + 1) / 2) = 419661074888662 := by
  have hL0 : (eps128Val (2380 - 1) + 1) / 2 = 58984799 := by decide +kernel
  have hL1 : (eps128Val 2380 + 1) / 2 = 59447422 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4196610748886616343630783) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 462623) (by decide +kernel) (by decide +kernel) seg_2380_0 ?_
  change runQuadMassHi28 512 524288 1 59447422 59447422 4196610748886616343630783 = 4196610748886616343630783
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2381_0 : evalQuadMassHi28Seg 512 59447422 466252 = 4186785278694456275679393 := by decide +kernel
private theorem bin_2381_ok : certInv128FromL 2381 ((eps128Val (2381 - 1) + 1) / 2) ((eps128Val 2381 + 1) / 2) = 418678527869446 := by
  have hL0 : (eps128Val (2381 - 1) + 1) / 2 = 59447422 := by decide +kernel
  have hL1 : (eps128Val 2381 + 1) / 2 = 59913674 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4186785278694456275679393) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 466252) (by decide +kernel) (by decide +kernel) seg_2381_0 ?_
  change runQuadMassHi28 512 524288 1 59913674 59913674 4186785278694456275679393 = 4186785278694456275679393
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2382_0 : evalQuadMassHi28Seg 512 59913674 469909 = 4199589231246857012028315 := by decide +kernel
private theorem bin_2382_ok : certInv128FromL 2382 ((eps128Val (2382 - 1) + 1) / 2) ((eps128Val 2382 + 1) / 2) = 419958923124686 := by
  have hL0 : (eps128Val (2382 - 1) + 1) / 2 = 59913674 := by decide +kernel
  have hL1 : (eps128Val 2382 + 1) / 2 = 60383583 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4199589231246857012028315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 469909) (by decide +kernel) (by decide +kernel) seg_2382_0 ?_
  change runQuadMassHi28 512 524288 1 60383583 60383583 4199589231246857012028315 = 4199589231246857012028315
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_11 : SwNatBst Int := (NI 2377 421369356422094 (NI 2374 421501704447368 (NI 2372 420816485023102 (NI 2371 420563272066424 EI EI) (NI 2373 422267265463687 EI EI)) (NI 2376 420075646851847 (NI 2375 420420695536126 EI EI) EI)) (NI 2380 419661074888662 (NI 2379 420388466994182 (NI 2378 420316462375667 EI EI) EI) (NI 2382 419958923124686 (NI 2381 418678527869446 EI EI) EI)))
theorem inv128Tree_11_range : inv128Tree_11.checkRange 2371 12 = true := by decide +kernel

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

theorem inv128Tree_11_ok {k : Nat} {v : Int} (h : inv128Tree_11.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2377_ok (node_ok bin_2374_ok (node_ok bin_2372_ok (node_ok bin_2371_ok empty_ok empty_ok) (node_ok bin_2373_ok empty_ok empty_ok)) (node_ok bin_2376_ok (node_ok bin_2375_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2380_ok (node_ok bin_2379_ok (node_ok bin_2378_ok empty_ok empty_ok) empty_ok) (node_ok bin_2382_ok (node_ok bin_2381_ok empty_ok empty_ok) empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
