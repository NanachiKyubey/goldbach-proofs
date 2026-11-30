import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2383_0 : evalQuadMassHi28Seg 512 60383583 473594 = 4196876107708223380132813 := by decide +kernel
private theorem bin_2383_ok : certInv128FromL 2383 ((eps128Val (2383 - 1) + 1) / 2) ((eps128Val 2383 + 1) / 2) = 419687610770823 := by
  have hL0 : (eps128Val (2383 - 1) + 1) / 2 = 60383583 := by decide +kernel
  have hL1 : (eps128Val 2383 + 1) / 2 = 60857177 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4196876107708223380132813) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 473594) (by decide +kernel) (by decide +kernel) seg_2383_0 ?_
  change runQuadMassHi28 512 524288 1 60857177 60857177 4196876107708223380132813 = 4196876107708223380132813
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2384_0 : evalQuadMassHi28Seg 512 60857177 477309 = 4188614851787453088942004 := by decide +kernel
private theorem bin_2384_ok : certInv128FromL 2384 ((eps128Val (2384 - 1) + 1) / 2) ((eps128Val 2384 + 1) / 2) = 418861485178746 := by
  have hL0 : (eps128Val (2384 - 1) + 1) / 2 = 60857177 := by decide +kernel
  have hL1 : (eps128Val 2384 + 1) / 2 = 61334486 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4188614851787453088942004) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 477309) (by decide +kernel) (by decide +kernel) seg_2384_0 ?_
  change runQuadMassHi28 512 524288 1 61334486 61334486 4188614851787453088942004 = 4188614851787453088942004
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2385_0 : evalQuadMassHi28Seg 512 61334486 481052 = 4201316622822708404572098 := by decide +kernel
private theorem bin_2385_ok : certInv128FromL 2385 ((eps128Val (2385 - 1) + 1) / 2) ((eps128Val 2385 + 1) / 2) = 420131662282271 := by
  have hL0 : (eps128Val (2385 - 1) + 1) / 2 = 61334486 := by decide +kernel
  have hL1 : (eps128Val 2385 + 1) / 2 = 61815538 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4201316622822708404572098) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 481052) (by decide +kernel) (by decide +kernel) seg_2385_0 ?_
  change runQuadMassHi28 512 524288 1 61815538 61815538 4201316622822708404572098 = 4201316622822708404572098
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2386_0 : evalQuadMassHi28Seg 512 61815538 484826 = 4195554665445578584818117 := by decide +kernel
private theorem bin_2386_ok : certInv128FromL 2386 ((eps128Val (2386 - 1) + 1) / 2) ((eps128Val 2386 + 1) / 2) = 419555466544558 := by
  have hL0 : (eps128Val (2386 - 1) + 1) / 2 = 61815538 := by decide +kernel
  have hL1 : (eps128Val 2386 + 1) / 2 = 62300364 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4195554665445578584818117) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 484826) (by decide +kernel) (by decide +kernel) seg_2386_0 ?_
  change runQuadMassHi28 512 524288 1 62300364 62300364 4195554665445578584818117 = 4195554665445578584818117
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2387_0 : evalQuadMassHi28Seg 512 62300364 488627 = 4190725920061711630341343 := by decide +kernel
private theorem bin_2387_ok : certInv128FromL 2387 ((eps128Val (2387 - 1) + 1) / 2) ((eps128Val 2387 + 1) / 2) = 419072592006172 := by
  have hL0 : (eps128Val (2387 - 1) + 1) / 2 = 62300364 := by decide +kernel
  have hL1 : (eps128Val 2387 + 1) / 2 = 62788991 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4190725920061711630341343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 488627) (by decide +kernel) (by decide +kernel) seg_2387_0 ?_
  change runQuadMassHi28 512 524288 1 62788991 62788991 4190725920061711630341343 = 4190725920061711630341343
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2388_0 : evalQuadMassHi28Seg 512 62788991 492461 = 4197212201156204817321938 := by decide +kernel
private theorem bin_2388_ok : certInv128FromL 2388 ((eps128Val (2388 - 1) + 1) / 2) ((eps128Val 2388 + 1) / 2) = 419721220115621 := by
  have hL0 : (eps128Val (2388 - 1) + 1) / 2 = 62788991 := by decide +kernel
  have hL1 : (eps128Val 2388 + 1) / 2 = 63281452 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4197212201156204817321938) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 492461) (by decide +kernel) (by decide +kernel) seg_2388_0 ?_
  change runQuadMassHi28 512 524288 1 63281452 63281452 4197212201156204817321938 = 4197212201156204817321938
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2389_0 : evalQuadMassHi28Seg 512 63281452 496322 = 4187207739269090518337724 := by decide +kernel
private theorem bin_2389_ok : certInv128FromL 2389 ((eps128Val (2389 - 1) + 1) / 2) ((eps128Val 2389 + 1) / 2) = 418720773926910 := by
  have hL0 : (eps128Val (2389 - 1) + 1) / 2 = 63281452 := by decide +kernel
  have hL1 : (eps128Val 2389 + 1) / 2 = 63777774 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4187207739269090518337724) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 496322) (by decide +kernel) (by decide +kernel) seg_2389_0 ?_
  change runQuadMassHi28 512 524288 1 63777774 63777774 4187207739269090518337724 = 4187207739269090518337724
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2390_0 : evalQuadMassHi28Seg 512 63777774 500215 = 4182177584441288512577923 := by decide +kernel
private theorem bin_2390_ok : certInv128FromL 2390 ((eps128Val (2390 - 1) + 1) / 2) ((eps128Val 2390 + 1) / 2) = 418217758444129 := by
  have hL0 : (eps128Val (2390 - 1) + 1) / 2 = 63777774 := by decide +kernel
  have hL1 : (eps128Val 2390 + 1) / 2 = 64277989 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4182177584441288512577923) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 500215) (by decide +kernel) (by decide +kernel) seg_2390_0 ?_
  change runQuadMassHi28 512 524288 1 64277989 64277989 4182177584441288512577923 = 4182177584441288512577923
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2391_0 : evalQuadMassHi28Seg 512 64277989 504139 = 4196383403625935480130248 := by decide +kernel
private theorem bin_2391_ok : certInv128FromL 2391 ((eps128Val (2391 - 1) + 1) / 2) ((eps128Val 2391 + 1) / 2) = 419638340362594 := by
  have hL0 : (eps128Val (2391 - 1) + 1) / 2 = 64277989 := by decide +kernel
  have hL1 : (eps128Val 2391 + 1) / 2 = 64782128 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4196383403625935480130248) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 504139) (by decide +kernel) (by decide +kernel) seg_2391_0 ?_
  change runQuadMassHi28 512 524288 1 64782128 64782128 4196383403625935480130248 = 4196383403625935480130248
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2392_0 : evalQuadMassHi28Seg 512 64782128 508092 = 4167940821871957614182381 := by decide +kernel
private theorem bin_2392_ok : certInv128FromL 2392 ((eps128Val (2392 - 1) + 1) / 2) ((eps128Val 2392 + 1) / 2) = 416794082187196 := by
  have hL0 : (eps128Val (2392 - 1) + 1) / 2 = 64782128 := by decide +kernel
  have hL1 : (eps128Val 2392 + 1) / 2 = 65290220 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4167940821871957614182381) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 508092) (by decide +kernel) (by decide +kernel) seg_2392_0 ?_
  change runQuadMassHi28 512 524288 1 65290220 65290220 4167940821871957614182381 = 4167940821871957614182381
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2393_0 : evalQuadMassHi28Seg 512 65290220 512078 = 4187548964566410748034182 := by decide +kernel
private theorem bin_2393_ok : certInv128FromL 2393 ((eps128Val (2393 - 1) + 1) / 2) ((eps128Val 2393 + 1) / 2) = 418754896456642 := by
  have hL0 : (eps128Val (2393 - 1) + 1) / 2 = 65290220 := by decide +kernel
  have hL1 : (eps128Val 2393 + 1) / 2 = 65802298 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4187548964566410748034182) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 512078) (by decide +kernel) (by decide +kernel) seg_2393_0 ?_
  change runQuadMassHi28 512 524288 1 65802298 65802298 4187548964566410748034182 = 4187548964566410748034182
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_12 : SwNatBst Int := (NI 2388 419721220115621 (NI 2385 420131662282271 (NI 2384 418861485178746 (NI 2383 419687610770823 EI EI) EI) (NI 2387 419072592006172 (NI 2386 419555466544558 EI EI) EI)) (NI 2391 419638340362594 (NI 2390 418217758444129 (NI 2389 418720773926910 EI EI) EI) (NI 2393 418754896456642 (NI 2392 416794082187196 EI EI) EI)))
theorem inv128Tree_12_range : inv128Tree_12.checkRange 2383 11 = true := by decide +kernel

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

theorem inv128Tree_12_ok {k : Nat} {v : Int} (h : inv128Tree_12.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2388_ok (node_ok bin_2385_ok (node_ok bin_2384_ok (node_ok bin_2383_ok empty_ok empty_ok) empty_ok) (node_ok bin_2387_ok (node_ok bin_2386_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2391_ok (node_ok bin_2390_ok (node_ok bin_2389_ok empty_ok empty_ok) empty_ok) (node_ok bin_2393_ok (node_ok bin_2392_ok empty_ok empty_ok) empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
