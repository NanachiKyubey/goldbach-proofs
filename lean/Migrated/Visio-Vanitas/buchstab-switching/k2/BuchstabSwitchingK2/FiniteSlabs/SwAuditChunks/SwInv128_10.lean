import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2358_0 : evalQuadMassHi28Seg 512 49670180 389568 = 4248299927961404543834030 := by decide +kernel
private theorem bin_2358_ok : certInv128FromL 2358 ((eps128Val (2358 - 1) + 1) / 2) ((eps128Val 2358 + 1) / 2) = 424829992796141 := by
  have hL0 : (eps128Val (2358 - 1) + 1) / 2 = 49670180 := by decide +kernel
  have hL1 : (eps128Val 2358 + 1) / 2 = 50059748 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4248299927961404543834030) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 389568) (by decide +kernel) (by decide +kernel) seg_2358_0 ?_
  change runQuadMassHi28 512 524288 1 50059748 50059748 4248299927961404543834030 = 4248299927961404543834030
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2359_0 : evalQuadMassHi28Seg 512 50059748 392624 = 4229086028026427844618380 := by decide +kernel
private theorem bin_2359_ok : certInv128FromL 2359 ((eps128Val (2359 - 1) + 1) / 2) ((eps128Val 2359 + 1) / 2) = 422908602802643 := by
  have hL0 : (eps128Val (2359 - 1) + 1) / 2 = 50059748 := by decide +kernel
  have hL1 : (eps128Val 2359 + 1) / 2 = 50452372 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4229086028026427844618380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 392624) (by decide +kernel) (by decide +kernel) seg_2359_0 ?_
  change runQuadMassHi28 512 524288 1 50452372 50452372 4229086028026427844618380 = 4229086028026427844618380
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2360_0 : evalQuadMassHi28Seg 512 50452372 395703 = 4247124584156786694497792 := by decide +kernel
private theorem bin_2360_ok : certInv128FromL 2360 ((eps128Val (2360 - 1) + 1) / 2) ((eps128Val 2360 + 1) / 2) = 424712458415679 := by
  have hL0 : (eps128Val (2360 - 1) + 1) / 2 = 50452372 := by decide +kernel
  have hL1 : (eps128Val 2360 + 1) / 2 = 50848075 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4247124584156786694497792) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 395703) (by decide +kernel) (by decide +kernel) seg_2360_0 ?_
  change runQuadMassHi28 512 524288 1 50848075 50848075 4247124584156786694497792 = 4247124584156786694497792
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2361_0 : evalQuadMassHi28Seg 512 50848075 398806 = 4252217466330355892740145 := by decide +kernel
private theorem bin_2361_ok : certInv128FromL 2361 ((eps128Val (2361 - 1) + 1) / 2) ((eps128Val 2361 + 1) / 2) = 425221746633036 := by
  have hL0 : (eps128Val (2361 - 1) + 1) / 2 = 50848075 := by decide +kernel
  have hL1 : (eps128Val 2361 + 1) / 2 = 51246881 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4252217466330355892740145) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 398806) (by decide +kernel) (by decide +kernel) seg_2361_0 ?_
  change runQuadMassHi28 512 524288 1 51246881 51246881 4252217466330355892740145 = 4252217466330355892740145
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2362_0 : evalQuadMassHi28Seg 512 51246881 401934 = 4229451237080824105707673 := by decide +kernel
private theorem bin_2362_ok : certInv128FromL 2362 ((eps128Val (2362 - 1) + 1) / 2) ((eps128Val 2362 + 1) / 2) = 422945123708083 := by
  have hL0 : (eps128Val (2362 - 1) + 1) / 2 = 51246881 := by decide +kernel
  have hL1 : (eps128Val 2362 + 1) / 2 = 51648815 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4229451237080824105707673) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 401934) (by decide +kernel) (by decide +kernel) seg_2362_0 ?_
  change runQuadMassHi28 512 524288 1 51648815 51648815 4229451237080824105707673 = 4229451237080824105707673
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2363_0 : evalQuadMassHi28Seg 512 51648815 405087 = 4237404394712641975326785 := by decide +kernel
private theorem bin_2363_ok : certInv128FromL 2363 ((eps128Val (2363 - 1) + 1) / 2) ((eps128Val 2363 + 1) / 2) = 423740439471265 := by
  have hL0 : (eps128Val (2363 - 1) + 1) / 2 = 51648815 := by decide +kernel
  have hL1 : (eps128Val 2363 + 1) / 2 = 52053902 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4237404394712641975326785) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 405087) (by decide +kernel) (by decide +kernel) seg_2363_0 ?_
  change runQuadMassHi28 512 524288 1 52053902 52053902 4237404394712641975326785 = 4237404394712641975326785
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2364_0 : evalQuadMassHi28Seg 512 52053902 408264 = 4234334105154385841761941 := by decide +kernel
private theorem bin_2364_ok : certInv128FromL 2364 ((eps128Val (2364 - 1) + 1) / 2) ((eps128Val 2364 + 1) / 2) = 423433410515439 := by
  have hL0 : (eps128Val (2364 - 1) + 1) / 2 = 52053902 := by decide +kernel
  have hL1 : (eps128Val 2364 + 1) / 2 = 52462166 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4234334105154385841761941) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 408264) (by decide +kernel) (by decide +kernel) seg_2364_0 ?_
  change runQuadMassHi28 512 524288 1 52462166 52462166 4234334105154385841761941 = 4234334105154385841761941
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2365_0 : evalQuadMassHi28Seg 512 52462166 411466 = 4226700216655035893984817 := by decide +kernel
private theorem bin_2365_ok : certInv128FromL 2365 ((eps128Val (2365 - 1) + 1) / 2) ((eps128Val 2365 + 1) / 2) = 422670021665504 := by
  have hL0 : (eps128Val (2365 - 1) + 1) / 2 = 52462166 := by decide +kernel
  have hL1 : (eps128Val 2365 + 1) / 2 = 52873632 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4226700216655035893984817) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 411466) (by decide +kernel) (by decide +kernel) seg_2365_0 ?_
  change runQuadMassHi28 512 524288 1 52873632 52873632 4226700216655035893984817 = 4226700216655035893984817
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2366_0 : evalQuadMassHi28Seg 512 52873632 414693 = 4226091916336098585672356 := by decide +kernel
private theorem bin_2366_ok : certInv128FromL 2366 ((eps128Val (2366 - 1) + 1) / 2) ((eps128Val 2366 + 1) / 2) = 422609191633610 := by
  have hL0 : (eps128Val (2366 - 1) + 1) / 2 = 52873632 := by decide +kernel
  have hL1 : (eps128Val 2366 + 1) / 2 = 53288325 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4226091916336098585672356) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 414693) (by decide +kernel) (by decide +kernel) seg_2366_0 ?_
  change runQuadMassHi28 512 524288 1 53288325 53288325 4226091916336098585672356 = 4226091916336098585672356
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2367_0 : evalQuadMassHi28Seg 512 53288325 417945 = 4229271346855366182932863 := by decide +kernel
private theorem bin_2367_ok : certInv128FromL 2367 ((eps128Val (2367 - 1) + 1) / 2) ((eps128Val 2367 + 1) / 2) = 422927134685537 := by
  have hL0 : (eps128Val (2367 - 1) + 1) / 2 = 53288325 := by decide +kernel
  have hL1 : (eps128Val 2367 + 1) / 2 = 53706270 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4229271346855366182932863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 417945) (by decide +kernel) (by decide +kernel) seg_2367_0 ?_
  change runQuadMassHi28 512 524288 1 53706270 53706270 4229271346855366182932863 = 4229271346855366182932863
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2368_0 : evalQuadMassHi28Seg 512 53706270 421224 = 4224301554248372897472152 := by decide +kernel
private theorem bin_2368_ok : certInv128FromL 2368 ((eps128Val (2368 - 1) + 1) / 2) ((eps128Val 2368 + 1) / 2) = 422430155424838 := by
  have hL0 : (eps128Val (2368 - 1) + 1) / 2 = 53706270 := by decide +kernel
  have hL1 : (eps128Val 2368 + 1) / 2 = 54127494 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4224301554248372897472152) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 421224) (by decide +kernel) (by decide +kernel) seg_2368_0 ?_
  change runQuadMassHi28 512 524288 1 54127494 54127494 4224301554248372897472152 = 4224301554248372897472152
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2369_0 : evalQuadMassHi28Seg 512 54127494 424527 = 4232146877675239013895118 := by decide +kernel
private theorem bin_2369_ok : certInv128FromL 2369 ((eps128Val (2369 - 1) + 1) / 2) ((eps128Val 2369 + 1) / 2) = 423214687767524 := by
  have hL0 : (eps128Val (2369 - 1) + 1) / 2 = 54127494 := by decide +kernel
  have hL1 : (eps128Val 2369 + 1) / 2 = 54552021 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4232146877675239013895118) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 424527) (by decide +kernel) (by decide +kernel) seg_2369_0 ?_
  change runQuadMassHi28 512 524288 1 54552021 54552021 4232146877675239013895118 = 4232146877675239013895118
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2370_0 : evalQuadMassHi28Seg 512 54552021 427857 = 4230932202718444711024869 := by decide +kernel
private theorem bin_2370_ok : certInv128FromL 2370 ((eps128Val (2370 - 1) + 1) / 2) ((eps128Val 2370 + 1) / 2) = 423093220271845 := by
  have hL0 : (eps128Val (2370 - 1) + 1) / 2 = 54552021 := by decide +kernel
  have hL1 : (eps128Val 2370 + 1) / 2 = 54979878 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4230932202718444711024869) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 427857) (by decide +kernel) (by decide +kernel) seg_2370_0 ?_
  change runQuadMassHi28 512 524288 1 54979878 54979878 4230932202718444711024869 = 4230932202718444711024869
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_10 : SwNatBst Int := (NI 2364 423433410515439 (NI 2361 425221746633036 (NI 2359 422908602802643 (NI 2358 424829992796141 EI EI) (NI 2360 424712458415679 EI EI)) (NI 2363 423740439471265 (NI 2362 422945123708083 EI EI) EI)) (NI 2368 422430155424838 (NI 2366 422609191633610 (NI 2365 422670021665504 EI EI) (NI 2367 422927134685537 EI EI)) (NI 2370 423093220271845 (NI 2369 423214687767524 EI EI) EI)))
theorem inv128Tree_10_range : inv128Tree_10.checkRange 2358 13 = true := by decide +kernel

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

theorem inv128Tree_10_ok {k : Nat} {v : Int} (h : inv128Tree_10.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2364_ok (node_ok bin_2361_ok (node_ok bin_2359_ok (node_ok bin_2358_ok empty_ok empty_ok) (node_ok bin_2360_ok empty_ok empty_ok)) (node_ok bin_2363_ok (node_ok bin_2362_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2368_ok (node_ok bin_2366_ok (node_ok bin_2365_ok empty_ok empty_ok) (node_ok bin_2367_ok empty_ok empty_ok)) (node_ok bin_2370_ok (node_ok bin_2369_ok empty_ok empty_ok) empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
