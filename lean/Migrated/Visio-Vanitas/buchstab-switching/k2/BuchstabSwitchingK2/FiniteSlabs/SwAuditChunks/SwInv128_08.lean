import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2326_0 : evalQuadMassHi28Seg 512 38683175 303396 = 4292652758141174197212916 := by decide +kernel
private theorem bin_2326_ok : certInv128FromL 2326 ((eps128Val (2326 - 1) + 1) / 2) ((eps128Val 2326 + 1) / 2) = 429265275814118 := by
  have hL0 : (eps128Val (2326 - 1) + 1) / 2 = 38683175 := by decide +kernel
  have hL1 : (eps128Val 2326 + 1) / 2 = 38986571 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4292652758141174197212916) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 303396) (by decide +kernel) (by decide +kernel) seg_2326_0 ?_
  change runQuadMassHi28 512 524288 1 38986571 38986571 4292652758141174197212916 = 4292652758141174197212916
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2327_0 : evalQuadMassHi28Seg 512 38986571 305776 = 4290186517759030062102899 := by decide +kernel
private theorem bin_2327_ok : certInv128FromL 2327 ((eps128Val (2327 - 1) + 1) / 2) ((eps128Val 2327 + 1) / 2) = 429018651775904 := by
  have hL0 : (eps128Val (2327 - 1) + 1) / 2 = 38986571 := by decide +kernel
  have hL1 : (eps128Val 2327 + 1) / 2 = 39292347 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4290186517759030062102899) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 305776) (by decide +kernel) (by decide +kernel) seg_2327_0 ?_
  change runQuadMassHi28 512 524288 1 39292347 39292347 4290186517759030062102899 = 4290186517759030062102899
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2328_0 : evalQuadMassHi28Seg 512 39292347 308173 = 4293047059061593726328112 := by decide +kernel
private theorem bin_2328_ok : certInv128FromL 2328 ((eps128Val (2328 - 1) + 1) / 2) ((eps128Val 2328 + 1) / 2) = 429304705906160 := by
  have hL0 : (eps128Val (2328 - 1) + 1) / 2 = 39292347 := by decide +kernel
  have hL1 : (eps128Val 2328 + 1) / 2 = 39600520 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4293047059061593726328112) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 308173) (by decide +kernel) (by decide +kernel) seg_2328_0 ?_
  change runQuadMassHi28 512 524288 1 39600520 39600520 4293047059061593726328112 = 4293047059061593726328112
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2329_0 : evalQuadMassHi28Seg 512 39600520 310591 = 4290462554811580214342436 := by decide +kernel
private theorem bin_2329_ok : certInv128FromL 2329 ((eps128Val (2329 - 1) + 1) / 2) ((eps128Val 2329 + 1) / 2) = 429046255481159 := by
  have hL0 : (eps128Val (2329 - 1) + 1) / 2 = 39600520 := by decide +kernel
  have hL1 : (eps128Val 2329 + 1) / 2 = 39911111 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4290462554811580214342436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 310591) (by decide +kernel) (by decide +kernel) seg_2329_0 ?_
  change runQuadMassHi28 512 524288 1 39911111 39911111 4290462554811580214342436 = 4290462554811580214342436
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2330_0 : evalQuadMassHi28Seg 512 39911111 313027 = 4291369000263288589824594 := by decide +kernel
private theorem bin_2330_ok : certInv128FromL 2330 ((eps128Val (2330 - 1) + 1) / 2) ((eps128Val 2330 + 1) / 2) = 429136900026329 := by
  have hL0 : (eps128Val (2330 - 1) + 1) / 2 = 39911111 := by decide +kernel
  have hL1 : (eps128Val 2330 + 1) / 2 = 40224138 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4291369000263288589824594) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 313027) (by decide +kernel) (by decide +kernel) seg_2330_0 ?_
  change runQuadMassHi28 512 524288 1 40224138 40224138 4291369000263288589824594 = 4291369000263288589824594
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2331_0 : evalQuadMassHi28Seg 512 40224138 315482 = 4311685697023356398411580 := by decide +kernel
private theorem bin_2331_ok : certInv128FromL 2331 ((eps128Val (2331 - 1) + 1) / 2) ((eps128Val 2331 + 1) / 2) = 431168569702336 := by
  have hL0 : (eps128Val (2331 - 1) + 1) / 2 = 40224138 := by decide +kernel
  have hL1 : (eps128Val 2331 + 1) / 2 = 40539620 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4311685697023356398411580) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 315482) (by decide +kernel) (by decide +kernel) seg_2331_0 ?_
  change runQuadMassHi28 512 524288 1 40539620 40539620 4311685697023356398411580 = 4311685697023356398411580
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2332_0 : evalQuadMassHi28Seg 512 40539620 317956 = 4291460362008588366418845 := by decide +kernel
private theorem bin_2332_ok : certInv128FromL 2332 ((eps128Val (2332 - 1) + 1) / 2) ((eps128Val 2332 + 1) / 2) = 429146036200859 := by
  have hL0 : (eps128Val (2332 - 1) + 1) / 2 = 40539620 := by decide +kernel
  have hL1 : (eps128Val 2332 + 1) / 2 = 40857576 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4291460362008588366418845) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 317956) (by decide +kernel) (by decide +kernel) seg_2332_0 ?_
  change runQuadMassHi28 512 524288 1 40857576 40857576 4291460362008588366418845 = 4291460362008588366418845
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2333_0 : evalQuadMassHi28Seg 512 40857576 320450 = 4281344447653779067371904 := by decide +kernel
private theorem bin_2333_ok : certInv128FromL 2333 ((eps128Val (2333 - 1) + 1) / 2) ((eps128Val 2333 + 1) / 2) = 428134444765378 := by
  have hL0 : (eps128Val (2333 - 1) + 1) / 2 = 40857576 := by decide +kernel
  have hL1 : (eps128Val 2333 + 1) / 2 = 41178026 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4281344447653779067371904) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 320450) (by decide +kernel) (by decide +kernel) seg_2333_0 ?_
  change runQuadMassHi28 512 524288 1 41178026 41178026 4281344447653779067371904 = 4281344447653779067371904
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2334_0 : evalQuadMassHi28Seg 512 41178026 322963 = 4295167218305065524735353 := by decide +kernel
private theorem bin_2334_ok : certInv128FromL 2334 ((eps128Val (2334 - 1) + 1) / 2) ((eps128Val 2334 + 1) / 2) = 429516721830507 := by
  have hL0 : (eps128Val (2334 - 1) + 1) / 2 = 41178026 := by decide +kernel
  have hL1 : (eps128Val 2334 + 1) / 2 = 41500989 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4295167218305065524735353) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 322963) (by decide +kernel) (by decide +kernel) seg_2334_0 ?_
  change runQuadMassHi28 512 524288 1 41500989 41500989 4295167218305065524735353 = 4295167218305065524735353
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2335_0 : evalQuadMassHi28Seg 512 41500989 325496 = 4262838236575736480520241 := by decide +kernel
private theorem bin_2335_ok : certInv128FromL 2335 ((eps128Val (2335 - 1) + 1) / 2) ((eps128Val 2335 + 1) / 2) = 426283823657574 := by
  have hL0 : (eps128Val (2335 - 1) + 1) / 2 = 41500989 := by decide +kernel
  have hL1 : (eps128Val 2335 + 1) / 2 = 41826485 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4262838236575736480520241) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 325496) (by decide +kernel) (by decide +kernel) seg_2335_0 ?_
  change runQuadMassHi28 512 524288 1 41826485 41826485 4262838236575736480520241 = 4262838236575736480520241
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2336_0 : evalQuadMassHi28Seg 512 41826485 328050 = 4286874834432377984387000 := by decide +kernel
private theorem bin_2336_ok : certInv128FromL 2336 ((eps128Val (2336 - 1) + 1) / 2) ((eps128Val 2336 + 1) / 2) = 428687483443238 := by
  have hL0 : (eps128Val (2336 - 1) + 1) / 2 = 41826485 := by decide +kernel
  have hL1 : (eps128Val 2336 + 1) / 2 = 42154535 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4286874834432377984387000) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 328050) (by decide +kernel) (by decide +kernel) seg_2336_0 ?_
  change runQuadMassHi28 512 524288 1 42154535 42154535 4286874834432377984387000 = 4286874834432377984387000
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2337_0 : evalQuadMassHi28Seg 512 42154535 330622 = 4274618998964613236813326 := by decide +kernel
private theorem bin_2337_ok : certInv128FromL 2337 ((eps128Val (2337 - 1) + 1) / 2) ((eps128Val 2337 + 1) / 2) = 427461899896462 := by
  have hL0 : (eps128Val (2337 - 1) + 1) / 2 = 42154535 := by decide +kernel
  have hL1 : (eps128Val 2337 + 1) / 2 = 42485157 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4274618998964613236813326) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 330622) (by decide +kernel) (by decide +kernel) seg_2337_0 ?_
  change runQuadMassHi28 512 524288 1 42485157 42485157 4274618998964613236813326 = 4274618998964613236813326
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2338_0 : evalQuadMassHi28Seg 512 42485157 333215 = 4274959613501603689295732 := by decide +kernel
private theorem bin_2338_ok : certInv128FromL 2338 ((eps128Val (2338 - 1) + 1) / 2) ((eps128Val 2338 + 1) / 2) = 427495961350161 := by
  have hL0 : (eps128Val (2338 - 1) + 1) / 2 = 42485157 := by decide +kernel
  have hL1 : (eps128Val 2338 + 1) / 2 = 42818372 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4274959613501603689295732) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 333215) (by decide +kernel) (by decide +kernel) seg_2338_0 ?_
  change runQuadMassHi28 512 524288 1 42818372 42818372 4274959613501603689295732 = 4274959613501603689295732
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2339_0 : evalQuadMassHi28Seg 512 42818372 335829 = 4275921232939224752877889 := by decide +kernel
private theorem bin_2339_ok : certInv128FromL 2339 ((eps128Val (2339 - 1) + 1) / 2) ((eps128Val 2339 + 1) / 2) = 427592123293923 := by
  have hL0 : (eps128Val (2339 - 1) + 1) / 2 = 42818372 := by decide +kernel
  have hL1 : (eps128Val 2339 + 1) / 2 = 43154201 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4275921232939224752877889) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 335829) (by decide +kernel) (by decide +kernel) seg_2339_0 ?_
  change runQuadMassHi28 512 524288 1 43154201 43154201 4275921232939224752877889 = 4275921232939224752877889
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2340_0 : evalQuadMassHi28Seg 512 43154201 338462 = 4273354938796635704718984 := by decide +kernel
private theorem bin_2340_ok : certInv128FromL 2340 ((eps128Val (2340 - 1) + 1) / 2) ((eps128Val 2340 + 1) / 2) = 427335493879664 := by
  have hL0 : (eps128Val (2340 - 1) + 1) / 2 = 43154201 := by decide +kernel
  have hL1 : (eps128Val 2340 + 1) / 2 = 43492663 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4273354938796635704718984) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 338462) (by decide +kernel) (by decide +kernel) seg_2340_0 ?_
  change runQuadMassHi28 512 524288 1 43492663 43492663 4273354938796635704718984 = 4273354938796635704718984
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2341_0 : evalQuadMassHi28Seg 512 43492663 341117 = 4269525433316700692894664 := by decide +kernel
private theorem bin_2341_ok : certInv128FromL 2341 ((eps128Val (2341 - 1) + 1) / 2) ((eps128Val 2341 + 1) / 2) = 426952543331671 := by
  have hL0 : (eps128Val (2341 - 1) + 1) / 2 = 43492663 := by decide +kernel
  have hL1 : (eps128Val 2341 + 1) / 2 = 43833780 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4269525433316700692894664) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 341117) (by decide +kernel) (by decide +kernel) seg_2341_0 ?_
  change runQuadMassHi28 512 524288 1 43833780 43833780 4269525433316700692894664 = 4269525433316700692894664
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2342_0 : evalQuadMassHi28Seg 512 43833780 343793 = 4282503315320299641261633 := by decide +kernel
private theorem bin_2342_ok : certInv128FromL 2342 ((eps128Val (2342 - 1) + 1) / 2) ((eps128Val 2342 + 1) / 2) = 428250331532030 := by
  have hL0 : (eps128Val (2342 - 1) + 1) / 2 = 43833780 := by decide +kernel
  have hL1 : (eps128Val 2342 + 1) / 2 = 44177573 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4282503315320299641261633) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 343793) (by decide +kernel) (by decide +kernel) seg_2342_0 ?_
  change runQuadMassHi28 512 524288 1 44177573 44177573 4282503315320299641261633 = 4282503315320299641261633
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_08 : SwNatBst Int := (NI 2334 429516721830507 (NI 2330 429136900026329 (NI 2328 429304705906160 (NI 2327 429018651775904 (NI 2326 429265275814118 EI EI) EI) (NI 2329 429046255481159 EI EI)) (NI 2332 429146036200859 (NI 2331 431168569702336 EI EI) (NI 2333 428134444765378 EI EI))) (NI 2339 427592123293923 (NI 2337 427461899896462 (NI 2336 428687483443238 (NI 2335 426283823657574 EI EI) EI) (NI 2338 427495961350161 EI EI)) (NI 2341 426952543331671 (NI 2340 427335493879664 EI EI) (NI 2342 428250331532030 EI EI))))
theorem inv128Tree_08_range : inv128Tree_08.checkRange 2326 17 = true := by decide +kernel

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

theorem inv128Tree_08_ok {k : Nat} {v : Int} (h : inv128Tree_08.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2334_ok (node_ok bin_2330_ok (node_ok bin_2328_ok (node_ok bin_2327_ok (node_ok bin_2326_ok empty_ok empty_ok) empty_ok) (node_ok bin_2329_ok empty_ok empty_ok)) (node_ok bin_2332_ok (node_ok bin_2331_ok empty_ok empty_ok) (node_ok bin_2333_ok empty_ok empty_ok))) (node_ok bin_2339_ok (node_ok bin_2337_ok (node_ok bin_2336_ok (node_ok bin_2335_ok empty_ok empty_ok) empty_ok) (node_ok bin_2338_ok empty_ok empty_ok)) (node_ok bin_2341_ok (node_ok bin_2340_ok empty_ok empty_ok) (node_ok bin_2342_ok empty_ok empty_ok)))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
