import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2404_0 : evalQuadMassHi28Seg 512 71149248 524288 = 3920190766261292765388609 := by decide +kernel
private theorem seg_2404_1 : evalQuadMassHi28Seg 512 71673536 33743 = 250800908580560358433804 := by decide +kernel
private theorem bin_2404_ok : certInv128FromL 2404 ((eps128Val (2404 - 1) + 1) / 2) ((eps128Val 2404 + 1) / 2) = 417099167484186 := by
  have hL0 : (eps128Val (2404 - 1) + 1) / 2 = 71149248 := by decide +kernel
  have hL1 : (eps128Val 2404 + 1) / 2 = 71707279 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4170991674841853123822413) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2404_0 ?_
  refine runQuadMassHi28_step (W := 33743) (by decide +kernel) (by decide +kernel) seg_2404_1 ?_
  change runQuadMassHi28 512 524288 1 71707279 71707279 4170991674841853123822413 = 4170991674841853123822413
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2405_0 : evalQuadMassHi28Seg 512 71707279 524288 = 3888747834905088366245666 := by decide +kernel
private theorem seg_2405_1 : evalQuadMassHi28Seg 512 72231567 38119 = 279581867932133883289564 := by decide +kernel
private theorem bin_2405_ok : certInv128FromL 2405 ((eps128Val (2405 - 1) + 1) / 2) ((eps128Val 2405 + 1) / 2) = 416832970283723 := by
  have hL0 : (eps128Val (2405 - 1) + 1) / 2 = 71707279 := by decide +kernel
  have hL1 : (eps128Val 2405 + 1) / 2 = 72269686 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4168329702837222249535230) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2405_0 ?_
  refine runQuadMassHi28_step (W := 38119) (by decide +kernel) (by decide +kernel) seg_2405_1 ?_
  change runQuadMassHi28 512 524288 1 72269686 72269686 4168329702837222249535230 = 4168329702837222249535230
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2406_0 : evalQuadMassHi28Seg 512 72269686 524288 = 3832395463118213505368440 := by decide +kernel
private theorem seg_2406_1 : evalQuadMassHi28Seg 512 72793974 42530 = 313326919611623971715392 := by decide +kernel
private theorem bin_2406_ok : certInv128FromL 2406 ((eps128Val (2406 - 1) + 1) / 2) ((eps128Val 2406 + 1) / 2) = 414572238272984 := by
  have hL0 : (eps128Val (2406 - 1) + 1) / 2 = 72269686 := by decide +kernel
  have hL1 : (eps128Val 2406 + 1) / 2 = 72836504 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4145722382729837477083832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2406_0 ?_
  refine runQuadMassHi28_step (W := 42530) (by decide +kernel) (by decide +kernel) seg_2406_1 ?_
  change runQuadMassHi28 512 524288 1 72836504 72836504 4145722382729837477083832 = 4145722382729837477083832
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2407_0 : evalQuadMassHi28Seg 512 72836504 524288 = 3818973300449286708668971 := by decide +kernel
private theorem seg_2407_1 : evalQuadMassHi28Seg 512 73360792 46976 = 340605229855734003801217 := by decide +kernel
private theorem bin_2407_ok : certInv128FromL 2407 ((eps128Val (2407 - 1) + 1) / 2) ((eps128Val 2407 + 1) / 2) = 415957853030503 := by
  have hL0 : (eps128Val (2407 - 1) + 1) / 2 = 72836504 := by decide +kernel
  have hL1 : (eps128Val 2407 + 1) / 2 = 73407768 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4159578530305020712470188) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2407_0 ?_
  refine runQuadMassHi28_step (W := 46976) (by decide +kernel) (by decide +kernel) seg_2407_1 ?_
  change runQuadMassHi28 512 524288 1 73407768 73407768 4159578530305020712470188 = 4159578530305020712470188
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2408_0 : evalQuadMassHi28Seg 512 73407768 524288 = 3786251960759179558272107 := by decide +kernel
private theorem seg_2408_1 : evalQuadMassHi28Seg 512 73932056 51456 = 371630461179545948392831 := by decide +kernel
private theorem bin_2408_ok : certInv128FromL 2408 ((eps128Val (2408 - 1) + 1) / 2) ((eps128Val 2408 + 1) / 2) = 415788242193873 := by
  have hL0 : (eps128Val (2408 - 1) + 1) / 2 = 73407768 := by decide +kernel
  have hL1 : (eps128Val 2408 + 1) / 2 = 73983512 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4157882421938725506664938) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2408_0 ?_
  refine runQuadMassHi28_step (W := 51456) (by decide +kernel) (by decide +kernel) seg_2408_1 ?_
  change runQuadMassHi28 512 524288 1 73983512 73983512 4157882421938725506664938 = 4157882421938725506664938
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2409_0 : evalQuadMassHi28Seg 512 73983512 524288 = 3751950460676552126648871 := by decide +kernel
private theorem seg_2409_1 : evalQuadMassHi28Seg 512 74507800 55972 = 396051379985087091949955 := by decide +kernel
private theorem bin_2409_ok : certInv128FromL 2409 ((eps128Val (2409 - 1) + 1) / 2) ((eps128Val 2409 + 1) / 2) = 414800184066164 := by
  have hL0 : (eps128Val (2409 - 1) + 1) / 2 = 73983512 := by decide +kernel
  have hL1 : (eps128Val 2409 + 1) / 2 = 74563772 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4148001840661639218598826) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2409_0 ?_
  refine runQuadMassHi28_step (W := 55972) (by decide +kernel) (by decide +kernel) seg_2409_1 ?_
  change runQuadMassHi28 512 524288 1 74563772 74563772 4148001840661639218598826 = 4148001840661639218598826
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2410_0 : evalQuadMassHi28Seg 512 74563772 524288 = 3719584449639234498401682 := by decide +kernel
private theorem seg_2410_1 : evalQuadMassHi28Seg 512 75088060 60523 = 428591289153144519125279 := by decide +kernel
private theorem bin_2410_ok : certInv128FromL 2410 ((eps128Val (2410 - 1) + 1) / 2) ((eps128Val 2410 + 1) / 2) = 414817573879238 := by
  have hL0 : (eps128Val (2410 - 1) + 1) / 2 = 74563772 := by decide +kernel
  have hL1 : (eps128Val 2410 + 1) / 2 = 75148583 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4148175738792379017526961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2410_0 ?_
  refine runQuadMassHi28_step (W := 60523) (by decide +kernel) (by decide +kernel) seg_2410_1 ?_
  change runQuadMassHi28 512 524288 1 75148583 75148583 4148175738792379017526961 = 4148175738792379017526961
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2411_0 : evalQuadMassHi28Seg 512 75148583 524288 = 3683769466405816997173564 := by decide +kernel
private theorem seg_2411_1 : evalQuadMassHi28Seg 512 75672871 65110 = 454525089264591359883720 := by decide +kernel
private theorem bin_2411_ok : certInv128FromL 2411 ((eps128Val (2411 - 1) + 1) / 2) ((eps128Val 2411 + 1) / 2) = 413829455567041 := by
  have hL0 : (eps128Val (2411 - 1) + 1) / 2 = 75148583 := by decide +kernel
  have hL1 : (eps128Val 2411 + 1) / 2 = 75737981 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4138294555670408357057284) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2411_0 ?_
  refine runQuadMassHi28_step (W := 65110) (by decide +kernel) (by decide +kernel) seg_2411_1 ?_
  change runQuadMassHi28 512 524288 1 75737981 75737981 4138294555670408357057284 = 4138294555670408357057284
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2412_0 : evalQuadMassHi28Seg 512 75737981 524288 = 3651403348766036152085117 := by decide +kernel
private theorem seg_2412_1 : evalQuadMassHi28Seg 512 76262269 69732 = 490514577812742019499062 := by decide +kernel
private theorem bin_2412_ok : certInv128FromL 2412 ((eps128Val (2412 - 1) + 1) / 2) ((eps128Val 2412 + 1) / 2) = 414191792657878 := by
  have hL0 : (eps128Val (2412 - 1) + 1) / 2 = 75737981 := by decide +kernel
  have hL1 : (eps128Val 2412 + 1) / 2 = 76332001 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4141917926578778171584179) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2412_0 ?_
  refine runQuadMassHi28_step (W := 69732) (by decide +kernel) (by decide +kernel) seg_2412_1 ?_
  change runQuadMassHi28 512 524288 1 76332001 76332001 4141917926578778171584179 = 4141917926578778171584179
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_14 : SwNatBst Int := (NI 2408 415788242193873 (NI 2406 414572238272984 (NI 2405 416832970283723 (NI 2404 417099167484186 EI EI) EI) (NI 2407 415957853030503 EI EI)) (NI 2411 413829455567041 (NI 2410 414817573879238 (NI 2409 414800184066164 EI EI) EI) (NI 2412 414191792657878 EI EI)))
theorem inv128Tree_14_range : inv128Tree_14.checkRange 2404 9 = true := by decide +kernel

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

theorem inv128Tree_14_ok {k : Nat} {v : Int} (h : inv128Tree_14.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2408_ok (node_ok bin_2406_ok (node_ok bin_2405_ok (node_ok bin_2404_ok empty_ok empty_ok) empty_ok) (node_ok bin_2407_ok empty_ok empty_ok)) (node_ok bin_2411_ok (node_ok bin_2410_ok (node_ok bin_2409_ok empty_ok empty_ok) empty_ok) (node_ok bin_2412_ok empty_ok empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
