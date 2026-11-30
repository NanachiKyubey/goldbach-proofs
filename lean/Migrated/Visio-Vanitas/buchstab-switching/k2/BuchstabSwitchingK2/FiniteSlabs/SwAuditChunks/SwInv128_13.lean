import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwInv128Eps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private abbrev EI := @SwNatBst.empty Int
private abbrev NI := @SwNatBst.node Int

private theorem seg_2394_0 : evalQuadMassHi28Seg 512 65802298 516094 = 4175305273131305471676254 := by decide +kernel
private theorem bin_2394_ok : certInv128FromL 2394 ((eps128Val (2394 - 1) + 1) / 2) ((eps128Val 2394 + 1) / 2) = 417530527313131 := by
  have hL0 : (eps128Val (2394 - 1) + 1) / 2 = 65802298 := by decide +kernel
  have hL1 : (eps128Val 2394 + 1) / 2 = 66318392 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4175305273131305471676254) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 516094) (by decide +kernel) (by decide +kernel) seg_2394_0 ?_
  change runQuadMassHi28 512 524288 1 66318392 66318392 4175305273131305471676254 = 4175305273131305471676254
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2395_0 : evalQuadMassHi28Seg 512 66318392 520141 = 4169095766968813034592396 := by decide +kernel
private theorem bin_2395_ok : certInv128FromL 2395 ((eps128Val (2395 - 1) + 1) / 2) ((eps128Val 2395 + 1) / 2) = 416909576696882 := by
  have hL0 : (eps128Val (2395 - 1) + 1) / 2 = 66318392 := by decide +kernel
  have hL1 : (eps128Val 2395 + 1) / 2 = 66838533 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4169095766968813034592396) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 520141) (by decide +kernel) (by decide +kernel) seg_2395_0 ?_
  change runQuadMassHi28 512 524288 1 66838533 66838533 4169095766968813034592396 = 4169095766968813034592396
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2396_0 : evalQuadMassHi28Seg 512 66838533 524222 = 4174335571568658506924331 := by decide +kernel
private theorem bin_2396_ok : certInv128FromL 2396 ((eps128Val (2396 - 1) + 1) / 2) ((eps128Val 2396 + 1) / 2) = 417433557156866 := by
  have hL0 : (eps128Val (2396 - 1) + 1) / 2 = 66838533 := by decide +kernel
  have hL1 : (eps128Val 2396 + 1) / 2 = 67362755 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 2) (m28 := 4174335571568658506924331) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524222) (by decide +kernel) (by decide +kernel) seg_2396_0 ?_
  change runQuadMassHi28 512 524288 1 67362755 67362755 4174335571568658506924331 = 4174335571568658506924331
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2397_0 : evalQuadMassHi28Seg 512 67362755 524288 = 4138624341319173122092338 := by decide +kernel
private theorem seg_2397_1 : evalQuadMassHi28Seg 512 67887043 4044 = 32994985671413543260217 := by decide +kernel
private theorem bin_2397_ok : certInv128FromL 2397 ((eps128Val (2397 - 1) + 1) / 2) ((eps128Val 2397 + 1) / 2) = 417161932699059 := by
  have hL0 : (eps128Val (2397 - 1) + 1) / 2 = 67362755 := by decide +kernel
  have hL1 : (eps128Val 2397 + 1) / 2 = 67891087 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4171619326990586665352555) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2397_0 ?_
  refine runQuadMassHi28_step (W := 4044) (by decide +kernel) (by decide +kernel) seg_2397_1 ?_
  change runQuadMassHi28 512 524288 1 67891087 67891087 4171619326990586665352555 = 4171619326990586665352555
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2398_0 : evalQuadMassHi28Seg 512 67891087 524288 = 4112923022661309084923612 := by decide +kernel
private theorem seg_2398_1 : evalQuadMassHi28Seg 512 68415375 8189 = 61459079117419894061794 := by decide +kernel
private theorem bin_2398_ok : certInv128FromL 2398 ((eps128Val (2398 - 1) + 1) / 2) ((eps128Val 2398 + 1) / 2) = 417438210177873 := by
  have hL0 : (eps128Val (2398 - 1) + 1) / 2 = 67891087 := by decide +kernel
  have hL1 : (eps128Val 2398 + 1) / 2 = 68423564 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4174382101778728978985406) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2398_0 ?_
  refine runQuadMassHi28_step (W := 8189) (by decide +kernel) (by decide +kernel) seg_2398_1 ?_
  change runQuadMassHi28 512 524288 1 68423564 68423564 4174382101778728978985406 = 4174382101778728978985406
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2399_0 : evalQuadMassHi28Seg 512 68423564 524288 = 4069651527648160078816117 := by decide +kernel
private theorem seg_2399_1 : evalQuadMassHi28Seg 512 68947852 12364 = 97528774340906754870573 := by decide +kernel
private theorem bin_2399_ok : certInv128FromL 2399 ((eps128Val (2399 - 1) + 1) / 2) ((eps128Val 2399 + 1) / 2) = 416718030198907 := by
  have hL0 : (eps128Val (2399 - 1) + 1) / 2 = 68423564 := by decide +kernel
  have hL1 : (eps128Val 2399 + 1) / 2 = 68960216 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4167180301989066833686690) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2399_0 ?_
  refine runQuadMassHi28_step (W := 12364) (by decide +kernel) (by decide +kernel) seg_2399_1 ?_
  change runQuadMassHi28 512 524288 1 68960216 68960216 4167180301989066833686690 = 4167180301989066833686690
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2400_0 : evalQuadMassHi28Seg 512 68960216 524288 = 4032280435234720119189349 := by decide +kernel
private theorem seg_2400_1 : evalQuadMassHi28Seg 512 69484504 16574 = 130229448852098610522235 := by decide +kernel
private theorem bin_2400_ok : certInv128FromL 2400 ((eps128Val (2400 - 1) + 1) / 2) ((eps128Val 2400 + 1) / 2) = 416250988408682 := by
  have hL0 : (eps128Val (2400 - 1) + 1) / 2 = 68960216 := by decide +kernel
  have hL1 : (eps128Val 2400 + 1) / 2 = 69501078 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4162509884086818729711584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2400_0 ?_
  refine runQuadMassHi28_step (W := 16574) (by decide +kernel) (by decide +kernel) seg_2400_1 ?_
  change runQuadMassHi28 512 524288 1 69501078 69501078 4162509884086818729711584 = 4162509884086818729711584
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2401_0 : evalQuadMassHi28Seg 512 69501078 524288 = 4012273281202933037929704 := by decide +kernel
private theorem seg_2401_1 : evalQuadMassHi28Seg 512 70025366 20816 = 158633401086217641016572 := by decide +kernel
private theorem bin_2401_ok : certInv128FromL 2401 ((eps128Val (2401 - 1) + 1) / 2) ((eps128Val 2401 + 1) / 2) = 417090668228916 := by
  have hL0 : (eps128Val (2401 - 1) + 1) / 2 = 69501078 := by decide +kernel
  have hL1 : (eps128Val 2401 + 1) / 2 = 70046182 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4170906682289150678946276) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2401_0 ?_
  refine runQuadMassHi28_step (W := 20816) (by decide +kernel) (by decide +kernel) seg_2401_1 ?_
  change runQuadMassHi28 512 524288 1 70046182 70046182 4170906682289150678946276 = 4170906682289150678946276
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2402_0 : evalQuadMassHi28Seg 512 70046182 524288 = 3957300639738622317657801 := by decide +kernel
private theorem seg_2402_1 : evalQuadMassHi28Seg 512 70570470 25091 = 188076310226125684317872 := by decide +kernel
private theorem bin_2402_ok : certInv128FromL 2402 ((eps128Val (2402 - 1) + 1) / 2) ((eps128Val 2402 + 1) / 2) = 414537694996475 := by
  have hL0 : (eps128Val (2402 - 1) + 1) / 2 = 70046182 := by decide +kernel
  have hL1 : (eps128Val 2402 + 1) / 2 = 70595561 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4145376949964748001975673) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2402_0 ?_
  refine runQuadMassHi28_step (W := 25091) (by decide +kernel) (by decide +kernel) seg_2402_1 ?_
  change runQuadMassHi28 512 524288 1 70595561 70595561 4145376949964748001975673 = 4145376949964748001975673
  exact runQuadMassHi28_done (by decide +kernel)
private theorem seg_2403_0 : evalQuadMassHi28Seg 512 70595561 524288 = 3955744833671947205817079 := by decide +kernel
private theorem seg_2403_1 : evalQuadMassHi28Seg 512 71119849 29399 = 217475077011977428734053 := by decide +kernel
private theorem bin_2403_ok : certInv128FromL 2403 ((eps128Val (2403 - 1) + 1) / 2) ((eps128Val 2403 + 1) / 2) = 417321991068393 := by
  have hL0 : (eps128Val (2403 - 1) + 1) / 2 = 70595561 := by decide +kernel
  have hL1 : (eps128Val 2403 + 1) / 2 = 71149248 := by decide +kernel
  rw [hL0, hL1]
  refine certInv128FromL_quad_eq (ch := 512) (sw := 524288) (fuel := 3) (m28 := 4173219910683924634551132) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) seg_2403_0 ?_
  refine runQuadMassHi28_step (W := 29399) (by decide +kernel) (by decide +kernel) seg_2403_1 ?_
  change runQuadMassHi28 512 524288 1 71149248 71149248 4173219910683924634551132 = 4173219910683924634551132
  exact runQuadMassHi28_done (by decide +kernel)

def inv128Tree_13 : SwNatBst Int := (NI 2399 416718030198907 (NI 2396 417433557156866 (NI 2395 416909576696882 (NI 2394 417530527313131 EI EI) EI) (NI 2398 417438210177873 (NI 2397 417161932699059 EI EI) EI)) (NI 2402 414537694996475 (NI 2401 417090668228916 (NI 2400 416250988408682 EI EI) EI) (NI 2403 417321991068393 EI EI)))
theorem inv128Tree_13_range : inv128Tree_13.checkRange 2394 10 = true := by decide +kernel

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

theorem inv128Tree_13_ok {k : Nat} {v : Int} (h : inv128Tree_13.get k = some v) :
    certInv128FromL k ((eps128Val (k - 1) + 1) / 2) ((eps128Val k + 1) / 2) = v :=
  (node_ok bin_2399_ok (node_ok bin_2396_ok (node_ok bin_2395_ok (node_ok bin_2394_ok empty_ok empty_ok) empty_ok) (node_ok bin_2398_ok (node_ok bin_2397_ok empty_ok empty_ok) empty_ok)) (node_ok bin_2402_ok (node_ok bin_2401_ok (node_ok bin_2400_ok empty_ok empty_ok) empty_ok) (node_ok bin_2403_ok empty_ok empty_ok))) k v h

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
