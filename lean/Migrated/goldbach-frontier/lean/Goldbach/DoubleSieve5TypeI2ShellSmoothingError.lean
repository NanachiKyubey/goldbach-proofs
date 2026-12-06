import Goldbach.DoubleSieve5TypeI2ShellSmoothingBoxes
import Goldbach.DoubleSieve5TypeI2Shell
import Goldbach.DoubleSieve5LocalFourierAuxMasks

namespace Goldbach.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical

noncomputable section

def taperedBox (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ : ℝ) : ℝ → ℂ :=
  cutWeightedBox X b (boxTaperFactors X b E δ) (fun _ _ _ => True)

private def sharpAtoms (X : ℕ) (b : TwoSmoothBox) : Finset DivisorTriple :=
  (dyad X b.short ×ˢ (dyad X b.left ×ˢ dyad X b.right)).filter fun j =>
    (j.1 : ℝ) ∈ b.nCut ∧ (j.2.1 : ℝ) ∈ b.vCut ∧ (j.2.2 : ℝ) ∈ b.wCut ∧
      (tripleProduct j : ℝ) ∈ b.productCut ∧ tripleProduct j ≤ Y X

private theorem sharpAtoms_split {X : ℕ} {b : TwoSmoothBox} {j : DivisorTriple}
    (hj : j ∈ sharpAtoms X b) :
    j.1 ∈ dyad X b.short ∧ j.2.1 ∈ dyad X b.left ∧ j.2.2 ∈ dyad X b.right := by
  simpa only [Finset.mem_product] using (Finset.mem_filter.mp hj).1

private theorem dyad_mem_cap {X n : ℕ} {D : ℝ} (hn : n ∈ dyad X D) : n ∈ Icc 1 (Y X) :=
  (Finset.mem_filter.mp hn).1

private theorem boxSum_sharpAtoms (X : ℕ) (b : TwoSmoothBox) (α : ℝ) :
    boxSum X b α = ∑ j ∈ sharpAtoms X b, atomWeight b j * e ((tripleProduct j : ℝ) * α) := by
  unfold boxSum boxSumWith sharpAtoms
  simp_rw [Finset.sum_filter, Finset.sum_product]
  simp only [atomWeight, and_true]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  let P := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X
  let Q := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    (tripleProduct (n, v, w) : ℝ) ∈ b.productCut ∧ tripleProduct (n, v, w) ≤ Y X
  by_cases h : P
  · have h' : Q := h
    rw [if_pos h, if_pos h']
    rfl
  · have h' : ¬ Q := h
    rw [if_neg h, if_neg h']

private theorem taperedBox_sharpAtoms (X : ℕ) (b : TwoSmoothBox) (E : BoxEndpoints) (δ α : ℝ) :
    taperedBox X b E δ α = ∑ j ∈ sharpAtoms X b,
      (boxTaper X b E δ j.2.1 j.2.2 (tripleProduct j) : ℂ) *
        (atomWeight b j * e ((tripleProduct j : ℝ) * α)) := by
  unfold taperedBox cutWeightedBox sharpAtoms
  simp_rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => ?_
  simp only [atomWeight, and_true]
  let P := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    ((n * v * w : ℕ) : ℝ) ∈ b.productCut ∧ n * v * w ≤ Y X
  let Q := (n : ℝ) ∈ b.nCut ∧ (v : ℝ) ∈ b.vCut ∧ (w : ℝ) ∈ b.wCut ∧
    (tripleProduct (n, v, w) : ℝ) ∈ b.productCut ∧ tripleProduct (n, v, w) ≤ Y X
  by_cases h : P
  · have h' : Q := h
    rw [if_pos h, if_pos h']
    unfold tripleProduct
    rw [boxTaper_eq_product b E δ (Finset.mem_Icc.mp (dyad_mem_cap hv)).2
      (Finset.mem_Icc.mp (dyad_mem_cap hw)).2 h.2.2.2.2]
  · have h' : ¬ Q := h
    rw [if_neg h, if_neg h']

private theorem triple_fiber_card_le (X : ℕ) (b : TwoSmoothBox) (I : Finset DivisorTriple)
    (hI : I ⊆ sharpAtoms X b) (n : ℕ) (hn₀ : n ≠ 0) :
    (I.filter fun j => tripleProduct j = n).card ≤ n.divisors.card ^ 2 := by
  have he : (n.divisors ×ˢ n.divisors).card = n.divisors.card ^ 2 := by simp [pow_two]
  rw [← he]
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    have hv : j.2.1 ∣ tripleProduct j := ⟨j.1 * j.2.2, by unfold tripleProduct; ac_rfl⟩
    have hw : j.2.2 ∣ tripleProduct j := dvd_mul_left _ _
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h ▸ hv, hn₀⟩,
      Nat.mem_divisors.mpr ⟨h ▸ hw, hn₀⟩⟩
  · intro j hj k hk heq
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp hk).2
    obtain ⟨_, hv, hw⟩ := sharpAtoms_split (hI (Finset.mem_filter.mp hj).1)
    have hp := Nat.mul_pos (Finset.mem_Icc.mp (dyad_mem_cap hv)).1 (Finset.mem_Icc.mp (dyad_mem_cap hw)).1
    apply Prod.ext _ heq
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [← Nat.mul_assoc, heq, ← Nat.mul_assoc]
    have h := h₁.trans h₂.symm
    unfold tripleProduct at h
    rwa [heq] at h

private theorem dyad_card_bound (X : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    ((dyad X D).card : ℝ) ≤ 2 * D := by
  simpa using DoubleSieve5LocalFourier.masked_dyad_card_le X 1 hD (by decide)
    (s := dyad X D) (fun _ h => h) (fun n _ => one_dvd n)

private theorem retained_width {X : ℕ} {b : TwoSmoothBox} {r : ℝ} (hx : 1 ≤ x X)
    (hr : 0 < r) (hr' : r < 1 / 400) (hb : RetainedSides X b r) :
    let δ := x X ^ (-10 * r)
    1 ≤ δ * b.left ∧ 1 ≤ δ * b.right ∧ 1 ≤ δ * x X := by
  dsimp only
  have hx₀ := zero_lt_one.trans_le hx
  have hlo := le_min_iff.mp hb.2.2
  have hf : 1 ≤ x X ^ (-10 * r) * x X ^ (20 * r) := by
    rw [← Real.rpow_add hx₀]
    exact Real.one_le_rpow hx (by linarith only [hr])
  refine ⟨hf.trans (mul_le_mul_of_nonneg_left hlo.1 (by positivity)),
    hf.trans (mul_le_mul_of_nonneg_left hlo.2 (by positivity)), ?_⟩
  convert Real.one_le_rpow hx (show 0 ≤ -10 * r + 1 by linarith only [hr']) using 1
  rw [Real.rpow_add hx₀, Real.rpow_one]

private theorem smoothing_support_count {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {r K : ℝ}
    (hx : 1 ≤ x X) (hr : 0 < r) (hr' : r < 1 / 400)
    (hb : FixedBox X b K) (hs : RetainedSides X b r) (he : E.Matches b) :
    let δ := x X ^ (-10 * r)
    let I := (sharpAtoms X b).filter (fun j => boxTaper X b E δ j.2.1 j.2.2 (tripleProduct j) ≠ 1)
    ((I.image tripleProduct).card : ℝ) ≤ (4 + 32 * K) * (δ * x X) := by
  dsimp only
  let δ := x X ^ (-10 * r)
  let I := (sharpAtoms X b).filter (fun j => boxTaper X b E δ j.2.1 j.2.2 (tripleProduct j) ≠ 1)
  let V := boundaryStrip (Y X) (max b.left E.leftLo) (min (2 * b.left) E.leftHi) (δ * b.left)
  let W := boundaryStrip (Y X) (max b.right E.rightLo) (min (2 * b.right) E.rightHi) (δ * b.right)
  let P := boundaryStrip (Y X) E.productLo E.productHi (δ * x X)
  let L := (dyad X b.short ×ˢ (V ×ˢ dyad X b.right)).image tripleProduct
  let R := (dyad X b.short ×ˢ (dyad X b.left ×ˢ W)).image tripleProduct
  have hδ : 0 < δ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
  have hshort := zero_le_one.trans hb.1
  have hleft := zero_lt_one.trans_le hb.2.1
  have hright := zero_lt_one.trans_le hb.2.2.1
  obtain ⟨hV, hW, hP⟩ := retained_width hx hr hr' hs
  have hsmall : I.image tripleProduct ⊆ P ∪ L ∪ R := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hjs, ht⟩ := Finset.mem_filter.mp hj
    obtain ⟨hn, hv, hw⟩ := sharpAtoms_split hjs
    obtain ⟨_, hvc, hwc, hp, hpY⟩ := (Finset.mem_filter.mp hjs).2
    by_contra! hh
    simp only [Finset.mem_union, not_or] at hh
    have hv' : j.2.1 ∉ V := fun h => hh.1.2 (Finset.mem_image.mpr
      ⟨j, Finset.mem_product.mpr ⟨hn, Finset.mem_product.mpr ⟨h, hw⟩⟩, rfl⟩)
    have hw' : j.2.2 ∉ W := fun h => hh.2 (Finset.mem_image.mpr
      ⟨j, Finset.mem_product.mpr ⟨hn, Finset.mem_product.mpr ⟨hv, h⟩⟩, rfl⟩)
    have hp₀ : 1 ≤ tripleProduct j := Nat.mul_pos
      (Nat.mul_pos (Finset.mem_Icc.mp (dyad_mem_cap hn)).1 (Finset.mem_Icc.mp (dyad_mem_cap hv)).1)
      (Finset.mem_Icc.mp (dyad_mem_cap hw)).1
    rw [he.1] at hvc
    rw [he.2.1] at hwc
    rw [he.2.2] at hp
    have eV := inwardCut_eq_one_off_strip (mul_pos hδ hleft) (dyad_mem_cap hv)
      (max_le (Finset.mem_filter.mp hv).2.1 hvc.1.le) (le_min (Finset.mem_filter.mp hv).2.2.le hvc.2) hv'
    have eW := inwardCut_eq_one_off_strip (mul_pos hδ hright) (dyad_mem_cap hw)
      (max_le (Finset.mem_filter.mp hw).2.1 hwc.1.le) (le_min (Finset.mem_filter.mp hw).2.2.le hwc.2) hw'
    have eP := inwardCut_eq_one_off_strip (mul_pos hδ (zero_lt_one.trans_le hx))
      (Finset.mem_Icc.mpr ⟨hp₀, hpY⟩) hp.1.le hp.2 hh.1.1
    exact ht (by simp [boxTaper, eV, eW, eP])
  have hv : (V.card : ℝ) ≤ 4 * (δ * b.left) := by
    have h := boundaryStrip_card_le (Y X) (max b.left E.leftLo) (min (2 * b.left) E.leftHi)
      (δ * b.left) (by positivity)
    change (V.card : ℝ) ≤ _ at h
    nlinarith only [h, hV]
  have hw : (W.card : ℝ) ≤ 4 * (δ * b.right) := by
    have h := boundaryStrip_card_le (Y X) (max b.right E.rightLo) (min (2 * b.right) E.rightHi)
      (δ * b.right) (by positivity)
    change (W.card : ℝ) ≤ _ at h
    nlinarith only [h, hW]
  have hp : (P.card : ℝ) ≤ 4 * (δ * x X) := by
    have h := boundaryStrip_card_le (Y X) E.productLo E.productHi (δ * x X) (by positivity)
    change (P.card : ℝ) ≤ _ at h
    nlinarith only [h, hP]
  have hL : (L.card : ℝ) ≤ 16 * K * (δ * x X) := calc
    _ ≤ ((dyad X b.short ×ˢ (V ×ˢ dyad X b.right)).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    _ ≤ (2 * b.short) * (4 * (δ * b.left) * (2 * b.right)) := by
      rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (dyad_card_bound X hshort) (mul_le_mul hv (dyad_card_bound X hright.le)
        (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (16 * δ) * (b.short * b.left * b.right) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb.2.2.2.2.1 (by positivity)).trans_eq (by ring)
  have hR : (R.card : ℝ) ≤ 16 * K * (δ * x X) := calc
    _ ≤ ((dyad X b.short ×ˢ (dyad X b.left ×ˢ W)).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    _ ≤ (2 * b.short) * (2 * b.left * (4 * (δ * b.right))) := by
      rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]
      exact mul_le_mul (dyad_card_bound X hshort) (mul_le_mul (dyad_card_bound X hleft.le) hw
        (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = (16 * δ) * (b.short * b.left * b.right) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb.2.2.2.2.1 (by positivity)).trans_eq (by ring)
  change ((I.image tripleProduct).card : ℝ) ≤ (4 + 32 * K) * (δ * x X)
  have h := (Nat.cast_le.mpr (Finset.card_le_card hsmall) :
    ((I.image tripleProduct).card : ℝ) ≤ ((P ∪ L ∪ R).card : ℝ))
  have h₁ : ((P ∪ L ∪ R).card : ℝ) ≤ ((P ∪ L).card : ℝ) + R.card := by exact_mod_cast Finset.card_union_le (P ∪ L) R
  have h₂ : ((P ∪ L).card : ℝ) ≤ (P.card : ℝ) + L.card := by exact_mod_cast Finset.card_union_le P L
  nlinarith only [h, h₁, h₂, hp, hL, hR]

/-- The boundary error is paid globally once, before any decomposition by modulus. -/
theorem smoothing_error_parseval {r K ε : ℝ} {family : ℕ → Set TwoSmoothBox}
    (hr : 0 < r) (hr' : r < 1 / 400) (hK : 1 ≤ K) (hε : 0 < ε) (hf : HasMaskedTwists family) :
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ (b : TwoSmoothBox) (E : BoxEndpoints),
      b ∈ family X → FixedBox X b K → RetainedSides X b r → E.Matches b →
      (∫ α in Set.Ico (0 : ℝ) 1, ‖boxSum X b α - taperedBox X b E (x X ^ (-10 * r)) α‖ ^ 2) ≤
        C * x X ^ ε * x X ^ (1 - 10 * r) := by
  obtain ⟨Cc, hCc, hc⟩ := hf (ε / 8) (by positivity)
  obtain ⟨Xd, _, hd⟩ := sr_divisor_budget_of (ε / 8) (by positivity)
  obtain ⟨Xl, _, hl⟩ := ps_log_budget_of 1 (ε / 8) 2 (by positivity)
  refine ⟨(4 + 32 * K) * Cc ^ 2, by positivity, max 3 (max Xd Xl), by omega, ?_⟩
  intro X hX b E hb hbox hside he
  let δ := x X ^ (-10 * r)
  let θ (j : DivisorTriple) := boxTaper X b E δ j.2.1 j.2.2 (tripleProduct j)
  let I := (sharpAtoms X b).filter (fun j => θ j ≠ 1)
  let J := I.image tripleProduct
  let f (j : DivisorTriple) := (1 - (θ j : ℂ)) * atomWeight b j
  let a (n : ℕ) := ∑ j ∈ I.filter (fun j => tripleProduct j = n), f j
  have hX₃ : 3 ≤ X := by omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hI : I ⊆ sharpAtoms X b := Finset.filter_subset _ _
  have ha (α : ℝ) :
      boxSum X b α - taperedBox X b E δ α = ∑ n ∈ J, a n * e ((n : ℝ) * α) := by
    rw [boxSum_sharpAtoms, taperedBox_sharpAtoms, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ j ∈ sharpAtoms X b, f j * e ((tripleProduct j : ℝ) * α) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f, θ]
        ring
      _ = ∑ j ∈ I, f j * e ((tripleProduct j : ℝ) * α) := by
        symm
        refine Finset.sum_subset hI fun j hj hn => ?_
        have hθ : θ j = 1 := by by_contra h; exact hn (Finset.mem_filter.mpr ⟨hj, h⟩)
        simp [f, hθ]
      _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := tripleProduct)
          (t := J) (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)]
        refine Finset.sum_congr rfl fun n _ => ?_
        dsimp only [a]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  have hlog : L X ^ 2 ≤ x X ^ (ε / 8) := by simpa using hl X (by omega)
  have hL : 0 ≤ L X := zero_le_one.trans (SieveRangePieces.one_le_L hX₃)
  have hf (j : DivisorTriple) (hj : j ∈ I) : ‖f j‖ ≤ (Cc * x X ^ (ε / 8)) * L X ^ 2 := by
    obtain ⟨hn, hv, hw⟩ := sharpAtoms_split (hI hj)
    have hθ := boxTaper_mem_Icc X b E δ j.2.1 j.2.2 (tripleProduct j)
    have hθ' : ‖1 - (θ j : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hθ.2)]
      linarith only [hθ.1]
    have hsmooth {D : ℝ} {n : ℕ} (hn : n ∈ dyad X D) (g : Bool) : ‖smooth g n‖ ≤ L X := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (dyad_mem_cap hn)
      exact DoubleSieve5LocalFourier.smooth_weight_le X g (by exact_mod_cast hl) (by unfold x; exact_mod_cast hu)
    dsimp only [f, atomWeight]
    simp only [norm_mul]
    calc
      _ ≤ 1 * ((Cc * x X ^ (ε / 8)) * L X * L X) :=
        mul_le_mul hθ' (mul_le_mul (mul_le_mul ((hc X b hX₃ hb).1 _ hn) (hsmooth hv _)
          (norm_nonneg _) (by positivity)) (hsmooth hw _) (norm_nonneg _) (by positivity))
          (by positivity) zero_le_one
      _ = _ := by ring
  have hcoeff (n : ℕ) (hn : n ∈ J) : ‖a n‖ ≤ Cc * x X ^ (ε / 2) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hn, hv, hw⟩ := sharpAtoms_split (hI hj)
    have hp₀ : 0 < tripleProduct j := Nat.mul_pos
      (Nat.mul_pos (Finset.mem_Icc.mp (dyad_mem_cap hn)).1 (Finset.mem_Icc.mp (dyad_mem_cap hv)).1)
      (Finset.mem_Icc.mp (dyad_mem_cap hw)).1
    have hpY := (Finset.mem_filter.mp (hI hj)).2.2.2.2.2
    have hτ := hd X (by omega) (tripleProduct j) hp₀ (hpY.trans (by unfold Y; omega))
    calc
      _ ≤ ∑ _t ∈ I.filter (fun t => tripleProduct t = tripleProduct j), (Cc * x X ^ (ε / 8)) * L X ^ 2 :=
        norm_sum_le_of_le _ (fun t ht => hf t (Finset.mem_filter.mp ht).1)
      _ ≤ (x X ^ (ε / 8)) ^ (2 : ℕ) * ((Cc * x X ^ (ε / 8)) * x X ^ (ε / 8)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity) (by positivity)
        exact (by exact_mod_cast triple_fiber_card_le X b I hI _ hp₀.ne' :
          (((I.filter fun t => tripleProduct t = tripleProduct j).card : ℕ) : ℝ) ≤
            ((tripleProduct j).divisors.card : ℝ) ^ (2 : ℕ)).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ 2)
      _ = _ := by
        rw [pow_two]
        have hpow : x X ^ (ε / 8) * x X ^ (ε / 8) * (x X ^ (ε / 8) * x X ^ (ε / 8)) =
            x X ^ (ε / 2) := by simp only [← Real.rpow_add hx₀]; congr 1; ring
        linear_combination Cc * hpow
  have hParseval :
      (∫ α in Set.Ico (0 : ℝ) 1, ‖boxSum X b α - taperedBox X b E δ α‖ ^ (2 : ℕ)) =
        ∑ n ∈ J, ‖a n‖ ^ (2 : ℕ) :=
    (setIntegral_congr_fun measurableSet_Ico
      (fun α _ => congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) (ha α))).trans (circle_parseval J a)
  change (∫ α in Set.Ico (0 : ℝ) 1, ‖boxSum X b α - taperedBox X b E δ α‖ ^ (2 : ℕ)) ≤ _
  rw [hParseval]
  calc
    _ ≤ ∑ _n ∈ J, (Cc * x X ^ (ε / 2)) ^ (2 : ℕ) :=
      Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hcoeff n hn) 2
    _ = (J.card : ℝ) * (Cc * x X ^ (ε / 2)) ^ (2 : ℕ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((4 + 32 * K) * (δ * x X)) * (Cc * x X ^ (ε / 2)) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right (smoothing_support_count hx hr hr' hbox hside he) (sq_nonneg _)
    _ = _ := by
      have hδ : δ * x X = x X ^ (1 - 10 * r) := by
        unfold δ
        calc
          _ = x X ^ (-10 * r) * x X ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hx₀]; congr 1; ring
      have hε' : (x X ^ (ε / 2)) ^ (2 : ℕ) = x X ^ ε := by
        rw [← Real.rpow_mul_natCast hx₀.le]; push_cast; congr 1; ring
      rw [hδ, mul_pow, hε']
      ring

end

end Goldbach.DoubleSieve5TypeI2Shell
