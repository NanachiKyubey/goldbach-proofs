import MellinCenterGeometry
import MellinPairedCenters
import MellinSurvivingCenters

namespace GoldbachBridge.GRHTransfer

open Finset Filter
open scoped Classical

/-- Explicit mean representation coefficient from the paired-center count. -/
noncomputable def mellinPairMeanConstant : ℝ := 1/(204800*128^2)

theorem mellin_pair_mean_constant_pos : 0 < mellinPairMeanConstant := by
  norm_num [mellinPairMeanConstant]

/-- A budget stated at X still holds on the shared sampling scale floor(4X/5). -/
theorem mellin_rescaled_deletion_budget {X : ℕ} (hX : 256 ≤ X) {d : ℝ} (hd : 0 ≤ d)
    (F : Finset ℕ) (hF : (F.card:ℝ) ≤ (d/2)*X/Real.log (2*(X:ℝ))) :
    (F.card:ℝ) ≤ d*(4*X/5:ℕ)/Real.log (2*((4*X/5:ℕ):ℝ)) := by
  let Z := 4*X/5
  have hz : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by dsimp [Z]; omega)
  have hzX : (Z:ℝ) ≤ X := by exact_mod_cast (show Z ≤ X by dsimp [Z]; omega)
  have hXZ : (X:ℝ) ≤ 2*(Z:ℝ) := by exact_mod_cast (show X ≤ 2*Z by dsimp [Z]; omega)
  have hlZ : 0 < Real.log (2*(Z:ℝ)) := Real.log_pos (by linarith)
  have hl := Real.log_le_log (by linarith : 0 < 2*(Z:ℝ)) (show 2*(Z:ℝ) ≤ 2*(X:ℝ) by linarith)
  apply hF.trans
  calc
    _ ≤ (d/2)*X/Real.log (2*(Z:ℝ)) := div_le_div_of_nonneg_left (by positivity) hlZ hl
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hXZ hd]) hlZ.le

/-- Small exceptional sets for the two partner intervals at a single common
scale force many actual prime pairs surviving the two prescribed deletion sets. -/
theorem mellin_surviving_mean_of_few_bad_centers {X H : ℕ} (hX : 256 ≤ X) (hH : 256 ≤ H)
    (hHX : H ≤ X) (F₁ F₂ : Finset ℕ)
    (hB₁ : ((mellinPoorSurvivingCenters (4*X/5) (H/128) F₁).card:ℝ) ≤ (1/512:ℝ)*(4*X/5:ℕ))
    (hB₂ : ((mellinPoorSurvivingCenters (4*X/5) (H/128) F₂).card:ℝ) ≤ (1/512:ℝ)*(4*X/5:ℕ)) :
    mellinPairMeanConstant*(X:ℝ)*H/(Real.log X)^2 ≤
      ∑ Y ∈ Ioc X (X+H), ((mellinSurvivingPairs X Y F₁ F₂).card:ℝ) := by
  let Z := 4*X/5
  let h := H/128
  let B₁ := mellinPoorSurvivingCenters Z h F₁
  let B₂ := mellinPoorSurvivingCenters Z h F₂
  have hZ₁ : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by dsimp [Z]; omega)
  have hzX : (Z:ℝ) ≤ X := by exact_mod_cast (show Z ≤ X by dsimp [Z]; omega)
  have hlZ : 0 < Real.log (2*(Z:ℝ)) := Real.log_pos (by linarith)
  have hl := Real.log_le_log (by linarith : 0 < 2*(Z:ℝ)) (show 2*(Z:ℝ) ≤ 2*(X:ℝ) by linarith)
  have hcap : ((B₁∪B₂).card:ℝ) ≤ (1/256:ℝ)*X := by
    have he : ((B₁∪B₂).card:ℝ) ≤ (B₁.card:ℝ)+B₂.card := by exact_mod_cast card_union_le B₁ B₂
    change (B₁.card:ℝ) ≤ (1/512:ℝ)*Z at hB₁
    change (B₂.card:ℝ) ≤ (1/512:ℝ)*Z at hB₂
    linarith
  obtain ⟨G,hG,hsize,hgood⟩ := mellin_many_reflected_centers hX (B₁∪B₂) hcap
  apply mellin_surviving_mean_of_paired_centers (C := (128:ℝ)) (by omega) hHX
    (mellin_div128_ge_div256 hH) le_rfl hH (by norm_num) hG hsize
  intro y hy
  obtain ⟨_,hyZ,hxyZ⟩ := mellin_center_geometry (by omega : 128 ≤ X) (hG hy)
  obtain ⟨hn₁,hn₂⟩ := hgood y hy
  have hwindow : (h:ℝ)/(128*Real.log (2*(X:ℝ))) ≤ (h:ℝ)/(128*Real.log (2*(Z:ℝ))) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
  exact ⟨hwindow.trans (mellin_surviving_primes_at_good_center (mem_mellin_central_centers.mpr hyZ)
      (fun hb => hn₁ (mem_union_left B₂ hb))),
    hwindow.trans (mellin_surviving_primes_at_good_center (mem_mellin_central_centers.mpr hxyZ)
      (fun hb => hn₂ (mem_union_right B₁ hb)))⟩

end GoldbachBridge.GRHTransfer
