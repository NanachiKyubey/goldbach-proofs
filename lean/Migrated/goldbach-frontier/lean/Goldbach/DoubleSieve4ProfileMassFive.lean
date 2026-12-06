import Goldbach.DoubleSieve4ProfileMassCells
import Goldbach.DoubleSieve4ProfileMassCore5
import Goldbach.DoubleSieve4ProfileMassClose

/-! # Double sieve 4 · A2m: `ds4_rho_mass5` (Lemma R5, five factors) -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds4Am

open DsA1

/-- The error constant (depends on the table through the finite sum of the tuple weights). -/
def Er5 (τ : DSTable) : ℝ :=
  641 / 120 * 8974 * (∑ c ∈ Sq 5, wk τ c) +
    256 * 559 ^ 5 * 5 * 3 / (120 * 641 ^ 3) * (641 / 83) ^ 5

lemma Er5_pos (τ : DSTable) : 0 < Er5 τ := by
  unfold Er5
  have : 0 ≤ ∑ c ∈ Sq 5, wk τ c := Finset.sum_nonneg fun c _ => wk_nonneg τ c
  positivity

lemma rmass5_nonneg (τ : DSTable) : 0 ≤ ds4RMassK τ 5 := by
  rw [← rmass_eq]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hl, hlo⟩ := boxes_sound 5 _ _ _ b hb
  have := gL5_nonneg τ b hl hlo
  have := dsSym_pos b
  positivity

/-- The thin part. -/
lemma thin5_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hAB : A ≤ B) :
    Real.log (x X) / 120 * (256 / Real.log (zQ X) ^ 5 * (559 ^ 5 * 5 *
      ((Real.log (x X) / 641) ^ 5 * (wq X 4 * (641 / Real.log (x X) * (B - A)))))) ≤
      (B - A) * (256 * 559 ^ 5 * 5 * 3 / (120 * 641 ^ 3) * (641 / 83) ^ 5 / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  set ℓ := Real.log (x X) with hℓ
  have hw4 : wq X 4 ≤ 1923 / ℓ := by
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    unfold wq
    rw [← hℓ, div_le_div_iff_of_pos_right hl]; linarith
  have hw40 : 0 ≤ wq X 4 := wq_nonneg hx (by norm_num)
  have hinv : 1 / Real.log (zQ X) ^ 5 ≤ (641 / 83) ^ 5 / ℓ ^ 5 := by
    rw [div_le_div_iff₀ (pow_pos hlz 5) (pow_pos hl 5)]
    have h := pow_le_pow_left₀ (by positivity) hlog 5
    have e : (641 / 83 : ℝ) ^ 5 * (83 / 641 * ℓ) ^ 5 = ℓ ^ 5 := by rw [← mul_pow]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (641 / 83) ^ 5 by positivity)]
  have hprod := mul_le_mul hw4 hinv (by positivity) (by positivity)
  set K0 : ℝ := 256 * 559 ^ 5 * 5 / (120 * 641 ^ 4) with hK0
  have hK0pos : 0 ≤ (B - A) * K0 * ℓ ^ 5 := by
    rw [hK0]; exact mul_nonneg (mul_nonneg hBA (by positivity)) (by positivity)
  calc ℓ / 120 * (256 / Real.log (zQ X) ^ 5 * (559 ^ 5 * 5 *
        ((ℓ / 641) ^ 5 * (wq X 4 * (641 / ℓ * (B - A))))))
      = (B - A) * K0 * ℓ ^ 5 * (wq X 4 * (1 / Real.log (zQ X) ^ 5)) := by
        rw [hK0]; field_simp
    _ ≤ (B - A) * K0 * ℓ ^ 5 * (1923 / ℓ * ((641 / 83) ^ 5 / ℓ ^ 5)) :=
        mul_le_mul_of_nonneg_left hprod hK0pos
    _ = _ := by rw [hK0]; field_simp; ring

/-- The core estimate. -/
theorem core5 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 83 / 641 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hA5 : x X ≤ 5 * A) (hAx : A ≤ x X) (hB3 : B ≤ 3 * A) :
    Real.log (x X) / 120 * (ds4Cont5 τ X B - ds4Cont5 τ X A) ≤
      (B - A) * (ds4RMassK τ 5 + Er5 τ / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  obtain ⟨⟨hδ0, hδ⟩, ⟨hdw0, hdw⟩⟩ := dw_bounds hx hA hAB hA5 hAx hB3
  have hint := int5 τ hx hZ hZx hlog hA hAB
  have h1 := mul_le_mul_of_nonneg_left hint (show 0 ≤ Real.log (x X) / 120 by positivity)
  rw [mul_add, Finset.mul_sum] at h1
  -- the overshoot part
  have hW0 : 0 ≤ ∑ c ∈ Sq 5, wk τ c := Finset.sum_nonneg fun c _ => wk_nonneg τ c
  have horb := orbit_sum_le 5 (gLk τ 5) (gLk_perm τ 5) (gL5_nonneg τ) (fun b h => gLk_supp h)
  have h120 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
  have hrm := rmass_eq τ 5
  rw [List.sum_map_mul_left, h120] at hrm
  rw [h120] at horb
  have hmain : ∑ c ∈ Sq 5, Real.log (x X) / 120 * (Kq τ X c * ((Real.log (x X) / 641) ^ 5 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 5) *
        Uk 5 (psiW X A B) (∑ i, (c i : ℝ))))) ≤
      (B - A) * (ds4RMassK τ 5 + 641 / 120 * 8974 * (∑ c ∈ Sq 5, wk τ c) / Real.log (x X)) := by
    have hk : 3 * (641 - wq X A) + (wq X B - wq X A) ≤ 8974 / Real.log (x X) := by
      have : 8974 / Real.log (x X) = 3 * (2564 / Real.log (x X)) + 1282 / Real.log (x X) := by ring
      linarith
    calc _ ≤ ∑ c ∈ Sq 5, (B - A) * (641 / 120) * (gLk τ 5 (List.ofFn c) +
          wk τ c * (3 * (641 - wq X A) + (wq X B - wq X A))) :=
        Finset.sum_le_sum fun c hc => tuple5 τ hx hA hAB hAx hc
      _ = (B - A) * (641 / 120) * (∑ c ∈ Sq 5, gLk τ 5 (List.ofFn c) +
          (∑ c ∈ Sq 5, wk τ c) * (3 * (641 - wq X A) + (wq X B - wq X A))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (B - A) * (641 / 120) * (((ds4OverBoxes 5).map fun b =>
            (120 : ℝ) / (dsSym b : ℝ) * gLk τ 5 b).sum +
          (∑ c ∈ Sq 5, wk τ c) * (8974 / Real.log (x X))) :=
        mul_le_mul_of_nonneg_left (add_le_add horb (mul_le_mul_of_nonneg_left hk hW0))
          (mul_nonneg hBA (by norm_num))
      _ = _ := by rw [← hrm]; ring
  have hthin := thin5_le hx hZ hlog hAB
  calc Real.log (x X) / 120 * (ds4Cont5 τ X B - ds4Cont5 τ X A) ≤ _ := h1
    _ ≤ (B - A) * (ds4RMassK τ 5 + 641 / 120 * 8974 * (∑ c ∈ Sq 5, wk τ c) / Real.log (x X)) +
        (B - A) * (256 * 559 ^ 5 * 5 * 3 / (120 * 641 ^ 3) * (641 / 83) ^ 5 / Real.log (x X)) :=
      add_le_add hmain hthin
    _ = _ := by unfold Er5; ring

end Ds4Am

open Ds4Am

/-- five factors: the mass of the profile of `R₅`. -/
theorem ds4_rho_mass5_of : ds4_rho_mass5 := by
  intro τ _ η hη
  refine close_gen (rmass5_nonneg τ) (Er5_pos τ) (fun X => ∑ n ∈ Finset.Icc 1 (Y X), ds4Rho5 τ X n)
    (fun X hX => ?_) hη
  have hX16 : 16 ≤ X := by omega
  obtain ⟨hZ, hZx, hx, hlog⟩ := zQ_facts hX16
  have hx100 : (100 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hC : 0 ≤ ds4RMassK τ 5 + Er5 τ / Real.log (x X) :=
    add_nonneg (rmass5_nonneg τ) (div_nonneg (Er5_pos τ).le (Real.log_nonneg hx.le))
  refine rho_sum_gen hx100 (ds4Cont5 τ X) (Real.log (x X) / 120) _ hC ?_
  intro n hn
  obtain ⟨hA, hAB, hA5, hAx, hB3⟩ := AB_facts hx100 hn
  simpa only [sub_sub_cancel, one_mul] using core5 τ hx hZ hZx hlog hA hAB hA5 hAx hB3

end

end Goldbach
