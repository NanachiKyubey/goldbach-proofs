import Goldbach.DoubleSieve3ProfileMassTwo

/-! # Double sieve 3 · A2m: profile mass (Lemma R5)

Aggregator of the module and the two-factor theorem.

```lean
theorem Goldbach.ds3_rho_mass5_of : ds3_rho_mass5   -- `DoubleSieve3ProfileMassFive`
theorem Goldbach.ds3_rho_mass2_of : ds3_rho_mass2   -- this file
```
-/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds3Am

open DsA1

/-- The error constant for two factors. -/
def Er2 (τ : DSTable) : ℝ :=
  524 / 2 * 2096 * (∑ c ∈ Sq 2, wk τ c) + 256 * 457 ^ 2 * 3 * (131 / 17) ^ 2

lemma Er2_pos (τ : DSTable) : 0 < Er2 τ := by
  unfold Er2
  have : 0 ≤ ∑ c ∈ Sq 2, wk τ c := Finset.sum_nonneg fun c _ => wk_nonneg τ c
  positivity

lemma rmass2_nonneg (τ : DSTable) : 0 ≤ ds3RMassK τ 2 := by
  rw [← rmass_eq]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hl, hlo⟩ := boxes_sound 2 _ _ _ b hb
  have := gL2_nonneg τ b hl hlo
  have := dsSym_pos b
  positivity

/-- One ordered pair. -/
lemma tuple2 (τ : DSTable) {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hAx : A ≤ x X) {c : Fin 2 → ℕ} (hc : c ∈ Sq 2) :
    Real.log (x X) / 2 * (Kq τ X c * ((Real.log (x X) / 524) ^ 2 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 2) *
        Uk 2 (psiW X A B) (∑ i, (c i : ℝ))))) ≤
      (B - A) * (524 / 2) * (gLk τ 2 (List.ofFn c) + wk τ c * (524 - wq X A)) := by
  have hl := Real.log_pos hx
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hw := wk_nonneg τ c
  have hc44 : ∀ i, 68 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
  have has := av_sum_le (by norm_num : 2 ≤ 69) hc44
  have hδ0 : 0 ≤ 524 - wq X A := by
    have := wq_mono hx hA hAx
    rw [wq_x hx] at this
    linarith
  set a := ∑ i, av c i with ha
  set v := ∑ i, (c i : ℝ) with hv
  have e1 : Real.log (x X) / 2 * (Kq τ X c * ((Real.log (x X) / 524) ^ 2 *
      ((1 - a * (wq X A - v) / 2) * Uk 2 (psiW X A B) v))) =
      Real.log (x X) / 2 * wk τ c * ((1 - a * (wq X A - v) / 2) * Uk 2 (psiW X A B) v) := by
    rw [Kq_eq_wk]; field_simp
  rw [e1]
  by_cases hR : ds3RNum τ 2 (List.ofFn c) = 0
  · have hw0 : wk τ c = 0 := by unfold wk; rw [hR]; simp
    have hg0 : gLk τ 2 (List.ofFn c) = 0 := by unfold gLk; rw [hR]; simp
    rw [hw0, hg0]; simp
  obtain ⟨-, s1, s2⟩ := ds3RNum_supp hR
  have hsum : (List.ofFn c).sum = ∑ i, c i := List.sum_ofFn
  rw [hsum] at s1 s2
  have hσ : 524 - ∑ i, c i = 1 := by omega
  have hvv : v = 523 := by
    have : ∑ i, c i = 523 := by omega
    rw [hv]
    have h2 : ((∑ i, c i : ℕ) : ℝ) = 523 := by rw [this]; norm_num
    rw [← h2]; push_cast; rfl
  set V := Fk 1 (wq X B - v) - Fk 1 (wq X A - 1 - v) with hV
  have hV0 : 0 ≤ V := sub_nonneg.mpr (Fk_mono 1 (by linarith [wq_mono hx hA hAB]))
  have hV1 : V ≤ 1 := by
    linarith [Fk_le_one 1 (wq X B - v), Fk_nonneg 1 (wq X A - 1 - v)]
  have hU := u_le hx hA hAB 1 v
  set p := 1 - 1 / 2 * a with hp
  have hp0 : 0 ≤ p := by rw [hp]; linarith [has.2]
  have ecoef : 1 - a * (wq X A - v) / 2 = p + a * (524 - wq X A) / 2 := by
    rw [hp, hvv]; ring
  have hg : gLk τ 2 (List.ofFn c) = wk τ c * p := by
    unfold gLk wk
    rw [asym2_fn hc44, hsum, hσ, ← ha]
    have : ds3IH 2 1 = 1 := by simp [ds3IH]
    rw [this, hp]; push_cast; ring
  have hcoef0 : 0 ≤ p + a * (524 - wq X A) / 2 :=
    add_nonneg hp0 (div_nonneg (mul_nonneg has.1 hδ0) (by norm_num))
  have hK0 : 0 ≤ Real.log (x X) / 2 * wk τ c := mul_nonneg (by positivity) hw
  have hsl : (p + a * (524 - wq X A) / 2) * V ≤ p + (524 - wq X A) := by
    have h1 : (p + a * (524 - wq X A) / 2) * V ≤ (p + a * (524 - wq X A) / 2) * 1 :=
      mul_le_mul_of_nonneg_left hV1 hcoef0
    have h2 : a * (524 - wq X A) ≤ 1 * (524 - wq X A) := mul_le_mul_of_nonneg_right has.2 hδ0
    linarith
  rw [ecoef, hg]
  calc Real.log (x X) / 2 * wk τ c * ((p + a * (524 - wq X A) / 2) * Uk 2 (psiW X A B) v)
      ≤ Real.log (x X) / 2 * wk τ c * ((p + a * (524 - wq X A) / 2) *
          (524 / Real.log (x X) * (B - A) * V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hcoef0) hK0
    _ = (B - A) * (524 / 2) * (wk τ c * ((p + a * (524 - wq X A) / 2) * V)) := by
        field_simp
    _ ≤ (B - A) * (524 / 2) * (wk τ c * (p + (524 - wq X A))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl hw)
          (mul_nonneg hBA (by norm_num))
    _ = _ := by ring

/-- The thin part. -/
lemma thin2_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hAB : A ≤ B) :
    Real.log (x X) / 2 * (256 / Real.log (zQ X) ^ 2 * (457 ^ 2 * 2 *
      ((Real.log (x X) / 524) ^ 2 * (wq X 4 * (524 / Real.log (x X) * (B - A)))))) ≤
      (B - A) * (256 * 457 ^ 2 * 3 * (131 / 17) ^ 2 / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have hlz : 0 < Real.log (zQ X) := Real.log_pos (by linarith)
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  set ℓ := Real.log (x X) with hℓ
  have hw4 : wq X 4 ≤ 1572 / ℓ := by
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    unfold wq
    rw [← hℓ, div_le_div_iff_of_pos_right hl]; linarith
  have hw40 : 0 ≤ wq X 4 := wq_nonneg hx (by norm_num)
  have hinv : 1 / Real.log (zQ X) ^ 2 ≤ (131 / 17) ^ 2 / ℓ ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hlz 2) (pow_pos hl 2)]
    have h := pow_le_pow_left₀ (by positivity) hlog 2
    have e : (131 / 17 : ℝ) ^ 2 * (17 / 131 * ℓ) ^ 2 = ℓ ^ 2 := by rw [← mul_pow]; ring_nf
    nlinarith [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (131 / 17) ^ 2 by positivity)]
  have hprod := mul_le_mul hw4 hinv (by positivity) (by positivity)
  set K0 : ℝ := 256 * 457 ^ 2 * 2 / (2 * 524) with hK0
  have hK0pos : 0 ≤ (B - A) * K0 * ℓ ^ 2 := by
    rw [hK0]; exact mul_nonneg (mul_nonneg hBA (by positivity)) (by positivity)
  calc ℓ / 2 * (256 / Real.log (zQ X) ^ 2 * (457 ^ 2 * 2 *
        ((ℓ / 524) ^ 2 * (wq X 4 * (524 / ℓ * (B - A))))))
      = (B - A) * K0 * ℓ ^ 2 * (wq X 4 * (1 / Real.log (zQ X) ^ 2)) := by
        rw [hK0]; field_simp
    _ ≤ (B - A) * K0 * ℓ ^ 2 * (1572 / ℓ * ((131 / 17) ^ 2 / ℓ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod hK0pos
    _ = _ := by rw [hK0]; field_simp; ring

/-- The core estimate. -/
theorem core2 (τ : DSTable) {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zQ X) (hZx : zQ X ≤ x X)
    (hlog : 17 / 131 * Real.log (x X) ≤ Real.log (zQ X)) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hA5 : x X ≤ 5 * A) (hAx : A ≤ x X) (hB3 : B ≤ 3 * A) :
    Real.log (x X) / 2 * (ds3Cont2 τ X B - ds3Cont2 τ X A) ≤
      (B - A) * (ds3RMassK τ 2 + Er2 τ / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  obtain ⟨⟨hδ0, hδ⟩, -⟩ := dw_bounds hx hA hAB hA5 hAx hB3
  have hint := int2 τ hx hZ hZx hlog hA hAB
  have h1 := mul_le_mul_of_nonneg_left hint (show 0 ≤ Real.log (x X) / 2 by positivity)
  rw [mul_add, Finset.mul_sum] at h1
  have hW0 : 0 ≤ ∑ c ∈ Sq 2, wk τ c := Finset.sum_nonneg fun c _ => wk_nonneg τ c
  have horb := orbit_sum_le 2 (gLk τ 2) (gLk_perm τ 2) (gL2_nonneg τ) (fun b h => gLk_supp h)
  have h2f : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  have hrm := rmass_eq τ 2
  rw [List.sum_map_mul_left, h2f] at hrm
  rw [h2f] at horb
  have hmain : ∑ c ∈ Sq 2, Real.log (x X) / 2 * (Kq τ X c * ((Real.log (x X) / 524) ^ 2 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 2) *
        Uk 2 (psiW X A B) (∑ i, (c i : ℝ))))) ≤
      (B - A) * (ds3RMassK τ 2 + 524 / 2 * 2096 * (∑ c ∈ Sq 2, wk τ c) / Real.log (x X)) := by
    calc _ ≤ ∑ c ∈ Sq 2, (B - A) * (524 / 2) * (gLk τ 2 (List.ofFn c) +
          wk τ c * (524 - wq X A)) :=
        Finset.sum_le_sum fun c hc => tuple2 τ hx hA hAB hAx hc
      _ = (B - A) * (524 / 2) * (∑ c ∈ Sq 2, gLk τ 2 (List.ofFn c) +
          (∑ c ∈ Sq 2, wk τ c) * (524 - wq X A)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (B - A) * (524 / 2) * (((ds3OverBoxes 2).map fun b =>
            (2 : ℝ) / (dsSym b : ℝ) * gLk τ 2 b).sum +
          (∑ c ∈ Sq 2, wk τ c) * (2096 / Real.log (x X))) :=
        mul_le_mul_of_nonneg_left (add_le_add horb (mul_le_mul_of_nonneg_left hδ hW0))
          (mul_nonneg hBA (by norm_num))
      _ = _ := by rw [← hrm]; ring
  have hthin := thin2_le hx hZ hlog hAB
  calc Real.log (x X) / 2 * (ds3Cont2 τ X B - ds3Cont2 τ X A) ≤ _ := h1
    _ ≤ (B - A) * (ds3RMassK τ 2 + 524 / 2 * 2096 * (∑ c ∈ Sq 2, wk τ c) / Real.log (x X)) +
        (B - A) * (256 * 457 ^ 2 * 3 * (131 / 17) ^ 2 / Real.log (x X)) :=
      add_le_add hmain hthin
    _ = _ := by unfold Er2; ring

end Ds3Am

open Ds3Am

/-- two factors: the mass of the profile of `R₂`. -/
theorem ds3_rho_mass2_of : ds3_rho_mass2 := by
  intro τ _ η hη
  refine close_gen (rmass2_nonneg τ) (Er2_pos τ) (fun X => ∑ n ∈ Finset.Icc 1 (Y X), ds3Rho2 τ X n)
    (fun X hX => ?_) hη
  have hX16 : 16 ≤ X := by omega
  obtain ⟨hZ, hZx, hx, hlog⟩ := zQ_facts hX16
  have hx100 : (100 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  obtain ⟨hA, hAB, hA5, hAx, hB3, -⟩ := AB_facts hx100
  have hmono : Monotone (ds3Cont2 τ X) := fun y y' hy => cont2_mono τ hx hZ hZx hlog hy
  have hsum := rho_sum_gen hX16 hmono
    (show 0 ≤ Real.log (x X) / 2 from div_nonneg (Real.log_nonneg hx.le) (by norm_num))
  exact hsum.trans (core2 τ hx hZ hZx hlog hA hAB hA5 hAx hB3)

end

end Goldbach
