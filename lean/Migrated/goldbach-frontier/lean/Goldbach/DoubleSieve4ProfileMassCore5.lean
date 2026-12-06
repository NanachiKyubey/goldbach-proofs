import Goldbach.DoubleSieve4ProfileMassWgt

/-! # Double sieve 4 · A2m: the core estimate for five factors

`(log x/120)(ds4Cont5 B - ds4Cont5 A) ≤ (B - A)(ds4RMassK τ 5 + E/log x)` (`core5`): per ordered
tuple the slice factor `1 - (u/5)(e₁ - e₂)`, `u = w(A) - Σc ∈ [σ - δ, σ]`, times the Irwin–Hall
slice volume near `σ = 641 - Σc`; then the orbit count. -/

namespace Goldbach

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Ds4Am

open DsA1

/-- Weight of an ordered tuple without the slice factors. -/
def wk (τ : DSTable) {k : ℕ} (c : Fin k → ℕ) : ℝ :=
  (ds4RNum τ k (List.ofFn c) : ℝ) / 100000000 / ∏ i, (c i : ℝ)

lemma wk_nonneg (τ : DSTable) {k : ℕ} (c : Fin k → ℕ) : 0 ≤ wk τ c := by
  unfold wk
  exact div_nonneg (rnum_div_nonneg τ k _) (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)

lemma Kq_eq_wk (τ : DSTable) (X : ℕ) {k : ℕ} (c : Fin k → ℕ) :
    Kq τ X c = wk τ c * (641 / Real.log (x X)) ^ k := by
  unfold Kq wk; ring

lemma wq_x {X : ℕ} (hx : 1 < x X) : wq X (x X) = 641 := by
  have hl := Real.log_pos hx
  unfold wq; field_simp

/-- Logarithmic sizes of the window. -/
lemma dw_bounds {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hA5 : x X ≤ 5 * A) (hAx : A ≤ x X) (hB3 : B ≤ 3 * A) :
    (0 ≤ 641 - wq X A ∧ 641 - wq X A ≤ 2564 / Real.log (x X)) ∧
      (0 ≤ wq X B - wq X A ∧ wq X B - wq X A ≤ 1282 / Real.log (x X)) := by
  have hl := Real.log_pos hx
  have hx0 : 0 < x X := by linarith
  have hB : 0 < B := hA.trans_le hAB
  have h1 := wq_mono hx hA hAx
  rw [wq_x hx] at h1
  have h2 : 641 - wq X A = 641 * Real.log (x X / A) / Real.log (x X) := by
    unfold wq; rw [Real.log_div hx0.ne' hA.ne']; field_simp
  have h3 : Real.log (x X / A) ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hA)
    have : x X / A ≤ 5 := by rw [div_le_iff₀ hA]; linarith
    linarith
  have h4 : wq X B - wq X A = 641 * Real.log (B / A) / Real.log (x X) := by
    rw [← wq_div hB hA]; rfl
  have h5 : Real.log (B / A) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (div_pos hB hA)
    have : B / A ≤ 3 := by rw [div_le_iff₀ hA]; linarith
    linarith
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith [wq_mono hx hA hAB], ?_⟩⟩
  · rw [h2, div_le_div_iff_of_pos_right hl]; linarith
  · rw [h4, div_le_div_iff_of_pos_right hl]; linarith

/-- The elementary inequality behind the error terms. -/
lemma slice_arith {p a δ dw V I : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (ha : 0 ≤ a ∧ a ≤ 1) (hδ : 0 ≤ δ)
    (hdw : 0 ≤ dw) (hV : 0 ≤ V ∧ V ≤ 1) (hVI : V ≤ I + 2 * δ + dw) :
    (p + a * δ / 5) * V ≤ p * I + (3 * δ + dw) := by
  have h1 := mul_le_mul_of_nonneg_left hVI hp.1
  have h2 : p * (2 * δ + dw) ≤ 1 * (2 * δ + dw) :=
    mul_le_mul_of_nonneg_right hp.2 (by linarith)
  have h3 : a * δ / 5 * V ≤ δ := by
    have : a * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right ha.2 hδ
    have h4 : a * δ / 5 ≤ δ := by linarith
    calc a * δ / 5 * V ≤ δ * 1 := mul_le_mul h4 hV.2 hV.1 hδ
      _ = δ := mul_one δ
  nlinarith

/-- One ordered tuple. -/
lemma tuple5 (τ : DSTable) {X : ℕ} (hx : 1 < x X) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hAx : A ≤ x X) {c : Fin 5 → ℕ} (hc : c ∈ Sq 5) :
    Real.log (x X) / 120 * (Kq τ X c * ((Real.log (x X) / 641) ^ 5 *
      ((1 - (∑ i, av c i) * (wq X A - ∑ i, (c i : ℝ)) / 5) *
        Uk 5 (psiW X A B) (∑ i, (c i : ℝ))))) ≤
      (B - A) * (641 / 120) * (gLk τ 5 (List.ofFn c) +
        wk τ c * (3 * (641 - wq X A) + (wq X B - wq X A))) := by
  have hl := Real.log_pos hx
  have hBA : 0 ≤ B - A := sub_nonneg.mpr hAB
  have hw := wk_nonneg τ c
  have hc44 : ∀ i, 83 ≤ c i := fun i => (Finset.mem_Icc.mp (mem_Sq.mp hc i)).1
  have has := av_sum_le (by norm_num : 5 ≤ 84) hc44
  have hδ0 : 0 ≤ 641 - wq X A := by
    have := wq_mono hx hA hAx
    rw [wq_x hx] at this
    linarith
  have hdw0 : 0 ≤ wq X B - wq X A := by linarith [wq_mono hx hA hAB]
  set a := ∑ i, av c i with ha
  set v := ∑ i, (c i : ℝ) with hv
  have e1 : Real.log (x X) / 120 * (Kq τ X c * ((Real.log (x X) / 641) ^ 5 *
      ((1 - a * (wq X A - v) / 5) * Uk 5 (psiW X A B) v))) =
      Real.log (x X) / 120 * wk τ c * ((1 - a * (wq X A - v) / 5) * Uk 5 (psiW X A B) v) := by
    rw [Kq_eq_wk]; field_simp
  rw [e1]
  by_cases hR : ds4RNum τ 5 (List.ofFn c) = 0
  · have hw0 : wk τ c = 0 := by unfold wk; rw [hR]; simp
    have hg0 : gLk τ 5 (List.ofFn c) = 0 := by unfold gLk; rw [hR]; simp
    rw [hw0, hg0]; simp
  obtain ⟨-, s1, s2⟩ := ds4RNum_supp hR
  have hsum : (List.ofFn c).sum = ∑ i, c i := List.sum_ofFn
  rw [hsum] at s1 s2
  have hσ1 : 1 ≤ 641 - ∑ i, c i := by omega
  have hσ4 : 641 - ∑ i, c i ≤ 4 := by omega
  have hcast : ((641 - ∑ i, c i : ℕ) : ℝ) = 641 - v := by
    rw [Nat.cast_sub (by omega), hv]; push_cast; ring
  have hσb : (1 : ℝ) ≤ ((641 - ∑ i, c i : ℕ) : ℝ) ∧ ((641 - ∑ i, c i : ℕ) : ℝ) ≤ 4 :=
    ⟨by exact_mod_cast hσ1, by exact_mod_cast hσ4⟩
  set σ : ℝ := ((641 - ∑ i, c i : ℕ) : ℝ) with hσ
  -- the slice volume
  have hIH := IH_near hσ1 hσ4 (wq X A - v)
  rw [← hσ, show wq X A - v - σ = -(641 - wq X A) by rw [hcast]; ring, abs_neg,
    abs_of_nonneg hδ0] at hIH
  have hlip := Fk_lip 4 (by norm_num) (wq X B - v) (wq X A - v)
  rw [show wq X B - v - (wq X A - v) = wq X B - wq X A by ring, abs_of_nonneg hdw0] at hlip
  set V := Fk 4 (wq X B - v) - Fk 4 (wq X A - 1 - v) with hV
  have hVI : V ≤ dsIH5 (641 - ∑ i, c i) + 2 * (641 - wq X A) + (wq X B - wq X A) := by
    have := (abs_le.mp hlip).2
    rw [hV, show wq X A - 1 - v = wq X A - v - 1 by ring]
    linarith
  have hV0 : 0 ≤ V := sub_nonneg.mpr (Fk_mono 4 (by linarith))
  have hV1 : V ≤ 1 := by
    linarith [Fk_le_one 4 (wq X B - v), Fk_nonneg 4 (wq X A - 1 - v)]
  have hU := u_le hx hA hAB 4 v
  have hU0 : 0 ≤ Uk 5 (psiW X A B) v := uk_nonneg (psiW_nonneg X A B) 5 v
  -- the slice factor
  set p := 1 - σ / 5 * a with hp
  have hp0 : 0 ≤ p := by
    have h45 : σ / 5 * a ≤ 4 / 5 * 1 :=
      mul_le_mul (by linarith [hσb.2]) has.2 has.1 (by norm_num)
    rw [hp]; linarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ σ / 5 * a := mul_nonneg (by linarith [hσb.1]) has.1
    linarith
  have ecoef : 1 - a * (wq X A - v) / 5 = p + a * (641 - wq X A) / 5 := by
    rw [hp, hcast]; ring
  have hg : gLk τ 5 (List.ofFn c) = wk τ c * (p * dsIH5 (641 - ∑ i, c i)) := by
    unfold gLk wk
    rw [asym5_fn hc44, hsum, ← hσ, ← ha]
    have : ds4IH 5 (641 - ∑ i, c i) = dsIH5 (641 - ∑ i, c i) := by simp [ds4IH]
    rw [this, hp]; ring
  have hcoef0 : 0 ≤ p + a * (641 - wq X A) / 5 :=
    add_nonneg hp0 (div_nonneg (mul_nonneg has.1 hδ0) (by norm_num))
  have hK0 : 0 ≤ Real.log (x X) / 120 * wk τ c := mul_nonneg (by positivity) hw
  have hsl := slice_arith ⟨hp0, hp1⟩ has hδ0 hdw0 ⟨hV0, hV1⟩ hVI
  rw [ecoef, hg]
  calc Real.log (x X) / 120 * wk τ c * ((p + a * (641 - wq X A) / 5) * Uk 5 (psiW X A B) v)
      ≤ Real.log (x X) / 120 * wk τ c * ((p + a * (641 - wq X A) / 5) *
          (641 / Real.log (x X) * (B - A) * V)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hcoef0) hK0
    _ = (B - A) * (641 / 120) * (wk τ c * ((p + a * (641 - wq X A) / 5) * V)) := by
        field_simp
    _ ≤ (B - A) * (641 / 120) * (wk τ c * (p * dsIH5 (641 - ∑ i, c i) +
          (3 * (641 - wq X A) + (wq X B - wq X A)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsl hw)
          (mul_nonneg hBA (by norm_num))
    _ = _ := by ring

end Ds4Am

end

end Goldbach
