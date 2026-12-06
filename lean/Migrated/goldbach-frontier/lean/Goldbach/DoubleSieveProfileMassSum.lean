import Goldbach.DoubleSieveProfileMassN4

/-! # Double sieve · A1: the integrals of the three parts of `Q`

With `w A = 300 log A / log x`:
* `N4 mainF ≤ Σ_c Kc c (log x/300)^4 (Fk 4 (w A - Σc) - Fk 4 (w A - Σc - 1) + 2 (w B - w A))`;
* `N4 thinOut ≤ kap · 4 · (261 log 4) · (log x)^3`;
* `N4 thinIn ≤ kap · 261^5 · (log x/300)^4 · (w (4B) - w A)`. -/

namespace Goldbach

open MeasureTheory Set Finset
open scoped Classical

noncomputable section

namespace DsA1

lemma wl_cA {X : ℕ} (hx : 1 < x X) (c : ℕ) : wl X (cA X c) = c := wl_exp X hx _
lemma wl_cB {X : ℕ} (hx : 1 < x X) (c : ℕ) : wl X (cB X c) = (c : ℝ) + 1 := wl_exp X hx _

lemma lam_bound {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X) {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (c₁ c₂ c₃ c₄ : ℕ) :
    N4 (zR X) (x X) (lamF X c₁ c₂ c₃ c₄ α β) ≤ (Real.log (x X) / 300) ^ 4 *
      (Fk 4 (wl X β - (c₁ + c₂ + c₃ + c₄ : ℝ)) - Fk 4 (wl X α - (c₁ + c₂ + c₃ + c₄ : ℝ))) := by
  have h := lam_le hx hZ hZx hα hαβ c₁ c₂ c₃ c₄
  rw [lev_four] at h
  have e : (0 + (c₄ : ℝ) + c₃ + c₂ + c₁) = c₁ + c₂ + c₃ + c₄ := by ring
  rwa [e] at h

lemma combine {L a b k s N₁ N₂ N₃ : ℝ} (hL : 0 ≤ L) (hab : a ≤ b)
    (h₁ : N₁ ≤ L * (Fk 4 (a - k - s) - Fk 4 (b - (k + 1) - s)))
    (h₂ : N₂ ≤ L * (Fk 4 (b - (k + 1) - s) - Fk 4 (a - (k + 1) - s)))
    (h₃ : N₃ ≤ L * (Fk 4 (b - k - s) - Fk 4 (a - k - s))) :
    N₁ + N₂ + N₃ ≤ L * (Fk 4 (a - (s + k)) - Fk 4 (a - (s + k) - 1) + 2 * (b - a)) := by
  have m1 : Fk 4 (a - k - s) - Fk 4 (b - (k + 1) - s) ≤
      Fk 4 (a - (s + k)) - Fk 4 (a - (s + k) - 1) := by
    have := Fk_mono 4 (show a - (s + k) - 1 ≤ b - (k + 1) - s by linarith)
    rw [show a - k - s = a - (s + k) by ring]
    linarith
  have m2 : Fk 4 (b - (k + 1) - s) - Fk 4 (a - (k + 1) - s) ≤ b - a := by
    have := Fk_lip 4 (by norm_num) (b - (k + 1) - s) (a - (k + 1) - s)
    rw [show b - (k + 1) - s - (a - (k + 1) - s) = b - a by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)] at this
    exact (le_abs_self _).trans this
  have m3 : Fk 4 (b - k - s) - Fk 4 (a - k - s) ≤ b - a := by
    have := Fk_lip 4 (by norm_num) (b - k - s) (a - k - s)
    rw [show b - k - s - (a - k - s) = b - a by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ b - a by linarith)] at this
    exact (le_abs_self _).trans this
  have e1 := mul_le_mul_of_nonneg_left m1 hL
  have e2 := mul_le_mul_of_nonneg_left m2 hL
  have e3 := mul_le_mul_of_nonneg_left m3 hL
  nlinarith

lemma card_S4 : S4.card = 261 ^ 4 := by
  unfold S4; rw [Fintype.card_piFinset]; simp

lemma N4_mainF_le {τ : DSTable} {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hratio : B ≤ A * Real.exp (Real.log (x X) / 300)) :
    N4 (zR X) (x X) (mainF τ X A B) ≤ ∑ c ∈ S5, Kc τ X c * ((Real.log (x X) / 300) ^ 4 *
      (Fk 4 (wl X A - ∑ i, (c i : ℝ)) - Fk 4 (wl X A - ∑ i, (c i : ℝ) - 1) +
        2 * (wl X B - wl X A))) := by
  have hl : 0 ≤ Real.log (x X) / 300 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have hB : 0 < B := hA.trans_le hAB
  have hwAB : wl X A ≤ wl X B := wl_mono hx hA hAB
  unfold mainF
  rw [N4_sum S5 (fun c _ => Good4.const_mul (((good4_lamF hZ _ _ _ _ _ _).add
    (good4_lamF hZ _ _ _ _ _ _)).add (good4_lamF hZ _ _ _ _ _ _))) hZx]
  refine sum_le_sum fun c _ => ?_
  rw [N4_const_mul, N4_add ((good4_lamF hZ _ _ _ _ _ _).add (good4_lamF hZ _ _ _ _ _ _))
    (good4_lamF hZ _ _ _ _ _ _) hZx, N4_add (good4_lamF hZ _ _ _ _ _ _)
    (good4_lamF hZ _ _ _ _ _ _) hZx]
  refine mul_le_mul_of_nonneg_left ?_ (Kc_nonneg τ X hx c)
  have hcA := cA_pos X (c 4)
  have hcB : 0 < cB X (c 4) := Real.exp_pos _
  have hAB' : cB X (c 4) = cA X (c 4) * Real.exp (Real.log (x X) / 300) := by
    unfold cA cB; rw [← Real.exp_add]; congr 1; ring
  -- the three ranges
  have hM : B / cB X (c 4) ≤ A / cA X (c 4) := by
    rw [div_le_div_iff₀ hcB hcA, hAB']; nlinarith
  have h1 := lam_bound hx hZ hZx (div_pos hB hcB) hM (c 0) (c 1) (c 2) (c 3)
  have h2 := lam_bound hx hZ hZx (div_pos hA hcB) (div_le_div_of_nonneg_right hAB hcB.le)
    (c 0) (c 1) (c 2) (c 3)
  have h3 := lam_bound hx hZ hZx (div_pos hA hcA) (div_le_div_of_nonneg_right hAB hcA.le)
    (c 0) (c 1) (c 2) (c 3)
  rw [wl_div hA hcA, wl_div hB hcB, wl_cA hx, wl_cB hx] at h1
  rw [wl_div hA hcB, wl_div hB hcB, wl_cB hx] at h2
  rw [wl_div hA hcA, wl_div hB hcA, wl_cA hx] at h3
  have hsum : ∑ i, (c i : ℝ) = ((c 0 : ℝ) + c 1 + c 2 + c 3) + c 4 := by rw [Fin.sum_univ_five]
  rw [hsum]
  exact combine (pow_nonneg hl 4) hwAB h1 h2 h3

lemma N4_thinIn_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    N4 (zR X) (x X) (thinIn X A B) ≤
      kap X * (261 ^ 5 * ((Real.log (x X) / 300) ^ 4 * (wl X (4 * B) - wl X A))) := by
  have hl : 0 ≤ Real.log (x X) / 300 := div_nonneg (Real.log_nonneg hx.le) (by norm_num)
  have hB : 0 < B := hA.trans_le hAB
  unfold thinIn
  rw [N4_const_mul, N4_sum _ (fun c' _ => Good4.sum _ fun d _ => good4_lamF hZ _ _ _ _ _ _) hZx]
  refine mul_le_mul_of_nonneg_left ?_ (kap_nonneg X hZ)
  have hterm : ∀ c' : ℕ, ∀ d : Fin 4 → ℕ, N4 (zR X) (x X) (lamF X (d 0) (d 1) (d 2) (d 3)
      (A / cB X c') (4 * B / cB X c')) ≤ (Real.log (x X) / 300) ^ 4 * (wl X (4 * B) - wl X A) := by
    intro c' d
    have hp : 0 < cB X c' := Real.exp_pos _
    have h := lam_bound hx hZ hZx (α := A / cB X c') (β := 4 * B / cB X c') (div_pos hA hp)
      (div_le_div_of_nonneg_right (by linarith) hp.le) (d 0) (d 1) (d 2) (d 3)
    rw [wl_div hA hp, wl_div (by linarith) hp] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hl 4))
    have := Fk_lip 4 (by norm_num) (wl X (4 * B) - wl X (cB X c') - ((d 0 : ℝ) + d 1 + d 2 + d 3))
      (wl X A - wl X (cB X c') - ((d 0 : ℝ) + d 1 + d 2 + d 3))
    have hw := wl_mono hx hA (show A ≤ 4 * B by linarith)
    rw [show wl X (4 * B) - wl X (cB X c') - ((d 0 : ℝ) + d 1 + d 2 + d 3) -
      (wl X A - wl X (cB X c') - ((d 0 : ℝ) + d 1 + d 2 + d 3)) = wl X (4 * B) - wl X A by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ wl X (4 * B) - wl X A by linarith)] at this
    exact (le_abs_self _).trans this
  calc ∑ c' ∈ Finset.Icc 40 300, N4 (zR X) (x X) (fun a b c d => ∑ d' ∈ S4,
        lamF X (d' 0) (d' 1) (d' 2) (d' 3) (A / cB X c') (4 * B / cB X c') a b c d)
      = ∑ c' ∈ Finset.Icc 40 300, ∑ d ∈ S4, N4 (zR X) (x X) (lamF X (d 0) (d 1) (d 2) (d 3)
          (A / cB X c') (4 * B / cB X c')) :=
        sum_congr rfl fun c' _ => N4_sum _ (fun d _ => good4_lamF hZ _ _ _ _ _ _) hZx
    _ ≤ ∑ _c' ∈ Finset.Icc 40 300, ∑ _d ∈ S4,
          (Real.log (x X) / 300) ^ 4 * (wl X (4 * B) - wl X A) :=
        sum_le_sum fun c' _ => sum_le_sum fun d _ => hterm c' d
    _ = _ := by
        rw [sum_const, sum_const, card_S4, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring

lemma N4_thinOut_le {X : ℕ} (hx : 1 < x X) (hZ : 2 ≤ zR X) (hZx : zR X ≤ x X)
    (hlog : 2 / 15 * Real.log (x X) ≤ Real.log (zR X)) :
    N4 (zR X) (x X) (thinOut X) ≤ kap X * (4 * ((261 * Real.log 4) * Real.log (x X) ^ 3)) := by
  set I1 := ∫ t in zR X..x X, t⁻¹
  set Ith := ∫ t in zR X..x X, th X t * t⁻¹
  have hI1 : 0 ≤ I1 := intervalIntegral.integral_nonneg hZx fun t ht =>
    inv_nonneg.mpr (by linarith [ht.1])
  have hIth : 0 ≤ Ith := intervalIntegral.integral_nonneg hZx fun t ht =>
    mul_nonneg (th_nonneg X t) (inv_nonneg.mpr (by linarith [ht.1]))
  have hI1' : I1 ≤ Real.log (x X) := int_inv_le hZ hZx
  have hIth' : Ith ≤ 261 * Real.log 4 := by
    have := int_th_le hx hlog hZ hZx
    simpa only [div_eq_mul_inv] using this
  have p1 : N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 0) / (a * b * c * d)) =
      Ith * I1 * I1 * I1 := by
    have e : (fun a b c d : ℝ => th X (![a, b, c, d] 0) / (a * b * c * d)) =
        fun a b c d => (th X a * a⁻¹) * b⁻¹ * c⁻¹ * d⁻¹ := by
      funext a b c d; simp only [Matrix.cons_val_zero]; ring
    rw [e, N4_prod4]
  have p2 : N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 1) / (a * b * c * d)) =
      I1 * Ith * I1 * I1 := by
    have e : (fun a b c d : ℝ => th X (![a, b, c, d] 1) / (a * b * c * d)) =
        fun a b c d => a⁻¹ * (th X b * b⁻¹) * c⁻¹ * d⁻¹ := by
      funext a b c d
      have : (![a, b, c, d] 1) = b := rfl
      rw [this]; ring
    rw [e, N4_prod4]
  have p3 : N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 2) / (a * b * c * d)) =
      I1 * I1 * Ith * I1 := by
    have e : (fun a b c d : ℝ => th X (![a, b, c, d] 2) / (a * b * c * d)) =
        fun a b c d => a⁻¹ * b⁻¹ * (th X c * c⁻¹) * d⁻¹ := by
      funext a b c d
      have : (![a, b, c, d] 2) = c := rfl
      rw [this]; ring
    rw [e, N4_prod4]
  have p4 : N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 3) / (a * b * c * d)) =
      I1 * I1 * I1 * Ith := by
    have e : (fun a b c d : ℝ => th X (![a, b, c, d] 3) / (a * b * c * d)) =
        fun a b c d => a⁻¹ * b⁻¹ * c⁻¹ * (th X d * d⁻¹) := by
      funext a b c d
      have : (![a, b, c, d] 3) = d := rfl
      rw [this]; ring
    rw [e, N4_prod4]
  have hsplit : N4 (zR X) (x X) (thinOut X) = kap X *
      (N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 0) / (a * b * c * d)) +
       N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 1) / (a * b * c * d)) +
       N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 2) / (a * b * c * d)) +
       N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 3) / (a * b * c * d))) := by
    unfold thinOut
    rw [N4_const_mul]
    change kap X * N4 (zR X) (x X) (fun a b c d => th X (![a, b, c, d] 0) / (a * b * c * d) +
      th X (![a, b, c, d] 1) / (a * b * c * d) + th X (![a, b, c, d] 2) / (a * b * c * d) +
      th X (![a, b, c, d] 3) / (a * b * c * d)) = _
    rw [N4_add (((good4_th_div hZ 0).add (good4_th_div hZ 1)).add
      (good4_th_div hZ 2)) (good4_th_div hZ 3) hZx, N4_add ((good4_th_div hZ 0).add
      (good4_th_div hZ 1)) (good4_th_div hZ 2) hZx, N4_add (good4_th_div hZ 0)
      (good4_th_div hZ 1) hZx]
  rw [hsplit, p1, p2, p3, p4]
  refine mul_le_mul_of_nonneg_left ?_ (kap_nonneg X hZ)
  have h3 : I1 ^ 3 ≤ Real.log (x X) ^ 3 := pow_le_pow_left₀ hI1 hI1' 3
  have h4 : Ith * I1 ^ 3 ≤ (261 * Real.log 4) * Real.log (x X) ^ 3 :=
    mul_le_mul hIth' h3 (pow_nonneg hI1 3) (by positivity)
  nlinarith [h4]

end DsA1

end

end Goldbach
