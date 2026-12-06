import Goldbach.Linnik4PairsAuxCentre

/-!
# Module 4P · the per-class bounds and the class decomposition

* `offdiag_bound`: for `0 < c ≤ 2^ℓ` even and `t, t + c` units mod 3,
  `R3 X c t ≤ (3 + η) N · 2C₂ localMass3 c + η N` eventually (uniformly);
* `diag_bound`: `R3 X 0 t ≤ (N/2) (1 - β + η) log N` eventually;
* `subCount_fW_re`: `Re R_{f_W}(h) = Σ_{t = 1, 2} W(t) W(t + h) R3 X h t`.
All at the frozen cutoff `Q₂ X = ⌊x^(4999/10000)⌋`.
-/

namespace Goldbach

open Filter Finset Linnik Linnik5 Linnik4 ModelCount LinnikPairs
open scoped Classical Topology

noncomputable section

namespace Linnik4Pairs

local notation "Λv" => ArithmeticFunction.vonMangoldt

/-- The three error terms are `O(x^{0.9999} L⁴)`. -/
lemma error_terms {X : ℕ} (hX : 1 ≤ X) {C : ℝ} (hC : 0 ≤ C) :
    let W := weightTotal (Q₂ X)
    4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 + 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) +
      W ^ 2 + Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
      (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
  intro W
  have hx1 := PowerSavingShell.one_le_x hX
  have hx0 : 0 < x X := by linarith
  have hL1 : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hW0 : 0 ≤ W := weightTotal_nonneg _
  have hW := weightTotal_Q₂ hX
  set B := x X ^ (9999 / 10000 : ℝ) * L X ^ 4 with hB
  have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hβs : x X ^ beta4 * Real.sqrt (x X) = x X ^ (9999 / 10000 : ℝ) := by
    rw [hsq, ← Real.rpow_add hx0]; norm_num [beta4]
  have h2β : x X ^ beta4 * x X ^ beta4 ≤ x X ^ (9999 / 10000 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hsB : Real.sqrt (x X) ≤ x X ^ (9999 / 10000 : ℝ) := by
    rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog : Real.log (Y X) ≤ L X := by rw [y_cast, L]; linarith
  have hlog0 : 0 ≤ Real.log (Y X) := Real.log_natCast_nonneg _
  have hsY := PowerSavingGap.sqrt_Y_le X
  have hs0 : 0 ≤ Real.sqrt (x X) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ x X ^ beta4 := Real.rpow_nonneg hx0.le _
  have hL2 : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3 : L X ^ 3 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hB0 : 0 ≤ x X ^ (9999 / 10000 : ℝ) := Real.rpow_nonneg hx0.le _
  -- each term
  have e1 : 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤ 8 * B := by
    have : Real.log (Y X) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    calc 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
          gcongr
      _ ≤ 8 * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
          have := mul_le_mul hsB hL2 (by positivity) hB0
          nlinarith
  have e2 : 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) ≤ 6 * C * B := by
    calc 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) ≤
        2 * ((3 * x X ^ beta4 * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2)) := by gcongr
      _ = 6 * C * ((x X ^ beta4 * Real.sqrt (x X)) * L X ^ 4) := by ring
      _ = _ := by rw [hβs]
  have e3 : W ^ 2 ≤ 9 * B := by
    calc W ^ 2 ≤ (3 * x X ^ beta4 * L X ^ 2) ^ 2 := pow_le_pow_left₀ hW0 hW 2
      _ = 9 * ((x X ^ beta4 * x X ^ beta4) * L X ^ 4) := by ring
      _ ≤ 9 * B := by rw [hB]; gcongr
  have e4 : Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤ C * B := by
    calc Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
        L X * (C * Real.sqrt (x X) * L X ^ 2) := by gcongr
      _ = C * (Real.sqrt (x X) * L X ^ 3) := by ring
      _ ≤ C * B := by rw [hB]; gcongr
  linarith

lemma Y_sub_cast {X c : ℕ} (hc : c ≤ Y X) : ((Y X - c : ℕ) : ℝ) = (Y X : ℝ) - c :=
  Nat.cast_sub hc

theorem offdiag_bound (H : DirichletLZerosOnLine) (PB : PairBound3 selbergC₁) (hcut : lk_cutoff)
    (twin : lk_twin) (harith : lk_arithmetic) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c t : ℕ, 0 < c → c ≤ 2 ^ ell (Y X) → Even c → t < 3 → t % 3 ≠ 0 →
      (t + c) % 3 ≠ 0 →
      R3 X c t ≤ (3 + η) * (Y X : ℝ) * (2 * C₂ * localMass3 c) + η * Y X := by
  obtain ⟨C, hC, hLg⟩ := lam_model_class H
  obtain ⟨M, hM, hT⟩ := T3_approx twin
  filter_upwards [eventually_ge_atTop 3, eventually_three_Q₂,
    y_atTop.eventually (lam_lam_class harith PB (show 0 < η / 2 by positivity)),
    eventually_small_shifts hcut (show 0 < η / 2 by positivity),
    eventually_small_shifts hcut (show (0 : ℝ) < 1 / 2 by norm_num),
    divisor_small M hM (show 0 < η / 16 by positivity),
    budget (7 * C + 17) (show 0 < η / 8 by positivity)]
    with X hX hR3 hPB hshift hshift2 hdiv hbud
  intro c t hc hcl he ht3 ht hct
  have hsh0 : 0 ≤ 2 * C₂ * localMass3 c :=
    mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) (localMass3_nonneg c)
  have hN0 : 0 ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have hcR : (c : ℝ) ≤ 1 / 2 * (Y X : ℝ) := hshift2 c hcl
  have hY0 : 0 < Y X := by unfold Y; omega
  have hNpos : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast hY0
  have hcY : c ≤ Y X := by
    have : (c : ℝ) ≤ (Y X : ℝ) := by linarith
    exact_mod_cast this
  have hcN : c < Y X := by
    have : (c : ℝ) < (Y X : ℝ) := by linarith
    exact_mod_cast this
  -- the four correlations
  have hexp := R3_expand X c t
  have hΛΛ := hPB c t hc hcN he (by omega) hct
  rw [show selbergC₁ / 2 + η / 2 = 4 + η / 2 by norm_num [selbergC₁]] at hΛΛ
  obtain ⟨hL1, hL2⟩ := hLg X (Q₂ X) c t hX hR3 hcY ht3 ht hct
  have hG := model_model_class (Q₂ X) (Y X - c) c t ht3 ht hct
  rw [Y_sub_cast hcY] at hG
  -- the algebraic identity for the main terms
  have hS : series (3 * c) = 2 * (2 * C₂ * localMass3 c) := by
    rw [series, if_pos ⟨by omega, he.mul_left 3⟩, localMass_three_mul hc.ne']; ring
  have hid : S3 (Q₂ X) c / 3 = 2 * (sing (Q₂ X) (3 * c) / 2) - 2 * C₂ * localMass3 c -
      (2 / 3 * (T3 (Q₂ X) c - 2 / 3 * series (3 * c)) +
        1 / 12 * (T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c))) := by
    rw [S3_eq, sing_three, hS]; ring
  -- the tails
  have hd := hdiv c hc hcY
  have hu3 : 1 ≤ (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := Real.one_le_rpow (by
    have : (0 : ℝ) ≤ ((Q₂ X / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith) (by norm_num)
  have huR : (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ ((Q₂ X : ℝ) + 1) ^ (1/4 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : ((Q₂ X / 3 : ℕ) : ℝ) ≤ Q₂ X := by exact_mod_cast Nat.div_le_self (Q₂ X) 3
    linarith
  have ha1 : |T3 (Q₂ X) c - 2 / 3 * series (3 * c)| ≤ η / 16 := by
    have h1 := hT c (Q₂ X) hc he
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
      by linarith)
    calc _ ≤ |T3 (Q₂ X) c - 2 / 3 * series (3 * c)| * ((Q₂ X : ℝ) + 1) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left huR (abs_nonneg _)
      _ ≤ _ := h1.trans hd
  have ha2 : |T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c)| ≤ η / 16 := by
    have h2 := hT c (Q₂ X / 3) hc he
    refine le_of_mul_le_mul_right (h2.trans hd) (by linarith)
  set a1 := T3 (Q₂ X) c - 2 / 3 * series (3 * c)
  set a2 := T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c)
  have hNc : 0 ≤ (Y X : ℝ) - c := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hΔ : -(((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2)) ≤ η / 16 * (Y X : ℝ) := by
    have habs : |2 / 3 * a1 + 1 / 12 * a2| ≤ η / 16 := by
      calc |2 / 3 * a1 + 1 / 12 * a2| ≤ |2 / 3 * a1| + |1 / 12 * a2| := abs_add_le _ _
        _ = 2 / 3 * |a1| + 1 / 12 * |a2| := by
          rw [abs_mul, abs_mul]; norm_num
        _ ≤ _ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le habs) hNc
    have h2 : ((Y X : ℝ) - c) * (η / 16) ≤ (Y X : ℝ) * (η / 16) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) c]) (by positivity)
    nlinarith
  have hcs : (c : ℝ) * (2 * C₂ * localMass3 c) ≤ η / 2 * (Y X : ℝ) * (2 * C₂ * localMass3 c) :=
    mul_le_mul_of_nonneg_right (hshift c hcl) hsh0
  -- errors
  have herr := error_terms (by omega : 1 ≤ X) hC.le
  simp only at herr
  have hbud' : (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) ≤ η / 8 * x X := by
    rw [← mul_assoc]; exact hbud
  have hxN : x X = (Y X : ℝ) / 2 := by rw [y_cast]; ring
  have hlogt : 0 ≤ Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) :=
    mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hL1' := (abs_le.mp hL1).1
  have hL2' := (abs_le.mp hL2).1
  have hG' := (abs_le.mp hG).2
  have hkey : ((Y X : ℝ) - c) * (S3 (Q₂ X) c / 3) =
      2 * (((Y X : ℝ) - c) * (sing (Q₂ X) (3 * c) / 2)) -
        ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) -
        ((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2) := by
    rw [hid]; ring
  have step1 : R3 X c t ≤ (4 + η / 2) * (Y X : ℝ) * (2 * C₂ * localMass3 c) +
      4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 +
      2 * (weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2)) + weightTotal (Q₂ X) ^ 2 -
      ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) -
      ((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2) := by
    rw [hexp]; linarith
  have step2 : 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 +
      2 * (weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2)) + weightTotal (Q₂ X) ^ 2 ≤
      η / 16 * (Y X : ℝ) := by
    have h16 : η / 8 * x X = η / 16 * (Y X : ℝ) := by rw [hxN]; ring
    linarith
  have step3 : ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) =
      (Y X : ℝ) * (2 * C₂ * localMass3 c) - c * (2 * C₂ * localMass3 c) := by ring
  rw [step3] at step1
  have hηN : 0 ≤ η * (Y X : ℝ) := by positivity
  linarith

theorem diag_bound (H : DirichletLZerosOnLine) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, t < 3 → t % 3 ≠ 0 →
      R3 X 0 t ≤ (Y X : ℝ) / 2 * ((1 - beta4 + η) * Real.log (Y X)) := by
  obtain ⟨C, hC, hLg⟩ := lam_model_class H
  obtain ⟨C', hC', hsq⟩ := lam_sq_class H
  have hratio := (selbergG_div_log.comp Q₂_atTop).eventually
    (Ioi_mem_nhds (show 1 - η / 2 < (1 : ℝ) by linarith))
  have hlogN := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp y_atTop)).eventually_ge_atTop
    ((4 * Real.log 2 + 1) / η)
  filter_upwards [eventually_ge_atTop 3, eventually_three_Q₂, hratio, hlogN,
    Q₂_atTop.eventually_ge_atTop 2,
    budget (7 * (C + C') + 17) (show 0 < η / 8 by positivity)]
    with X hX hR3 hrat hlN hQ2 hbud
  intro t ht3 ht
  simp only [Function.comp_apply, Set.mem_Ioi] at hrat hlN
  have hexp := R3_expand X 0 t
  have hΛ2 := hsq X t hX ht3 ht
  obtain ⟨hL1, hL2⟩ := hLg X (Q₂ X) 0 t hX hR3 (Nat.zero_le _) ht3 ht (by omega)
  have hG := model_model_class (Q₂ X) (Y X - 0) 0 t ht3 ht (by omega)
  rw [Y_sub_cast (Nat.zero_le _)] at hG
  rw [show 3 * 0 = 0 by rfl, sing_zero] at hL1 hL2
  -- `S3 R 0 / 3 ≤ G / 2`
  have hmono : T3 (Q₂ X / 3) 0 ≤ T3 (Q₂ X) 0 := by
    unfold T3
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
    · intro q hq _
      rw [ram_zero q (mem_Icc.mp (mem_filter.mp hq).1).1]
      positivity
  have hS3 : S3 (Q₂ X) 0 / 3 ≤ selbergG (Q₂ X) / 2 := by
    have h1 := S3_eq (Q₂ X) 0
    have h2 := sing_three (Q₂ X) 0
    rw [Nat.mul_zero, sing_zero] at h2
    rw [h1, h2]; linarith only [hmono]
  -- the lower bound for `G`
  have hlogR : 0 < Real.log (Q₂ X) := Real.log_pos (by exact_mod_cast hQ2)
  have hGl : (1 - η / 2) * Real.log (Q₂ X) ≤ selbergG (Q₂ X) := by
    have := (lt_div_iff₀ hlogR).mp hrat
    linarith only [this]
  have hx1 := PowerSavingShell.one_le_x (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith only [hx1]
  have hRx : x X ^ beta4 / 2 ≤ Q₂ X := by
    have h1 := lt_Q₂_add_one X
    have h2 : (1 : ℝ) ≤ Q₂ X := by exact_mod_cast (show 1 ≤ Q₂ X by omega)
    linarith only [h1, h2]
  have hlR : beta4 * Real.log (x X) - Real.log 2 ≤ Real.log (Q₂ X) := by
    have := Real.log_le_log (by positivity) hRx
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (by norm_num), Real.log_rpow hx0] at this
    exact this
  have hlogx : Real.log (Y X) = Real.log 2 + Real.log (x X) := by
    rw [y_cast, Real.log_mul (by norm_num) hx0.ne']
  have hlx0 : 0 ≤ Real.log (x X) := Real.log_nonneg hx1
  -- errors
  have herr := error_terms (C := C + C') (by omega : 1 ≤ X) (by positivity)
  simp only at herr
  have hbud' : (7 * (C + C') + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) ≤ η / 8 * x X := by
    rw [← mul_assoc]; exact hbud
  have hN0 : 0 ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have h16 : η / 8 * x X = η / 16 * (Y X : ℝ) := by rw [y_cast]; ring
  have hW0 := weightTotal_nonneg (Q₂ X)
  have hs0 : 0 ≤ Real.sqrt (x X) * L X ^ 2 := by positivity
  have hEC : weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
      weightTotal (Q₂ X) * ((C + C') * Real.sqrt (x X) * L X ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hW0
    nlinarith only [hs0, hC']
  have hEC' : Real.log (Y X) * (C' * Real.sqrt (x X) * L X ^ 2) ≤
      Real.log (Y X) * ((C + C') * Real.sqrt (x X) * L X ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
    nlinarith only [hs0, hC]
  have hsum0 : 0 ≤ 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 := by positivity
  -- the logarithmic main term
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : Real.log (Y X) - selbergG (Q₂ X) ≤
      (1 - beta4 + η / 2) * Real.log (Y X) + 2 * Real.log 2 := by
    have h1 : (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2) ≤
        (1 - η / 2) * Real.log (Q₂ X) :=
      mul_le_mul_of_nonneg_left hlR (by linarith only [hη1])
    have key : Real.log (Y X) - selbergG (Q₂ X) ≤
        Real.log (Y X) - (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2) := by
      linarith only [h1, hGl]
    have hβ1 : 0 ≤ 1 - beta4 := by norm_num [beta4]
    have hid : (1 - beta4 + η / 2) * Real.log (Y X) + 2 * Real.log 2 -
        (Real.log (Y X) - (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2)) =
        (1 - beta4 + η) * Real.log 2 + η / 2 * (1 - beta4) * Real.log (x X) := by
      rw [hlogx]; ring
    have hpos : 0 ≤ (1 - beta4 + η) * Real.log 2 + η / 2 * (1 - beta4) * Real.log (x X) := by
      have : 0 ≤ 1 - beta4 + η := by linarith only [hβ1, hη]
      positivity
    linarith only [key, hid, hpos]
  have hlN' : 4 * Real.log 2 + 1 ≤ η * Real.log (Y X) := by
    have := (div_le_iff₀ hη).mp hlN
    linarith only [this]
  have hm1 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (Y X : ℝ) / 2 by linarith only [hN0])
  have hm2 := mul_le_mul_of_nonneg_left hlN' (show 0 ≤ (Y X : ℝ) / 2 by linarith only [hN0])
  have hm3 := mul_le_mul_of_nonneg_left hS3 hN0
  have hL1' := (abs_le.mp hL1).1
  have hL2' := (abs_le.mp hL2).1
  have hG' := (abs_le.mp hG).2
  rw [hexp]
  simp only [add_zero, Nat.cast_zero, sub_zero] at hΛ2 hL1' hL2' hG' ⊢
  have hηN : 0 ≤ η * (Y X : ℝ) := by positivity
  linarith only [hΛ2, hL1', hL2', hG', hm1, hm2, hm3, herr, hbud', h16, hEC, hEC', hsum0, hηN,
    hη1, hl2, mul_nonneg (sub_nonneg.mpr hη1) hN0, hN0]

/-! ## The class decomposition of `R_{f_W}(h)` -/

lemma fW_eq (κ : ℝ) (X n : ℕ) : fW κ X n = ((wt κ n * f2r X n : ℝ) : ℂ) := by
  simp only [fW, f₂, g₂, vM, model, f2r]
  push_cast; ring

lemma wt_mod (κ : ℝ) (n : ℕ) : wt κ n = wt κ (n % 3) := by
  unfold wt; simp only [Nat.mod_mod]

lemma wt_zero_of {κ : ℝ} {n : ℕ} (h : n % 3 = 0) : wt κ n = 0 := by
  unfold wt; rw [if_neg (by omega), if_neg (by omega)]

lemma wt_nonneg {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (n : ℕ) : 0 ≤ wt κ n := by
  have h1 : 0 ≤ 1 + κ := by nlinarith [sq_nonneg (1 + κ), sq_nonneg (1 - κ)]
  have h2 : 0 ≤ 1 - κ := by nlinarith [sq_nonneg (1 + κ), sq_nonneg (1 - κ)]
  unfold wt; split_ifs <;> linarith

theorem subCount_fW_re (κ : ℝ) (X h : ℕ) :
    (subCount (fW κ X) (fW κ X) (Y X) h).re =
      wt κ 1 * wt κ (1 + h) * R3 X h 1 + wt κ 2 * wt κ (2 + h) * R3 X h 2 := by
  unfold subCount
  rw [Complex.re_sum]
  have hpt : ∀ k, (fW κ X k * (starRingEnd ℂ) (fW κ X (k + h))).re =
      wt κ k * wt κ (k + h) * (f2r X k * f2r X (k + h)) := by
    intro k
    rw [fW_eq, fW_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [hpt]
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 (Y X - h)) (t := range 3) (g := fun k => k % 3)
    (fun k _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  have hfib : ∀ t, ∑ k ∈ (Icc 1 (Y X - h)).filter (fun k => k % 3 = t),
      wt κ k * wt κ (k + h) * (f2r X k * f2r X (k + h)) =
      wt κ t * wt κ (t + h) * R3 X h t := by
    intro t
    unfold R3 cls3
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkt := (mem_filter.mp hk).2
    rw [wt_mod κ k, wt_mod κ (k + h), hkt, show (k + h) % 3 = (t + h) % 3 by omega,
      ← wt_mod κ (t + h)]
  rw [hfib 0, hfib 1, hfib 2, wt_zero_of (show 0 % 3 = 0 by rfl)]
  ring

lemma weight_sum (κ : ℝ) (h : ℕ) :
    wt κ 1 * wt κ (1 + h) + wt κ 2 * wt κ (2 + h) =
      if h % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2 := by
  obtain h0 | h1 | h2 : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  · have a : (1 + h) % 3 = 1 := by omega
    have b : (2 + h) % 3 = 2 := by omega
    simp only [wt, a, b, h0, if_true]; norm_num; ring
  · have a : (1 + h) % 3 = 2 := by omega
    have b : (2 + h) % 3 = 0 := by omega
    simp only [wt, a, b, h1]; norm_num; ring
  · have a : (1 + h) % 3 = 0 := by omega
    have b : (2 + h) % 3 = 1 := by omega
    simp only [wt, a, b, h2]; norm_num; ring

/-- `Re R_{f_W}(h) ≤ (Σ_t W(t) W(t + h)) · B` whenever every admissible class obeys `B`. -/
lemma subCount_le {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (X h : ℕ) (B : ℝ)
    (hB : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 → (t + h) % 3 ≠ 0 → R3 X h t ≤ B) :
    (subCount (fW κ X) (fW κ X) (Y X) h).re ≤
      (if h % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2) * B := by
  rw [subCount_fW_re, ← weight_sum, add_mul]
  have hterm : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 →
      wt κ t * wt κ (t + h) * R3 X h t ≤ wt κ t * wt κ (t + h) * B := by
    intro t ht3 ht
    by_cases hth : (t + h) % 3 = 0
    · rw [wt_zero_of hth]; simp
    · exact mul_le_mul_of_nonneg_left (hB t ht3 ht hth)
        (mul_nonneg (wt_nonneg hκ _) (wt_nonneg hκ _))
  exact add_le_add (hterm 1 (by norm_num) (by norm_num)) (hterm 2 (by norm_num) (by norm_num))

lemma two_pow_mod3 (ν : ℕ) : 2 ^ ν % 3 = if ν % 2 = 0 then 1 else 2 := by
  induction ν with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

lemma dist_mod3 (ν μ : ℕ) : Nat.dist (2 ^ ν) (2 ^ μ) % 3 = 0 ↔ ν % 2 = μ % 2 := by
  have ha := two_pow_mod3 ν
  have hb := two_pow_mod3 μ
  unfold Nat.dist
  split_ifs at ha hb <;> omega

end Linnik4Pairs
end
end Goldbach
