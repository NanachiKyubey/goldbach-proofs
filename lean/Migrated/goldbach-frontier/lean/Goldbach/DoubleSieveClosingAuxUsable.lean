import Goldbach.DoubleSieveClosingAuxMass

/-! Module F of the double sieve: the usable spectrum of an arbitrary whole factor keeps half of
the mixed mass (stage-4 `sr4_usable_mass_of` with the three discarded parts bounded by
(N) the global norms, (L) the low-arc hypothesis `dsWholeLow` and the grid energy above `B_min`
with the envelope `x^e x/B`, `e ≤ 2ε`). -/

namespace Goldbach

open Finset DoubleSieveClosing
open SieveRangeClosing (x_pos one_le_x L_pos eps_pos)
open SieveRangeShell (grid_pos target_fourier_le)
open scoped Classical

noncomputable section

namespace DoubleSieveClosing

lemma avg_le' {X : ℕ} {E : Finset ℕ} {f' g' : ℕ → ℝ}
    (h : ∀ k ∈ E, f' k ≤ g' k) : srAvg X E f' ≤ srAvg X E g' :=
  div_le_div_of_nonneg_right (sum_le_sum h) (grid_pos X).le

lemma avg_filter_add' (X : ℕ) (E : Finset ℕ) (f' : ℕ → ℝ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    srAvg X (E.filter pred) f' + srAvg X (E.filter fun k => ¬ pred k) f' = srAvg X E f' := by
  unfold srAvg
  rw [← add_div, sum_filter_add_sum_filter_not]

lemma rpow_ratio_le' {X : ℕ} {u v z : ℝ} (hX : 3 ≤ X)
    (h : u + 1 / 100 ≤ v) (hz : x X ^ v ≤ z) :
    x X ^ u / z ≤ 1 / x X ^ (1 / 100 : ℝ) := by
  have hx := one_le_x hX
  have hxpos := zero_lt_one.trans_le hx
  calc
    _ ≤ x X ^ u / x X ^ v :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) (Real.rpow_pos_of_pos hxpos _) hz
    _ = x X ^ (u - v) := (Real.rpow_sub hxpos _ _).symm
    _ ≤ x X ^ (-(1 / 100) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by simp only [Real.rpow_neg hxpos.le, one_div]

lemma mixed_nonneg' (F : ℝ → ℂ) (W : DSWeight) (X k : ℕ) : 0 ≤ dsMixed F W X k :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma mixed_avg_sq_le' {F : ℝ → ℂ} {W : DSWeight} {X : ℕ} {E : Finset ℕ}
    (hE : E ⊆ grid (P X)) :
    srAvg X E (dsMixed F W X) ^ 2 ≤
      gridMean (P X) E F * gridMean (P X) (grid (P X)) (dsWhat W X) := by
  let f (k : ℕ) := ‖F (α_k X k)‖
  let w (k : ℕ) := ‖dsWhat W X (α_k X k)‖
  change ((∑ k ∈ E, f k * w k) / (P X : ℝ)) ^ 2 ≤
    ((∑ k ∈ E, f k ^ 2) / (P X : ℝ)) * ((∑ k ∈ grid (P X), w k ^ 2) / (P X : ℝ))
  rw [div_pow, ← mul_div_mul_comm, ← pow_two]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (sum_mul_sq_le_sq_mul_sq E f w).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => sq_nonneg _))
      (sum_nonneg fun _ _ => sq_nonneg _))

lemma discarded_mixed_le' {F : ℝ → ℂ} {W : DSWeight} {X : ℕ} {E : Finset ℕ} {b CW : ℝ}
    (hx : 0 < x X) (hL : 0 < L X) (hb : 0 < b) (hCW : 0 < CW) (hE : E ⊆ grid (P X))
    (hWhat : gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2)
    (hF : gridMean (P X) E F ≤ b ^ 2 * x X / (CW * L X ^ 2)) :
    srAvg X E (dsMixed F W X) ≤ b * x X := by
  apply le_of_sq_le_sq _ (mul_nonneg hb.le hx.le)
  calc
    _ ≤ _ := mixed_avg_sq_le' hE
    _ ≤ (b ^ 2 * x X / (CW * L X ^ 2)) * (CW * x X * L X ^ 2) :=
      mul_le_mul hF hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)
    _ = _ := by field_simp [hL.ne', hCW.ne']

/-- Square mass of a factor on the upper spectrum where it is below twice the envelope
`x^e x/B`, `e ≤ 2ε`. -/
lemma small_mean_le {X : ℕ} {ps : SRParams} {a e : ℝ} {A : Finset ℕ} (Fx : ℝ → ℂ)
    (hX : 3 ≤ X) (he : e ≤ 2 * srEps ps)
    (hB : 5 * srEps ps + 1 / 100 ≤ srNu ps / 2) (ha : 5 * srEps ps + 1 / 100 ≤ a)
    (hCard : x X ^ a ≤ m A)
    (hEnergy : srAvg X (srUpper X A (srBmin X ps)) (fun k => (x X / B_k X k) ^ 2) ≤
      x X ^ (1 + srEps ps) / srEta X ^ 2 * (1 / srBmin X ps + 1 / m A)) :
    gridMean (P X) ((srUpper X A (srBmin X ps)).filter
      fun k => ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fx (α_k X k)‖) Fx ≤
      8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) := by
  have hx := x_pos hX
  have hL := L_pos X
  have hBmin : 0 < srBmin X ps := Real.rpow_pos_of_pos hx _
  have hm := (Real.rpow_pos_of_pos hx _).trans_le hCard
  let small := (srUpper X A (srBmin X ps)).filter
    fun k => ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fx (α_k X k)‖
  have hxe : x X ^ e ≤ x X ^ (2 * srEps ps) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_x hX) he
  let scale := 4 * (x X ^ (2 * srEps ps)) ^ 2
  have hPoint : ∀ k ∈ small, ‖Fx (α_k X k)‖ ^ 2 ≤ scale * (x X / B_k X k) ^ 2 := by
    intro k hk
    have hB0 : 0 ≤ x X / B_k X k := by
      unfold B_k B
      exact div_nonneg hx.le (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg zero_le_one (mul_nonneg hx.le (abs_nonneg _))))
    have h1 : ‖Fx (α_k X k)‖ ≤ 2 * (x X ^ (2 * srEps ps) * (x X / B_k X k)) :=
      (le_of_not_gt (mem_filter.mp hk).2).trans
        (by gcongr)
    have h := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h.trans_eq (by dsimp only [scale]; ring)
  have hSw : x X ^ (5 * srEps ps) / srBmin X ps ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le' hX (v := srNu ps / 2) hB (le_refl _)
  have hAw : x X ^ (5 * srEps ps) / m A ≤ 1 / x X ^ (1 / 100 : ℝ) :=
    rpow_ratio_le' hX ha hCard
  calc
    _ ≤ srAvg X small (fun k => scale * (x X / B_k X k) ^ 2) :=
      avg_le' hPoint
    _ ≤ scale * srAvg X (srUpper X A (srBmin X ps)) (fun k => (x X / B_k X k) ^ 2) := by
      unfold srAvg
      rw [← mul_div_assoc, mul_sum]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
        (grid_pos X).le
    _ ≤ scale * (x X ^ (1 + srEps ps) / srEta X ^ 2 * (1 / srBmin X ps + 1 / m A)) :=
      mul_le_mul_of_nonneg_left hEnergy (by dsimp only [scale]; positivity)
    _ = (4 * x X * L X ^ 10) *
        (x X ^ (5 * srEps ps) / srBmin X ps + x X ^ (5 * srEps ps) / m A) := by
      have hscale : scale * x X ^ (1 + srEps ps) = 4 * x X * x X ^ (5 * srEps ps) := by
        dsimp only [scale]
        rw [sq, ← Real.rpow_add hx, mul_assoc, ← Real.rpow_add hx,
          show 2 * srEps ps + 2 * srEps ps + (1 + srEps ps) = 1 + 5 * srEps ps by ring,
          Real.rpow_add hx, Real.rpow_one]
        ring
      rw [← mul_assoc, ← mul_div_assoc, hscale, srEta]
      field_simp [hL.ne', hBmin.ne', hm.ne']
    _ ≤ (4 * x X * L X ^ 10) * (1 / x X ^ (1 / 100 : ℝ) + 1 / x X ^ (1 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hSw hAw) (by positivity)
    _ = _ := by ring

/-- After the three spectral losses the usable set of the factor keeps the mixed mass `c x/2`. -/
theorem ds_usable_mass (W : DSWeight) (p : DSParams) (Fp : ℕ → ℝ → ℂ) (e c CF CW : ℝ)
    (hc : 0 < c) (hCF : 0 < CF) (hCW : 0 < CW) (he : e ≤ 2 * srEps p.primeSide)
    (hFn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (Fp X) ≤ CF * x X * L X ^ 2)
    (hWn : sr2Eventually fun X => gridMean (P X) (grid (P X)) (dsWhat W X) ≤ CW * x X * L X ^ 2)
    (hLow : sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
      gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (Fp X) ≤
        x X ^ (1 - (1 / 200 : ℝ))) :
    sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
      c * x X * m A ≤ srAvg X (grid (P X))
        (fun k => dsMixed (Fp X) W X k * ‖gridFourier (Aℤ A) (P X) k‖) →
      c * x X / 2 ≤ srAvg X (dsUsable (Fp X) X p.primeSide e A) (dsMixed (Fp X) W X) := by
  let p₀ := p.primeSide
  let b := c / 8
  have hb : 0 < b := div_pos hc (by norm_num)
  obtain ⟨Xn, hXn, hNormAt⟩ := hFn
  obtain ⟨Xw, _, hWeightAt⟩ := hWn
  obtain ⟨Xl, _, hLowAt⟩ := hLow
  obtain ⟨Xe, _, hEnergyAt⟩ := sr_level_energy_of (srEps p₀) (eps_pos p₀)
  obtain ⟨Xg, _, hLogAt⟩ := eventually_L_ge ((CF + CW) / b)
  obtain ⟨Xb, _, hBudget⟩ := ps_log_budget_of (8 * CW / b ^ 2) (1 / 100) 12 (by norm_num)
  obtain ⟨Xc, _, hBudgetLow⟩ := ps_log_budget_of (CW / b ^ 2) (1 / 200) 2 (by norm_num)
  let X₁ := max Xn (max Xw (max Xl (max Xe (max Xg (max Xb Xc)))))
  refine ⟨X₁, hXn.trans (le_max_left _ _), fun X hX A hA hTestAt => ?_⟩
  dsimp only [X₁] at hX
  simp only [max_le_iff] at hX
  obtain ⟨hxn, hxw, hxl, hxe, hxg, hxb, hxc⟩ := hX
  have hX3 : 3 ≤ X := hXn.trans hxn
  have hx := x_pos hX3
  have hL := L_pos X
  have hL1 : 1 ≤ L X := PowerSavingShell.one_le_L (by omega)
  have hη : 0 < srEta X := by unfold srEta; positivity
  have hCard : x X ^ p.a ≤ m A := target_card_lower hA
  have hm := target_card_pos hX3 hA
  have hNonempty : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hm)
  have hBmin : 1 ≤ srBmin X p₀ :=
    Real.one_le_rpow (one_le_x hX3) (by rw [nu_eq p]; norm_num)
  have hF := hNormAt X hxn
  have hWhat := hWeightAt X hxw
  let mixed := dsMixed (Fp X) W X
  let test (k : ℕ) := mixed k * (‖gridFourier (Aℤ A) (P X) k‖ / m A)
  have hTest : c * x X ≤ srAvg X (grid (P X)) test := by
    apply (mul_le_mul_iff_left₀ hm).mp
    calc
      _ = c * x X * m A := by ring
      _ ≤ _ := hTestAt
      _ = _ := by
        unfold srAvg
        rw [div_mul_eq_mul_div, sum_mul]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        dsimp only [test, mixed]
        rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  have hTest_le (k : ℕ) : test k ≤ mixed k :=
    (mul_le_mul_of_nonneg_left ((div_le_one hm).mpr (target_fourier_le X A k))
      (mixed_nonneg' _ W X k)).trans_eq (mul_one _)
  let outside := (grid (P X)).filter fun k => ¬ srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖
  let low := (srSpec X A).filter fun k => ¬ srBmin X p₀ ≤ B_k X k
  let upper := srUpper X A (srBmin X p₀)
  let small := upper.filter fun k =>
    ¬ 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖
  have hSpecGrid : srSpec X A ⊆ grid (P X) := filter_subset _ _
  have hUpperGrid : upper ⊆ grid (P X) := (filter_subset _ _).trans hSpecGrid
  have hOutsideGrid : outside ⊆ grid (P X) := filter_subset _ _
  have hOutside : srAvg X outside test ≤ b * x X := by
    have hMixed : srAvg X outside mixed ≤ (CF + CW) * x X * L X ^ 2 := by
      apply le_of_sq_le_sq _ (by positivity)
      have hFout := (Rows.gridMean_mono (P X) hOutsideGrid (Fp X)).trans hF
      refine (mixed_avg_sq_le' hOutsideGrid).trans
        ((mul_le_mul hFout hWhat (Rows.gridMean_nonneg _ _ _) (by positivity)).trans ?_)
      have hprod : CF * CW ≤ (CF + CW) ^ 2 := by nlinarith only [hCF, hCW]
      calc
        CF * x X * L X ^ 2 * (CW * x X * L X ^ 2) = (CF * CW) * (x X * L X ^ 2) ^ 2 := by ring
        _ ≤ (CF + CW) ^ 2 * (x X * L X ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        _ = _ := by ring
    have hlog : (CF + CW) / b ≤ L X ^ 3 := (hLogAt X hxg).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1 ≤ 3))
    calc
      _ ≤ srAvg X outside (fun k => srEta X * mixed k) := by
        refine avg_le' fun k hk => ?_
        have hNorm : ‖gridFourier (Aℤ A) (P X) k‖ / m A ≤ srEta X :=
          (div_le_iff₀ hm).mpr (lt_of_not_ge (mem_filter.mp hk).2).le
        exact (mul_le_mul_of_nonneg_left hNorm (mixed_nonneg' _ W X k)).trans_eq (mul_comm _ _)
      _ = srEta X * srAvg X outside mixed := by
        rw [srAvg, srAvg, ← mul_sum, mul_div_assoc]
      _ ≤ srEta X * ((CF + CW) * x X * L X ^ 2) := mul_le_mul_of_nonneg_left hMixed hη.le
      _ = (CF + CW) * x X / L X ^ 3 := by unfold srEta; field_simp [hL.ne']
      _ ≤ _ := by
        apply (div_le_iff₀ (pow_pos hL 3)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hlog) hx.le]
  have hbudget : (8 * CW / b ^ 2) * L X ^ 12 ≤ x X ^ (1 / 100 : ℝ) := by
    simpa only [abs_of_pos (show 0 < 8 * CW / b ^ 2 by positivity)] using hBudget X hxb
  have hEnergyBudget : 8 * x X * L X ^ 10 / x X ^ (1 / 100 : ℝ) ≤
      b ^ 2 * x X / (CW * L X ^ 2) := by
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (by positivity)).mpr
    calc
      _ = ((8 * CW / b ^ 2) * L X ^ 12) * (b ^ 2 * x X) := by
        field_simp [hb.ne']
      _ ≤ x X ^ (1 / 100 : ℝ) * (b ^ 2 * x X) :=
        mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = _ := mul_comm _ _
  have hLowEnergy : gridMean (P X) low (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) := by
    have hbl : (CW / b ^ 2) * L X ^ 2 ≤ x X ^ (1 / 200 : ℝ) := by
      simpa only [abs_of_pos (show 0 < CW / b ^ 2 by positivity)] using hBudgetLow X hxc
    refine (hLowAt X hxl A hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      x X ^ (1 - (1 / 200 : ℝ)) * (CW * L X ^ 2) =
          b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * ((CW / b ^ 2) * L X ^ 2)) := by
        field_simp [hb.ne']
      _ ≤ b ^ 2 * (x X ^ (1 - (1 / 200 : ℝ)) * x X ^ (1 / 200 : ℝ)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 - (1 / 200 : ℝ) + 1 / 200 = 1 by ring, Real.rpow_one]
  have hε := eps_le p
  have hSmallEnergy : gridMean (P X) small (Fp X) ≤ b ^ 2 * x X / (CW * L X ^ 2) :=
    (small_mean_le (Fp X) hX3 he (by rw [nu_eq p]; linarith only [hε])
      (by linarith only [hε, a_gt p]) hCard
      (hEnergyAt X hxe A hNonempty (targets_subset hA) _ hBmin)).trans hEnergyBudget
  have hLowLoss : srAvg X low test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hSpecGrid) hWhat hLowEnergy)
  have hSmallLoss : srAvg X small test ≤ b * x X :=
    (avg_le' fun k _ => hTest_le k).trans
      (discarded_mixed_le' hx hL hb hCW ((filter_subset _ _).trans hUpperGrid) hWhat
        hSmallEnergy)
  have hSplitSpec : srAvg X (srSpec X A) test + srAvg X outside test =
      srAvg X (grid (P X)) test :=
    avg_filter_add' X _ _ (fun k => srEta X * m A ≤ ‖gridFourier (Aℤ A) (P X) k‖)
  have hSplitUpper : srAvg X upper test + srAvg X low test = srAvg X (srSpec X A) test :=
    avg_filter_add' X _ _ (fun k => srBmin X p₀ ≤ B_k X k)
  have hSplitUsable : srAvg X (dsUsable (Fp X) X p₀ e A) test + srAvg X small test =
      srAvg X upper test :=
    avg_filter_add' X _ _ (fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖Fp X (α_k X k)‖)
  have hUsableBound := avg_le' (X := X) (E := dsUsable (Fp X) X p₀ e A) (fun k _ => hTest_le k)
  dsimp only [b] at hOutside hLowLoss hSmallLoss
  change _ ≤ srAvg X (dsUsable (Fp X) X p₀ e A) mixed
  have hcx : 0 < c * x X := mul_pos hc hx
  linarith only [hTest, hOutside, hLowLoss, hSmallLoss, hSplitSpec, hSplitUpper, hSplitUsable,
    hUsableBound, hcx]

end DoubleSieveClosing

end
end Goldbach
