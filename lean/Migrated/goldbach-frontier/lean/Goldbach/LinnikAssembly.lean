import Goldbach.LinnikAssemblyAuxMargin
import Goldbach.LinnikAssemblyAuxCounts
import Goldbach.LinnikAssemblyAuxExpansion
import Goldbach.LinnikAssemblyAuxModel
import Goldbach.LinnikAssemblyAuxCentered

/-!
# Module H: signed expansion, removal of prime powers and the two public targets

Deliverables (namespace `Goldbach`), with the other modules' interfaces as explicit hypotheses:

* `lk_expansion_of : lk_expansion`                         (LinnikAssemblyAuxExpansion)
* `lk_model_main_of (lk_arithmetic) (lk_cutoff) : lk_model_main`  (LinnikAssemblyAuxModel)
* `lk_mixed_of : lk_mixed`                                 (LinnikAssemblyAuxModel)
* `lk_centered_cost_of (lk_quadratic_max) (lk_outside_mass) : lk_centered_cost`
                                                           (LinnikAssemblyAuxCentered)
* `lk_prime_powers_of : lk_prime_powers`                   (LinnikAssemblyAuxCounts)
* `lk_margin_of (lk_twin) (lk_order_sum) : lk_margin`      (LinnikAssemblyAuxMargin)
* `lk_quantitative_of … : lk_quantitative`                  (this file)
* `lk_target_of … : lk_target`                              (this file, from
  `lk_quantitative_of` and `LinnikAssembly.target_of_quantitative` in LinnikAssemblyAuxCounts)

The assembly adds (1), the model main term, the signed series floor, the mixed terms, the
centered cost with the pair energy, and the prime powers, each with loss `ε/8`.
-/

namespace Goldbach

open Finset Filter Linnik

namespace LinnikAssembly

/-- An eventual statement at `N = 2X` gives one for all large even `N`. -/
lemma eventually_even_of_Y {P : ℕ → Prop} (h : ∀ᶠ X : ℕ in atTop, P (Y X)) :
    ∀ᶠ N : ℕ in atTop, Even N → P N := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2 * X₀, fun N hN hev => ?_⟩
  obtain ⟨m, hm⟩ := hev
  have hY : Y m = N := by unfold Y; omega
  rw [← hY]
  exact hX₀ m (by omega)

/-- The real arithmetic of the assembly. -/
lemma assembly_arith {sc l4 N C2 mf pc ht SM Sgg Sfg cent pE T M4 P4 E
    ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ : ℝ}
    (hsc : sc = N * l4) (hl4 : 0 ≤ l4) (hN : 0 ≤ N) (hC2 : 0 ≤ C2) (hC21 : C2 ≤ 1)
    (hht : 0 ≤ ht) (hht1 : ht ≤ 1)
    (hPP : M4 - P4 ≤ l4 * E) (hE : E ≤ ε₆ * N)
    (hT1 : T ≤ M4) (hT2 : T = Sgg + 2 * Sfg + l4 * cent)
    (hMM : |Sgg - sc * (2 * C2 * SM)| ≤ ε₁ * sc) (hSS : mf - ε₂ ≤ SM)
    (hMX : |Sfg| ≤ ε₃ * sc) (hCC : |cent| ≤ ht * pE + ε₄ * N) (hPE : pE ≤ (pc + ε₅) * N)
    (hε₂ : 0 ≤ ε₂) (hε₅ : 0 ≤ ε₅) :
    (2 * C2 * mf - ht * pc - (ε₁ + 2 * ε₂ + 2 * ε₃ + ε₄ + ε₅ + ε₆)) * sc ≤ P4 := by
  subst hsc
  have hsc0 : 0 ≤ N * l4 := mul_nonneg hN hl4
  have a1 : N * l4 * (2 * C2 * (mf - ε₂)) ≤ N * l4 * (2 * C2 * SM) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a2 : -(ε₁ * (N * l4)) ≤ Sgg - N * l4 * (2 * C2 * SM) := (abs_le.mp hMM).1
  have a3 : -(ε₃ * (N * l4)) ≤ Sfg := (abs_le.mp hMX).1
  have a4 : -(ht * pE + ε₄ * N) ≤ cent := (abs_le.mp hCC).1
  have a5 : l4 * (-(ht * pE + ε₄ * N)) ≤ l4 * cent := mul_le_mul_of_nonneg_left a4 hl4
  have a6 : l4 * (ht * pE) ≤ l4 * (ht * ((pc + ε₅) * N)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPE hht) hl4
  have a7 : l4 * E ≤ l4 * (ε₆ * N) := mul_le_mul_of_nonneg_left hE hl4
  have a8 : N * l4 * (2 * C2 * ε₂) ≤ N * l4 * (2 * ε₂) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a9 : N * l4 * (ht * ε₅) ≤ N * l4 * ε₅ :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  nlinarith

end LinnikAssembly

open LinnikAssembly

/-- The weighted four-power count: the asymptotic coefficient with arbitrary loss and the
explicit lower bound `N ℓ⁴ / 200` for large even `N`. -/
theorem lk_quantitative_of (hquad : lk_quadratic_max) (hcut : lk_cutoff)
    (hout : lk_outside_mass) (hpair : lk_pair_energy) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hseries : lk_signed_series) : lk_quantitative := by
  intro H J
  have hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (margin - ε) * scale N ≤ primeCount N 4 := by
    intro ε hε
    have hη : 0 < ε / 8 := by positivity
    apply eventually_even_of_Y
    obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / (ε / 8)) (1 / 2) 2 (by norm_num)
    filter_upwards [lk_model_main_of harith hcut (ε / 8) hη, lk_mixed_of H (ε / 8) hη,
      lk_centered_cost_of hquad hout H (ε / 8) hη, hpair H J (ε / 8) hη,
      tendsto_Y.eventually (hseries (ε / 8) hη),
      tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1), eventually_ge_atTop X₆,
      eventually_ge_atTop 1] with X hMM hMX hCC hPE hSS hl hX₆' hX1
    dsimp only at hMM hMX
    have hexp := lk_expansion_of X (by omega)
    dsimp only at hexp
    obtain ⟨hT1, hT2, -⟩ := hexp
    have hY1 : 1 ≤ Y X := by unfold Y; omega
    obtain ⟨-, hPP⟩ := lk_prime_powers_of (Y X) hY1
    have hSS' := hSS ⟨X, by unfold Y; omega⟩
    -- the prime powers cost at most `ε/8 · N`
    have hsmall : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ ε / 8 * (Y X : ℝ) := by
      have hb := hX₆ X hX₆'
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4 / (ε / 8)), div_mul_eq_mul_div,
        div_le_iff₀ hη, ← Real.sqrt_eq_rpow] at hb
      have hx0 : 0 ≤ x X := by unfold x; positivity
      have hN := PowerSavingGap.cast_Y X
      have hsq := PowerSavingGap.sqrt_Y_le X
      have hlog0 : 0 ≤ Real.log (Y X : ℝ) := Real.log_natCast_nonneg _
      have hlogL : Real.log (Y X : ℝ) ≤ L X := by
        rw [hN]
        unfold L
        linarith
      have hlog2 : Real.log (Y X : ℝ) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlogL 2
      have hsx : Real.sqrt (x X) * Real.sqrt (x X) = x X := Real.mul_self_sqrt hx0
      have hs0 := Real.sqrt_nonneg (x X)
      have hsY0 := Real.sqrt_nonneg (Y X : ℝ)
      have h1 : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤
          4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
        have := mul_le_mul hsq hlog2 (sq_nonneg _) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hb hs0
      have h3 : Real.sqrt (x X) * (Real.sqrt (x X) * (ε / 8)) = x X * (ε / 8) := by
        rw [← mul_assoc, hsx]
      calc 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2
          ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := h1
        _ = 2 * (Real.sqrt (x X) * (4 * L X ^ 2)) := by ring
        _ ≤ 2 * (Real.sqrt (x X) * (Real.sqrt (x X) * (ε / 8))) := by linarith
        _ = ε / 8 * (Y X : ℝ) := by rw [h3, hN]; ring
    have hC2 : 0 ≤ C₂ := by linarith [htwin.2.1]
    have hC21 : C₂ ≤ 1 := by linarith [htwin.2.2.1]
    have hht : (0 : ℝ) ≤ height := by norm_num [height, linear, bias]
    have hht1 : height ≤ (1 : ℝ) := by norm_num [height, linear, bias]
    have key := assembly_arith (sc := scale (Y X)) (l4 := ((ell (Y X) : ℕ) : ℝ) ^ 4)
      (N := (Y X : ℝ)) (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2)
      (M4 := mangoldtCount (Y X) 4) (P4 := primeCount (Y X) 4)
      (by unfold scale; rfl) (by positivity) (Nat.cast_nonneg _) hC2 hC21 hht hht1
      (by linarith [hPP]) hsmall hT1 hT2 hMM hSS' hMX hCC hPE hη.le hη.le
    have hm : margin = 2 * C₂ * mainFloor - height * pairConstant := rfl
    rw [hm]
    have hsum8 : ε / 8 + 2 * (ε / 8) + 2 * (ε / 8) + ε / 8 + ε / 8 + ε / 8 = ε := by ring
    rw [hsum8] at key
    exact key
  refine ⟨hmain, ?_⟩
  have hmargin := lk_margin_of htwin hsum
  unfold lk_margin at hmargin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmain (margin - 5 / 1000) (by linarith))
  refine ⟨N₀, fun N hN hev => ?_⟩
  have h := hN₀ N hN hev
  rwa [show margin - (margin - 5 / 1000) = 5 / 1000 by ring] at h

/-- Every sufficiently large even `N` is `p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄` with `1 ≤ νᵢ`. -/
theorem lk_target_of (hquad : lk_quadratic_max) (hcut : lk_cutoff)
    (hout : lk_outside_mass) (hpair : lk_pair_energy) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hseries : lk_signed_series) : lk_target :=
  target_of_quantitative
    (lk_quantitative_of hquad hcut hout hpair htwin hsum harith hseries) hcut

end Goldbach
