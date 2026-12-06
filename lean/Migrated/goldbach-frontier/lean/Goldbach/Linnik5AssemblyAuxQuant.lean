import Goldbach.Linnik5AssemblyAuxMargin
import Goldbach.Linnik5AssemblyAuxCounts
import Goldbach.Linnik5AssemblyAuxExpansion
import Goldbach.Linnik5AssemblyAuxModel
import Goldbach.Linnik5AssemblyAuxCentered
import Goldbach.LinnikAssembly

/-!
# Module 5H, part 7: the weighted five-power count

For even `N = 2X`: prime powers, the expansion, the model main term, the signed series, the
mixed terms, the centered cost and the pair energy, each with loss `ε/8`, give
`(margin5 - ε) · scale5 N ≤ primeCount N 5`. The real arithmetic is the K = 4 lemma
`LinnikAssembly.assembly_arith` at `l4 := ℓ⁵`, `ht := height5`. The pair energy is
`lk5_pair_energy` applied to `PairBound selbergC₁ = lk5_selberg_pair_bound hGRH`. The explicit
bound uses `ε = margin5 - 1/2 > 0`. The K = 4 inputs (`lk_cutoff`, `lk_outside_mass`,
`lk_twin`, `lk_order_sum`, `lk_arithmetic`) are explicit here; `Goldbach.Linnik5Assembly`
discharges them from their proofs.
-/

namespace Goldbach

open Finset Filter Linnik Linnik5 LinnikAssembly

namespace Lk5H

/-- The weighted five-power count, with the K = 4 inputs as explicit hypotheses. -/
theorem quantitative_of_inputs (hheight : lk5_height) (hpair : lk5_pair_energy)
    (hsel : lk5_selberg_pair_bound) (hseries : lk5_signed_series) (hcut : lk_cutoff)
    (hout : lk_outside_mass) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) : lk5_quantitative := by
  intro H
  have J : PairBound selbergC₁ := hsel H
  have hmain : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (margin5 - ε) * scale5 N ≤ primeCount N 5 := by
    intro ε hε
    have hη : 0 < ε / 8 := by positivity
    apply eventually_even_of_Y
    obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / (ε / 8)) (1 / 2) 2 (by norm_num)
    filter_upwards [model_main_of_inputs harith hcut (ε / 8) hη, lk5_mixed_of H (ε / 8) hη,
      centered_cost_of_inputs hheight hout H (ε / 8) hη, hpair H J (ε / 8) hη,
      tendsto_Y.eventually (hseries (ε / 8) hη),
      tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1), eventually_ge_atTop X₆,
      eventually_ge_atTop 1] with X hMM hMX hCC hPE hSS hl hX₆' hX1
    dsimp only at hMM hMX
    have hexp := lk5_expansion_of X (by omega)
    dsimp only at hexp
    obtain ⟨hT1, hT2, -⟩ := hexp
    have hY1 : 1 ≤ Y X := by unfold Y; omega
    obtain ⟨-, hPP⟩ := lk5_prime_powers_of (Y X) hY1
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
    have hht : (0 : ℝ) ≤ height5 := by norm_num [height5]
    have hht1 : height5 ≤ (1 : ℝ) := by norm_num [height5]
    have key := assembly_arith (sc := scale5 (Y X)) (l4 := ((ell (Y X) : ℕ) : ℝ) ^ 5)
      (N := (Y X : ℝ)) (E := 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2)
      (M4 := mangoldtCount (Y X) 5) (P4 := primeCount (Y X) 5)
      (by unfold scale5; rfl) (by positivity) (Nat.cast_nonneg _) hC2 hC21 hht hht1
      (by linarith [hPP]) hsmall hT1 hT2 hMM hSS' hMX hCC hPE hη.le hη.le
    have hm : margin5 = 2 * C₂ * mainFloor5 - height5 * pairConstant5 := rfl
    rw [hm]
    have hsum8 : ε / 8 + 2 * (ε / 8) + 2 * (ε / 8) + ε / 8 + ε / 8 + ε / 8 = ε := by ring
    rw [hsum8] at key
    exact key
  refine ⟨hmain, ?_⟩
  have hmargin := margin_of_constants htwin hsum
  unfold lk5_margin at hmargin
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmain (margin5 - 1 / 2) (by linarith))
  refine ⟨N₀, fun N hN hev => ?_⟩
  have h := hN₀ N hN hev
  rwa [show margin5 - (margin5 - 1 / 2) = 1 / 2 by ring] at h

end Lk5H

end Goldbach
