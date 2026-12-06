import Goldbach.Linnik5SelbergAuxWeights
import Goldbach.Linnik5SelbergAuxUpper
import Goldbach.Linnik5SelbergAuxAnalytic
import Goldbach.LinnikConstants

/-!
# 5S · Linnik5Selberg: the GRH Selberg Λ² sieve for prime pairs

Selberg sieve bound with the level written as a power. Fix `ε`, put `δ = min(1/100, ε/1000)`,
`z = ⌊N^{1/4-δ}⌋` and `y = N / N^δ`.

* `lk5_selberg_weights_of` (`Linnik5SelbergAuxWeights`): Selberg's optimal weights, form `= 1/H_h(z)`.
* `lk5_sieve_upper_of` (`Linnik5SelbergAuxUpper`): `siftedPairs ≤ (N-h)·form + K z² √N log² N`.
* `lk5_selberg_pair_bound_of`: `(1-δ) log z ≤ 2C₂ H_*(z) ≤ 2C₂ shiftFactor(h) H_h(z)`
  (`lk5_mass_lower`, `lk5_mass_split`), `log z ≥ (1/4-2δ) log N`, `log y = (1-δ) log N`,
  so the main term is at most `4 A N / ((1-δ)²(1-8δ) log² N) ≤ (4+ε/4) A N / log² N` with
  `A = 2C₂ shiftFactor(h) ≥ 1.32`; the small primes `p ≤ y` and the GRH remainder cost at most
  `(ε/4) A N / log² N`. Every threshold depends only on `ε`, so the bound is uniform in `h`.
-/

namespace Goldbach

open Filter Finset Linnik Linnik5
open scoped Classical Topology

noncomputable section

/-- 5S · the uniform prime-pair bound `PairBound 8` from GRH (Johnston–Trudgian shape). -/
theorem lk5_selberg_pair_bound_of (hlow : lk5_mass_lower) (hsplit : lk5_mass_split) :
    lk5_selberg_pair_bound := by
  intro hGRH ε hε
  obtain ⟨K, hK, hup⟩ := lk5_sieve_upper_of hGRH
  have hC₂ : (6601 / 10000 : ℝ) < C₂ := lk_twin_of.2.1
  set δ : ℝ := min (1 / 100) (ε / 1000) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 100 := min_le_left _ _
  have hδε : δ ≤ ε / 1000 := min_le_right _ _
  have hc : (0 : ℝ) < 33 / 100 * ε := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlow δ hδ)
  have hθ : 0 < 1 / 4 - δ := by linarith
  have tS : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 - δ)) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have tL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    ((tS.eventually_ge_atTop (max 2 (T₀ : ℝ))).and
      ((tL.eventually_ge_atTop (1 / δ)).and
        (tL.eventually_ge_atTop (256 * (1 + 2 * K) / (33 / 100 * ε * δ ^ 4))))))
  refine ⟨N₀, fun N hN h hh hhN heven => ?_⟩
  obtain ⟨hN2, hs, hL1, hL2⟩ := hN₀ N hN
  obtain ⟨hz1, hzT, hzN, hzy, hy1, hly, hlz, herr⟩ :=
    Linnik5Sel.params_of hδ hδ1 hK hc hN2 hs hL1 hL2
  obtain ⟨ξ, hξ1, hξsupp, hξabs, hform⟩ :=
    lk5_selberg_weights_of h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hh hz1
  have hsp := hup N h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ hh hhN hz1 hzN hξ1 hξsupp hξabs
  have hHm := Linnik5Sel.sieveMass_pos (h := h) hz1
  have hsf := Linnik5Sel.shiftFactor_ge_one h
  have hm1 := hT₀ ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hzT
  have hm2 := hsplit h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hh heven
  have hmass : (1 - δ) * Real.log ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ≤
      (2 * C₂ * shiftFactor h) * sieveMass h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ := by
    calc _ ≤ 2 * C₂ * ∑ d ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊, hWeight d := hm1
      _ ≤ 2 * C₂ * (shiftFactor h * sieveMass h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
          mul_le_mul_of_nonneg_left hm2 (by linarith)
      _ = _ := by ring
  have hsp' : siftedPairs N h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ≤
      (N : ℝ) * (1 / sieveMass h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) +
        K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by
    have h1 : ((N - h : ℕ) : ℝ) * selbergForm h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ ≤
        (N : ℝ) * (1 / sieveMass h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) := by
      calc _ ≤ ((N - h : ℕ) : ℝ) * (1 / sieveMass h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
            mul_le_mul_of_nonneg_left hform (Nat.cast_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N h)
            (one_div_pos.mpr hHm).le
    linarith
  have hcount := Linnik5Sel.jtPairs_mul_log_le N h ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hy1 hzy
  have hA : (132 / 100 : ℝ) ≤ 2 * C₂ * shiftFactor h := by
    have : C₂ ≤ C₂ * shiftFactor h := le_mul_of_one_le_right (by linarith) hsf
    linarith
  have hL0 : 0 < Real.log N := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hfin := Linnik5Sel.final_bound hε hδ hδ1 hδε hN0 hL0 hA hHm hcount hsp' hmass hlz hly herr
  calc (jtPairs N h : ℝ) ≤ (4 + ε / 2) * (2 * C₂ * shiftFactor h) * N / Real.log N ^ 2 := hfin
    _ = (selbergC₁ + ε) * C₂ * (N : ℝ) / (Real.log N) ^ 2 * shiftFactor h := by
        unfold selbergC₁
        ring

end

end Goldbach
