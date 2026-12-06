import Goldbach.Linnik4SeriesAuxCert

/-!
# Module 4T · the signed weighted singular series (plan §2.7, items 4–7)

`lk4_signed_series_of`: from `lk_cutoff`, `lk_arithmetic` and `lk_order_sum`, for every `ε > 0`
and every sufficiently large even `N`,
`mainFloor4 (cls N) - ε ≤ signedMean4 (kapOf N) (designOf N) N`.

* Each pattern count of the weighted series is `λ_m` times the pattern sum of `localMass3`
  (`patCount_seriesW`: the class of the target mod 3 is constant along a pattern).
* For the 16 divisors of `5005` and the 594 extra moduli `d ≤ 2001`, the actual exponent law is
  within `O(o_d / ℓ)` of the limit law (`pG_hybrid`); the remaining moduli cost at most
  `2^(-k) (σ - retained4)` plus `o(1)` (`uniform_main`: largest atom, `σ = Σ K̄ h / o` over
  moduli prime to 3, Rankin's trick).
* The limit laws are certified by the kernel (`Linnik4SeriesCheck01/02`, `cert4_le`), for the
  three classes of `N mod 3`; the class `N ≡ 1` uses the mirror design directly.

Helper files: `Linnik4SeriesAuxBasic`, `…AuxPack`, `…AuxLaws`, `…AuxTail`, `…AuxCert`.
-/

namespace Goldbach.Lk4T

open Finset Filter Goldbach.Linnik Goldbach.Linnik4

noncomputable section

lemma design_deg (N : ℕ) : ∀ mc ∈ designOf N, 1 ≤ mc.1.deg ∧ mc.1.deg ≤ 4 := by
  unfold designOf
  split_ifs <;> simp [mirror, designK4, Mono.swap, Mono.deg]

lemma signedMean_eq {κ : ℝ} {D : Design} {N : ℕ} (hD : ∀ mc ∈ D, mc.1.deg ≤ 4)
    (hN : 4 * 2 ^ ell N < N) :
    signedMean4 κ D N = ((coefs D κ (N % 3)).map fun e => e.2 * Tn N e.1).sum := by
  unfold signedMean4 coefs
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun mc hmc => ?_)
  have hl : (kinds mc.1).length ≤ 4 := by rw [kinds_length]; exact hD mc hmc
  simp only [Function.comp_apply, Tn]
  rw [patCount_seriesW κ mc.1 hl hN, kinds_length]
  ring

lemma comb_lower (cs : List (List ℕ × ℝ)) (T Y Z u : List ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ e ∈ cs, Y e.1 ≤ T e.1 ∧ T e.1 ≤ Y e.1 + u e.1 + ε ∧ |Y e.1 - Z e.1| ≤ ε) :
    (cs.map fun e => e.2 * Z e.1).sum - 2 * ε * (cs.map fun e => |e.2|).sum -
      (cs.map fun e => if e.2 < 0 then -e.2 * u e.1 else 0).sum ≤
        (cs.map fun e => e.2 * T e.1).sum := by
  induction cs with
  | nil => simp
  | cons e cs ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    have h3' := abs_le.mp h3
    have key : e.2 * Z e.1 - 2 * ε * |e.2| - (if e.2 < 0 then -e.2 * u e.1 else 0) ≤
        e.2 * T e.1 := by
      split_ifs with hneg
      · rw [abs_of_neg hneg]
        have a1 := mul_le_mul_of_nonpos_left h2 hneg.le
        have a2 := mul_le_mul_of_nonpos_left (show Y e.1 ≤ Z e.1 + ε by linarith) hneg.le
        nlinarith
      · replace hneg := not_lt.mp hneg
        rw [abs_of_nonneg hneg]
        have a1 := mul_le_mul_of_nonneg_left h1 hneg
        have a2 := mul_le_mul_of_nonneg_left (show Z e.1 - ε ≤ Y e.1 by linarith) hneg
        have a3 := mul_nonneg hneg hε
        nlinarith
    linarith

lemma Z_rearrange (cs : List (List ℕ × ℝ)) (rows : List (ℕ × ℕ)) (N : ℕ) :
    (cs.map fun e => e.2 * Zn rows N e.1).sum =
      (rows.map fun p => hWeight p.1 * Fco cs p.1 p.2 (N : ZMod p.1)).sum := by
  unfold Zn Fco
  have e1 : (cs.map fun e => e.2 * (rows.map fun p => hWeight p.1 * ((1 / 2) ^ e.1.length *
      (lawZ p.1 p.2 e.1 (N : ZMod p.1) : ℝ) / (p.2 : ℝ) ^ e.1.length)).sum) =
      (cs.map fun e => (rows.map fun p => hWeight p.1 * (e.2 * ((1 / 2) ^ e.1.length *
        (lawZ p.1 p.2 e.1 (N : ZMod p.1) : ℝ) / (p.2 : ℝ) ^ e.1.length))).sum) := by
    refine List.map_congr_left fun e _ => ?_
    rw [← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    ring
  rw [e1, list_sum_comm]
  refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
  rw [← List.sum_map_mul_left]

/-- The signed weighted singular series, for all three classes of `N mod 3`. -/
theorem lk4_signed_series_of (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk4_signed_series := by
  intro ε hε
  filter_upwards [uniform_main hc ha hs rows4_ok ret4_le (ε / 40) (by positivity)] with N hN _
  obtain ⟨hN4, hU⟩ := hN
  set cs := coefs (designOf N) (kapOf N) (N % 3) with hcsdef
  have hcs : cs = tabCo (tabOf (N % 3)) := coefs_tab N
  have hlen : ∀ e ∈ cs, 1 ≤ e.1.length ∧ e.1.length ≤ 4 := by
    rw [hcs]
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact tabs_len _ e' he'
  rw [signedMean_eq (fun mc hmc => (design_deg N mc hmc).2) hN4]
  have hlow := comb_lower cs (Tn N) (Yn rows4 N) (Zn rows4 N)
    (fun ks => (1 / 2) ^ ks.length * (sigma - retained4)) (by positivity : (0 : ℝ) ≤ ε / 40)
    (fun e he => hU e.1 (hlen e he).1 (hlen e he).2)
  rw [Z_rearrange] at hlow
  have hcert := cert4_le N
  have htail : (cs.map fun e => if e.2 < 0 then -e.2 * ((1 / 2) ^ e.1.length *
      (sigma - retained4)) else 0).sum = tailCoef (cls N) * (sigma - retained4) := by
    rw [← (tab_facts N).1, ← hcs]
    unfold tailOf
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    split_ifs <;> ring
  have habs : (cs.map fun e => |e.2|).sum ≤ 20 := by
    have := (tab_facts N).2
    rw [← hcs] at this
    exact this
  have habs0 : 0 ≤ (cs.map fun e => |e.2|).sum :=
    List.sum_nonneg fun x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _
  have hε2 : 2 * (ε / 40) * (cs.map fun e => |e.2|).sum ≤ ε := by nlinarith
  unfold mainFloor4
  rw [htail] at hlow
  linarith

end

end Goldbach.Lk4T

namespace Goldbach

/-- Module 4T: the signed weighted series `lk4_signed_series`. -/
theorem lk4_signed_series_of (hc : lk_cutoff) (ha : lk_arithmetic) (hs : lk_order_sum) :
    lk4_signed_series :=
  Lk4T.lk4_signed_series_of hc ha hs

end Goldbach
