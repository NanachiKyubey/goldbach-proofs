import Goldbach.Linnik4AssemblyAuxModel
import Goldbach.Linnik4AssemblyAuxCentered
import Goldbach.Linnik4AssemblyAuxCount
import Goldbach.LinnikAssemblyAuxCounts
import Goldbach.Linnik4Model
import Goldbach.Linnik4ModelAuxGap
import Goldbach.Linnik4Region
import Goldbach.Linnik4Windows
import Goldbach.Linnik4Mass
import Goldbach.Linnik4Selberg
import Goldbach.Linnik4Pairs

/-!
# Module 4H: assembly of the GRH-only theorem for two primes and four powers of two

Deliverables (namespace `Goldbach`):

* `lk4_expansion_of : lk4_expansion`                                   (`…AuxCircle`)
* `lk4_count_le_of : lk4_count_le`                                     (`…AuxCount`)
* `lk4_model_main_of (lk_arithmetic) (lk_cutoff) (lk_twin)`            (`…AuxModel`)
* `lk4_mixed_of (lk_cutoff) (lk_twin)`                                 (`…AuxModel`)
* `lk4_margin_of (lk_twin) (lk_order_sum) (lk4_sigma_odd)`             (`…AuxCentered`)
* `lk4_centered_cost_of (lk4_majorant F) (swap closure) (lk4_outside_mass F)` (`…AuxCentered`)
* `lk4_quantitative_of`, `lk4_target_of` (this file), from the proved K = 4 interfaces
  `lk_cutoff`, `lk_twin`, `lk_order_sum`, `lk_arithmetic` (as hypotheses), the proved modules
  4D, 4R, 4W, 4X, 4S, 4P (imported), and the two unfinished interfaces as hypotheses:
  `lk4_certificate` (data modules 4C, 4M) and `lk4_signed_series` (4T).

The signed weighted count is `gg + 2 fg + ℓ⁴ Re ∫ F_W² ψ e(-Nα)`; with `κ = kapOf N`, `κ² = 1/25`,
the model term gives `2C₂ · mainFloor4`, the centred term costs at most `pairCost4`, and the
mixed term is `o(N ℓ⁴)`. Then `primeCount ≥ (25/36) T_W - ℓ⁴ 4 √N log² N`.
-/

namespace Goldbach

open Finset Filter Linnik Linnik5 Linnik4

noncomputable section

namespace Linnik4Assembly

lemma eventually_even_of_Y' {P : ℕ → Prop} (h : ∀ᶠ X : ℕ in atTop, P (Y X)) :
    ∀ᶠ N : ℕ in atTop, Even N → P N := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨2 * X₀, fun N hN hev => ?_⟩
  obtain ⟨m, hm⟩ := hev
  have hY : Y m = N := by unfold Y; omega
  rw [← hY]
  exact hX₀ m (by omega)

/-- The real arithmetic of the assembly. -/
lemma assembly_arith4 {sc l4 N C2 mf SM Sgg Sfg cent sE mE T s' m' pc A B η : ℝ}
    (hsc : sc = N * l4) (hl4 : 0 ≤ l4) (hN : 0 ≤ N) (hC2 : 0 ≤ C2) (hC21 : C2 ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ 1) (hη : 0 ≤ η)
    (hT : T = Sgg + 2 * Sfg + l4 * cent) (hMM : |Sgg - sc * (2 * C2 * SM)| ≤ η * sc)
    (hSS : mf - η ≤ SM) (hMX : |Sfg| ≤ η * sc) (hCC : |cent| ≤ A * sE + B * mE + η * N)
    (hsE : sE ≤ (s' + η) * N) (hmE : mE ≤ (m' + η) * N) (hpc : pc = A * s' + B * m') :
    (2 * C2 * mf - pc - 8 * η) * sc ≤ T := by
  subst hsc hT hpc
  have hsc0 : 0 ≤ N * l4 := mul_nonneg hN hl4
  have a1 : N * l4 * (2 * C2 * (mf - η)) ≤ N * l4 * (2 * C2 * SM) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a2 : -(η * (N * l4)) ≤ Sgg - N * l4 * (2 * C2 * SM) := (abs_le.mp hMM).1
  have a3 : -(η * (N * l4)) ≤ Sfg := (abs_le.mp hMX).1
  have a4 : -(A * sE + B * mE + η * N) ≤ cent := (abs_le.mp hCC).1
  have a5 : l4 * (-(A * sE + B * mE + η * N)) ≤ l4 * cent := mul_le_mul_of_nonneg_left a4 hl4
  have a6 : A * sE ≤ A * ((s' + η) * N) := mul_le_mul_of_nonneg_left hsE hA
  have a7 : B * mE ≤ B * ((m' + η) * N) := mul_le_mul_of_nonneg_left hmE hB
  have a8 : l4 * (A * sE + B * mE) ≤ l4 * (A * ((s' + η) * N) + B * ((m' + η) * N)) :=
    mul_le_mul_of_nonneg_left (by linarith) hl4
  have a9 : N * l4 * (2 * C2 * η) ≤ N * l4 * (2 * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have a10 : N * l4 * ((A + B) * η) ≤ N * l4 * η :=
    mul_le_mul_of_nonneg_left (by nlinarith) hsc0
  have hη0 : 0 ≤ N * l4 * η := mul_nonneg hsc0 hη
  nlinarith

lemma kapOf_sq (N : ℕ) : kapOf N ^ 2 = kap ^ 2 := by
  unfold kapOf; split_ifs <;> ring

lemma sameConstant_kapOf (N : ℕ) : sameConstant (kapOf N) = sameConstant kap := by
  unfold sameConstant; rw [kapOf_sq]

lemma mixConstant_kapOf (N : ℕ) : mixConstant (kapOf N) = mixConstant kap := by
  unfold mixConstant; rw [kapOf_sq]

lemma deg_designK4 : ∀ mc ∈ designK4, mc.1.deg ≤ 4 := by
  simp [designK4, Mono.deg]

lemma deg_mirror : ∀ mc ∈ mirror designK4, mc.1.deg ≤ 4 := by
  intro mc h
  unfold mirror at h
  obtain ⟨mc', hmc', rfl⟩ := List.mem_map.mp h
  have := deg_designK4 mc' hmc'
  unfold Mono.deg Mono.swap at *
  simp only
  omega

lemma deg_designOf (N : ℕ) : ∀ mc ∈ designOf N, mc.1.deg ≤ 4 := by
  unfold designOf
  split_ifs
  · exact deg_mirror
  · exact deg_designK4

lemma kap_sq_le : kap ^ 2 ≤ 1 := by norm_num [kap]
lemma neg_kap_sq_le : (-kap) ^ 2 ≤ 1 := by norm_num [kap]

/-- `4 √N log² N ≤ η N` at `N = 2X`, eventually. -/
lemma prime_power_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤ η * (Y X : ℝ) := by
  obtain ⟨X₆, -, hX₆⟩ := ps_log_budget_of (4 / η) (1 / 2) 2 (by norm_num)
  filter_upwards [eventually_ge_atTop X₆] with X hX₆'
  have hb := hX₆ X hX₆'
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 / η), div_mul_eq_mul_div,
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
  have h1 : 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2 ≤
      4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
    have := mul_le_mul hsq hlog2 (sq_nonneg _) (by positivity)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hb hs0
  have h3 : Real.sqrt (x X) * (Real.sqrt (x X) * η) = x X * η := by
    rw [← mul_assoc, hsx]
  calc 4 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) ^ 2
      ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := h1
    _ = 2 * (Real.sqrt (x X) * (4 * L X ^ 2)) := by ring
    _ ≤ 2 * (Real.sqrt (x X) * (Real.sqrt (x X) * η)) := by linarith
    _ = η * (Y X : ℝ) := by rw [h3, hN]; ring

/-- The coefficient of the weighted signed count at `N = 2X`. -/
lemma main_X (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series)
    (H : DirichletLZerosOnLine) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (margin4 (cls (Y X)) - ε) * scale (Y X) ≤ TW (Y X) := by
  obtain ⟨F, hpos, hswap, hcw, hmaj⟩ := hcert
  have hout : lk4_outside_mass F := lk4_outside_mass_of hpos lk4_mass_gen_of
    (lk4_bad_measure_of hpos hcw) (lk4_row_majorant_of hpos (lk4_block_deviation_of hpos hcw))
    lk4_model_gap_of
  have hcc := lk4_centered_cost_of hmaj hswap hout
  have hpair := lk4_pair_energy_of hcut htwin hsum harith H (lk4_pair_bound3_closed H)
  have hmm := lk4_model_main_of harith hcut htwin
  have hmx := lk4_mixed_of hcut htwin H
  set η := ε / 8 with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hmm kap designK4 deg_designK4 η hη0,
    hmm (-kap) designK4 deg_designK4 η hη0, hmm (-kap) (mirror designK4) deg_mirror η hη0,
    hmx kap designK4 deg_designK4 η hη0, hmx (-kap) designK4 deg_designK4 η hη0,
    hmx (-kap) (mirror designK4) deg_mirror η hη0, hcc H η hη0,
    hpair kap kap_sq_le η hη0, hpair (-kap) neg_kap_sq_le η hη0,
    LinnikAssembly.tendsto_Y.eventually (hseries η hη0),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1)]
    with X hM1 hM2 hM3 hX1 hX2 hX3 hCC hP1 hP2 hSS hl
  dsimp only at hM1 hM2 hM3 hX1 hX2 hX3 hCC
  have hev : Even (Y X) := ⟨X, by unfold Y; ring⟩
  have hSS' := hSS hev
  -- the model and mixed bounds for the actual weight and design
  have hMM : |signedPat (designOf (Y X)) (Y X)
      (pat (gW (kapOf (Y X)) X) (gW (kapOf (Y X)) X) (Y X)) - scale (Y X) *
        (2 * C₂ * signedMean4 (kapOf (Y X)) (designOf (Y X)) (Y X))| ≤ η * scale (Y X) ∧
      |signedPat (designOf (Y X)) (Y X)
        (pat (fW (kapOf (Y X)) X) (gW (kapOf (Y X)) X) (Y X))| ≤ η * scale (Y X) := by
    unfold kapOf designOf
    by_cases h2 : Y X % 3 = 2
    · rw [if_pos h2, if_neg (by omega)]; exact ⟨hM1, hX1⟩
    · rw [if_neg h2]
      by_cases h1 : Y X % 3 = 1
      · rw [if_pos h1]; exact ⟨hM3, hX3⟩
      · rw [if_neg h1]; exact ⟨hM2, hX2⟩
  have hPE : sameEnergy (kapOf (Y X)) X ≤ (sameConstant kap + η) * (Y X : ℝ) ∧
      mixEnergy (kapOf (Y X)) X ≤ (mixConstant kap + η) * (Y X : ℝ) := by
    have hs := sameConstant_kapOf (Y X)
    have hm := mixConstant_kapOf (Y X)
    unfold kapOf at hs hm ⊢
    split_ifs with h
    · rw [if_pos h] at hs hm; exact hP1
    · rw [if_neg h] at hs hm; rw [← hs, ← hm]; exact hP2
  have hexp := lk4_expansion_of X (kapOf (Y X)) (designOf (Y X)) (by omega) (deg_designOf _)
  dsimp only at hexp
  have hC2 : 0 ≤ C₂ := by linarith [htwin.2.1]
  have hC21 : C₂ ≤ 1 := by linarith [htwin.2.2.1]
  have key := assembly_arith4 (sc := scale (Y X)) (l4 := ((ell (Y X) : ℕ) : ℝ) ^ 4)
    (N := ((Y X : ℕ) : ℝ)) (C2 := C₂) (mf := mainFloor4 (cls (Y X)))
    (A := majA) (B := majB) (η := η)
    (by unfold scale; rfl) (by positivity) (Nat.cast_nonneg _) hC2 hC21
    (by norm_num [majA]) (by norm_num [majB]) (by norm_num [majA, majB]) hη0.le
    hexp hMM.1 hSS' hMM.2 hCC hPE.1 hPE.2 rfl
  have hm : margin4 (cls (Y X)) = 2 * C₂ * mainFloor4 (cls (Y X)) - pairCost4 := rfl
  rw [hm]
  unfold TW
  rw [show ε = 8 * η by rw [hη]; ring]
  exact key

lemma margin_cls (htwin : lk_twin) (hsum : lk_order_sum) (N : ℕ) :
    1 / 100 < margin4 (cls N) := by
  have h := lk4_margin_of htwin hsum (lk4_sigma_odd_of hsum)
  unfold cls
  split_ifs
  · exact h.1
  · exact h.2

/-- The explicit lower bound at `N = 2X`. -/
lemma explicit_X (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series)
    (H : DirichletLZerosOnLine) :
    ∀ᶠ X : ℕ in atTop, (5 / 1000 : ℝ) * scale (Y X) ≤ primeCount (Y X) 4 := by
  filter_upwards [main_X hcut htwin hsum harith hcert hseries H (ε := 1 / 1000) (by norm_num),
    prime_power_small (η := 1 / 1000) (by norm_num),
    LinnikAssembly.tendsto_Y.eventually (hcut.1.eventually_ge_atTop 1),
    eventually_ge_atTop 1] with X hmain hsmall hl hX1
  have hY1 : 1 ≤ Y X := by unfold Y; omega
  obtain ⟨-, hPP⟩ := lk_prime_powers_of (Y X) hY1
  have hcount := lk4_count_le_of (Y X) (by omega)
  have hmar := margin_cls htwin hsum (Y X)
  have hsc0 : 0 ≤ scale (Y X) := by unfold scale; positivity
  have hl4 : (0 : ℝ) ≤ (ell (Y X) : ℝ) ^ 4 := by positivity
  have hpp : (ell (Y X) : ℝ) ^ 4 * 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤
      1 / 1000 * scale (Y X) := by
    unfold scale
    have := mul_le_mul_of_nonneg_left hsmall hl4
    nlinarith
  have h1 : (9 / 1000 : ℝ) * scale (Y X) ≤ TW (Y X) := by
    have : (9 / 1000 : ℝ) * scale (Y X) ≤ (margin4 (cls (Y X)) - 1 / 1000) * scale (Y X) :=
      mul_le_mul_of_nonneg_right (by linarith) hsc0
    linarith
  nlinarith

end Linnik4Assembly

open Linnik4Assembly

/-- The weighted count of two primes and four powers of two under GRH alone: the coefficient
of the signed weighted count with arbitrary loss, and the explicit bound `N ℓ⁴ / 200`. -/
theorem lk4_quantitative_of (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series) :
    lk4_quantitative := by
  intro H
  refine ⟨fun ε hε => eventually_even_of_Y' (P := fun N => (margin4 (cls N) - ε) * scale N ≤ TW N)
    (main_X hcut htwin hsum harith hcert hseries H hε), ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (eventually_even_of_Y' (P := fun N => (5 / 1000 : ℝ) * scale N ≤ primeCount N 4)
      (explicit_X hcut htwin hsum harith hcert hseries H))
  exact ⟨N₀, fun N hN hev => hN₀ N hN hev⟩

/-- Every sufficiently large even `N` is `p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄` with `1 ≤ νᵢ`,
under `DirichletLZerosOnLine` alone. -/
theorem lk4_target_of (hcut : lk_cutoff) (htwin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) (hcert : lk4_certificate) (hseries : lk4_signed_series) :
    lk4_target := by
  intro H
  obtain ⟨N₁, hN₁⟩ := (lk4_quantitative_of hcut htwin hsum harith hcert hseries H).2
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hcut.1.eventually_ge_atTop 1)
  refine ⟨max (max N₁ N₂) 1, fun N hN hev => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂' : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hbound := hN₁ N hN₁' hev
  have hell : 1 ≤ ell N := hN₂ N hN₂'
  have hscale : 0 < scale N := by
    unfold scale
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 : (0 : ℝ) < ell N := by exact_mod_cast hell
    positivity
  have hpos : primeCount N 4 ≠ 0 :=
    (lt_of_lt_of_le (mul_pos (by norm_num) hscale) hbound).ne'
  unfold primeCount tuples at hpos
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hpos
  unfold primeWeight at ht
  obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero ht
  rw [mem_filter, mem_Icc] at hp
  obtain ⟨⟨hp1, hpn⟩, hpp, hqp⟩ := hp
  refine ⟨p, N - powSum t - p, (t 0).val + 1, (t 1).val + 1, (t 2).val + 1, (t 3).val + 1,
    hpp, hqp, by omega, by omega, by omega, by omega, ?_⟩
  have hsum4 : powSum t = 2 ^ ((t 0).val + 1) + 2 ^ ((t 1).val + 1) + 2 ^ ((t 2).val + 1) +
      2 ^ ((t 3).val + 1) := by
    unfold powSum
    rw [Fin.sum_univ_four]
  generalize 2 ^ ((t 0).val + 1) = a at hsum4 ⊢
  generalize 2 ^ ((t 1).val + 1) = b at hsum4 ⊢
  generalize 2 ^ ((t 2).val + 1) = c at hsum4 ⊢
  generalize 2 ^ ((t 3).val + 1) = d at hsum4 ⊢
  generalize powSum t = s at hsum4 hpn ⊢
  omega

end
end Goldbach
