import Goldbach.DigitsDefs
import Goldbach.ModelMajor
import Goldbach.DigitsMainAuxSplit
import Goldbach.DigitsMainAuxTail
import Goldbach.DigitsMainAuxBlocks

/-!
# Goldbach.DigitsMain: the main term with the project's model (module M7 of Theorem D_g)

Deliverables (namespace `Goldbach`), each taking exactly the allowed interface statements of
`Goldbach.DigitsDefs` as hypotheses:

* `dg_main_error_of (hd : dg_digits) (hl : dg_local_l1) (ht : dg_threshold)
    (hp : dg_pointwise) (hls : dg_large_sieve) : dg_main_error`;
* `dg_main_of (hd : dg_digits) (hr : dg_model_ramanujan) (hk : dg_kluyver) (hlm : dg_local_main)
    (hp : dg_pointwise) (hls : dg_large_sieve) (hl : dg_local_l1) (ht : dg_threshold) : dg_main`.

Proof of `dg_main_error_of`.  Fix `g ≥ 10^5`, `b`, `ε`; `θ = g M(g)/(g-1)`, `s = log_g θ`
(`2 s < 3/4` is `dg_threshold` (ii)).  Split the error moduli at `R₀ = 2^{i₀}`.

* `q ≤ R₀`: `dg_pointwise` gives `fracMass ≤ R₀ (g-1)^k (7/10)^{⌊k/(⌊log_g R₀⌋+2)⌋} ≤ (ε/2)(g-1)^k`
  for `k` large (`low_range_bound`, `exists_pow_small`).
* `q ∈ (2^i, 2^{i+1}]`, `i ≥ i₀`: `1/φ(q) ≤ 2/(2^{3/4})^i` and `dg_large_sieve` with `R = 2^{i+1}`,
  `j = ⌈log_g 4^{i+1}⌉` give `(g-1)^k · 10 θ 4^s (i+1) ρ^i`, `ρ = 4^s/2^{3/4} < 1`
  (`block_total`); the sum over the blocks is a tail of a convergent series (`tail_small`).
  The condition `j ≤ k` holds because `4^{i+1} < t^8`, `g ≤ t^4`, `t = N^{1/12}` (`clog_le_kdig`).

Proof of `dg_main_of`: `dg_model_ramanujan`, the split `Icc 1 Q0 = g.divisors ⊔ badModuli ⊔ {μ = 0}`
(`sum_Icc_split`), `dg_local_main` for the first block, `dg_kluyver` for the second
(`kluyver_bound`), then `dg_main_error_of`.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits
open Goldbach.DigitsMain

noncomputable section

namespace DigitsMain

/-- `j ≤ k` in the large sieve: `⌈log_g 4^{i+1}⌉ ≤ ⌊log_g N⌋` whenever `2^i < Q0par N`,
`N ≥ 16^12` and `N ≥ g^3`. -/
theorem clog_le_kdig {g N i : ℕ} (hg : 2 ≤ g) (hN : 16 ^ 12 ≤ N) (hgN : g ^ 3 ≤ N)
    (hiQ : 2 ^ i < Exc.Q0par N) : Nat.clog g (4 ^ (i + 1)) ≤ kdig g N := by
  obtain ⟨ht16, hN12, -, -, -, hQle, -, -⟩ := Exc.par_facts hN
  have ht0 : 0 ≤ Exc.tpar N := by linarith
  have h1 : (2 : ℝ) ^ (i + 1) < Exc.tpar N ^ 4 := by
    have h : ((2 ^ i : ℕ) : ℝ) + 1 ≤ (Exc.Q0par N : ℝ) := by exact_mod_cast hiQ
    push_cast at h
    rw [pow_succ]
    linarith
  have h2 : ((4 ^ (i + 1) : ℕ) : ℝ) < Exc.tpar N ^ 8 := by
    have e : ((4 ^ (i + 1) : ℕ) : ℝ) = ((2 : ℝ) ^ (i + 1)) ^ 2 := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e]
    calc ((2 : ℝ) ^ (i + 1)) ^ 2 < (Exc.tpar N ^ 4) ^ 2 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      _ = Exc.tpar N ^ 8 := by ring
  have h3 : (g : ℝ) ≤ Exc.tpar N ^ 4 := by
    have h : (g : ℝ) ^ 3 ≤ (Exc.tpar N ^ 4) ^ 3 := by
      have h' : ((g ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hgN
      push_cast at h'
      calc (g : ℝ) ^ 3 ≤ N := h'
        _ = (Exc.tpar N ^ 4) ^ 3 := by rw [hN12]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 h
  have hg1 : 1 < g := hg
  have hx : 1 < 4 ^ (i + 1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hj : 0 < Nat.clog g (4 ^ (i + 1)) := Nat.clog_pos hg1 hx
  have hlt := Nat.pow_pred_clog_lt_self hg1 hx
  obtain ⟨j', hj'⟩ : ∃ j', Nat.clog g (4 ^ (i + 1)) = j' + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos hj).symm⟩
  rw [hj'] at hlt ⊢
  simp only [Nat.pred_succ] at hlt
  have h4 : ((g ^ j' : ℕ) : ℝ) < Exc.tpar N ^ 8 := lt_trans (by exact_mod_cast hlt) h2
  have h5 : ((g ^ (j' + 1) : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast at h4 ⊢
    rw [pow_succ, hN12]
    calc (g : ℝ) ^ j' * g ≤ Exc.tpar N ^ 8 * Exc.tpar N ^ 4 :=
          mul_le_mul h4.le h3 (by positivity) (by positivity)
      _ = Exc.tpar N ^ 12 := by ring
  have h6 : g ^ (j' + 1) ≤ N := by exact_mod_cast h5
  exact Nat.le_log_of_pow_le hg1 h6

/-- `g ≤ Q0par N` once `N ≥ 8 g^3`. -/
theorem g_le_Q0par {g N : ℕ} (hN : 8 * g ^ 3 ≤ N) : g ≤ Exc.Q0par N := by
  unfold Exc.Q0par
  apply Nat.le_floor
  have ht0 := Exc.tpar_nonneg N
  have h12 := Exc.tpar_pow12 N
  have h : (2 * (g : ℝ)) ^ 3 ≤ (Exc.tpar N ^ 4) ^ 3 := by
    have h' : ((8 * g ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h'
    calc (2 * (g : ℝ)) ^ 3 = 8 * (g : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) := h'
      _ = (Exc.tpar N ^ 4) ^ 3 := by rw [← h12]; ring
  have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).1 h
  linarith

/-- `digitModel` as a double sum over the moduli `q ≤ Q0par N` (`dg_model_ramanujan`). -/
theorem digitModel_eq (hr : dg_model_ramanujan) (g b N : ℕ) :
    digitModel g b N = ∑ q ∈ Icc 1 (Exc.Q0par N), ∑ a ∈ digitSet g b (kdig g N),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        ModelCount.ram q (N - a) := by
  unfold digitModel dset
  rw [Finset.sum_congr rfl (fun a _ => hr (Exc.Q0par N) (N - a))]
  exact Finset.sum_comm

/-- The `q ∣ g` block is the main term; what is left is the sum over `badModuli`. -/
theorem digitModel_split (hr : dg_model_ramanujan) (hlm : dg_local_main) {g b N : ℕ}
    (hg : 2 ≤ g) (hb : b < g) (hk1 : 1 ≤ kdig g N) (hgk : g ^ kdig g N ≤ N)
    (hgQ : g ≤ Exc.Q0par N) :
    digitModel g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N =
      ∑ q ∈ badModuli g (Exc.Q0par N), ∑ a ∈ digitSet g b (kdig g N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ModelCount.ram q (N - a) := by
  rw [digitModel_eq hr, sum_Icc_split (by omega) hgQ _ ?_]
  · have h2 : ∑ q ∈ g.divisors, ∑ a ∈ digitSet g b (kdig g N),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ModelCount.ram q (N - a) = singA g b N * ((g : ℝ) - 1) ^ kdig g N := by
      rw [Finset.sum_comm]
      exact hlm g b (kdig g N) N hg hb hk1 hgk
    rw [h2]
    ring
  · intro q hq
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
    simp

/-- The error moduli of the model sum are bounded by `fracMass` (`dg_kluyver`). -/
theorem bad_bound (hk : dg_kluyver) (g b k N Q0 : ℕ) (hA : ∀ a ∈ digitSet g b k, a ≤ N) :
    |∑ q ∈ badModuli g Q0, ∑ a ∈ digitSet g b k,
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
          ModelCount.ram q (N - a)| ≤ fracMass g b k (badModuli g Q0) := by
  rw [fracMass_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun q hq => ?_))
  have hq1 : 0 < q := (Finset.mem_Icc.1 (Finset.mem_filter.1 hq).1).1
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq1
  have hmu : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    exact_mod_cast this
  rw [← Finset.mul_sum, abs_mul]
  have h1 := kluyver_bound hk g b k N q hq1 hA
  have h2 : |((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)| ≤
      1 / (Nat.totient q : ℝ) := by
    rw [abs_div, abs_of_pos hφ]
    exact div_le_div_of_nonneg_right hmu hφ.le
  calc |((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)| *
        |∑ a ∈ digitSet g b k, ModelCount.ram q (N - a)|
      ≤ (1 / (Nat.totient q : ℝ)) * Tq g b k q :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = Tq g b k q / (Nat.totient q : ℝ) := by ring

end DigitsMain

set_option linter.unusedVariables false in
/-- The error moduli contribute `o((g-1)^k)`.  The hypothesis `hd : dg_digits` is part of the
frozen signature of module M7 but is not needed for this statement (it is used in
`dg_main_of`); the unused-variable lint is switched off for it. -/
theorem dg_main_error_of (hd : dg_digits) (hl : dg_local_l1) (ht : dg_threshold)
    (hp : dg_pointwise) (hls : dg_large_sieve) : dg_main_error := by
  intro g b hg hb ε hε
  have hg43 : 43 ≤ g := by omega
  have hg3 : 3 ≤ g := by omega
  have hg2 : 2 ≤ g := by omega
  have hg1 : 1 < g := by omega
  have hgR3 : (3 : ℝ) ≤ g := by exact_mod_cast hg3
  have hgm : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  -- the constants `θ`, `s`, `ρ`
  set θ : ℝ := (g : ℝ) * Mbound g / ((g : ℝ) - 1) with hθdef
  have hθ1 : 1 ≤ θ := theta_ge_one hg2
  have hθ0 : 0 < θ := by linarith
  obtain ⟨s, hs0, hs, h2s⟩ := exists_exponent hg2 hθ1 (ht g hg).2.1
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hw0 : (0 : ℝ) < (4 : ℝ) ^ s := by positivity
  have hρ0 : 0 ≤ (4 : ℝ) ^ s / (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hρ1 : (4 : ℝ) ^ s / (2 : ℝ) ^ (3 / 4 : ℝ) < 1 := (div_lt_one hr0).2 (rho_lt_one h2s)
  have hc : 0 ≤ 10 * θ * (4 : ℝ) ^ s := by positivity
  obtain ⟨i₀, hi₀⟩ := tail_small hc hρ0 hρ1 (half_pos hε)
  -- the small moduli `q ≤ R₀ = 2^{i₀}`
  obtain ⟨m₀, hm₀⟩ := exists_pow_small (((2 ^ i₀ : ℕ)) : ℝ) (half_pos hε)
  set k₀ : ℕ := m₀ * (Nat.log g (2 ^ i₀) + 2) with hk₀
  refine Filter.eventually_atTop.2 ⟨16 ^ 12 + g ^ 3 + g ^ k₀, fun N hN => ?_⟩
  have hN1 : 16 ^ 12 ≤ N := by omega
  have hN2 : g ^ 3 ≤ N := by omega
  have hN3 : g ^ k₀ ≤ N := by omega
  have hkk : k₀ ≤ kdig g N := Nat.le_log_of_pow_le hg1 hN3
  set k := kdig g N with hkdef
  set Q0 := Exc.Q0par N with hQ0
  have hk0 : 0 < ((g : ℝ) - 1) ^ k := by positivity
  rw [fracMass_eq]
  have hsplit : ∑ q ∈ badModuli g Q0, Tq g b k q / (Nat.totient q : ℝ) =
      ∑ q ∈ (badModuli g Q0).filter (fun q => q ≤ 2 ^ i₀), Tq g b k q / (Nat.totient q : ℝ) +
      ∑ q ∈ (badModuli g Q0).filter (fun q => ¬ q ≤ 2 ^ i₀),
        Tq g b k q / (Nat.totient q : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- low part
  have hlow : ∑ q ∈ (badModuli g Q0).filter (fun q => q ≤ 2 ^ i₀),
      Tq g b k q / (Nat.totient q : ℝ) ≤ ε / 2 * ((g : ℝ) - 1) ^ k := by
    refine (low_range_bound hp hg43 hb).trans ?_
    have hm : m₀ ≤ k / (Nat.log g (2 ^ i₀) + 2) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      exact hkk
    have := hm₀ _ hm
    calc (((2 ^ i₀ : ℕ)) : ℝ) * (((g : ℝ) - 1) ^ k * (7 / 10 : ℝ) ^ (k / (Nat.log g (2 ^ i₀) + 2)))
        = ((g : ℝ) - 1) ^ k *
            ((((2 ^ i₀ : ℕ)) : ℝ) * (7 / 10 : ℝ) ^ (k / (Nat.log g (2 ^ i₀) + 2))) := by ring
      _ ≤ ((g : ℝ) - 1) ^ k * (ε / 2) := mul_le_mul_of_nonneg_left this hk0.le
      _ = ε / 2 * ((g : ℝ) - 1) ^ k := by ring
  -- high part
  have hhigh : ∑ q ∈ (badModuli g Q0).filter (fun q => ¬ q ≤ 2 ^ i₀),
      Tq g b k q / (Nat.totient q : ℝ) ≤ ε / 2 * ((g : ℝ) - 1) ^ k := by
    set S := (badModuli g Q0).filter (fun q => ¬ q ≤ 2 ^ i₀) with hS
    have hSQ : ∀ q ∈ S, q ≤ Q0 := by
      intro q hq
      have := (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).1
      exact (Finset.mem_Icc.1 this).2
    refine (dyadic_sum_le (fun q => Tq g b k q / (Nat.totient q : ℝ)) S i₀
      (fun m => ((g : ℝ) - 1) ^ k * (10 * θ * (4 : ℝ) ^ s * (((i₀ + m : ℕ) : ℝ) + 1) *
        ((4 : ℝ) ^ s / (2 : ℝ) ^ (3 / 4 : ℝ)) ^ (i₀ + m)))
      (fun q hq => not_le.1 (Finset.mem_filter.1 hq).2) ?_ Q0 ?_).trans ?_
    · intro m
      rw [← Finset.sum_filter]
      by_cases hne : (S.filter (fun q => 2 ^ (i₀ + m) < q ∧ q ≤ 2 ^ (i₀ + m + 1))).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hne
        have hq₀' := Finset.mem_filter.1 hq₀
        have hjk : Nat.clog g (4 ^ (i₀ + m + 1)) ≤ kdig g N :=
          clog_le_kdig hg2 hN1 hN2 (lt_of_lt_of_le hq₀'.2.1 (hSQ q₀ hq₀'.1))
        exact block_total hls hl totientLowerBound hg3 hb hjk _
          (fun q hq => (Finset.mem_filter.1 hq).2) rfl hs hs0
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
        positivity
    · intro q hq
      calc q ≤ Q0 := hSQ q hq
        _ ≤ 2 ^ Q0 := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (i₀ + Q0) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
    · rw [← Finset.mul_sum]
      calc ((g : ℝ) - 1) ^ k * ∑ m ∈ range Q0, 10 * θ * (4 : ℝ) ^ s * (((i₀ + m : ℕ) : ℝ) + 1) *
            ((4 : ℝ) ^ s / (2 : ℝ) ^ (3 / 4 : ℝ)) ^ (i₀ + m)
          ≤ ((g : ℝ) - 1) ^ k * (ε / 2) := mul_le_mul_of_nonneg_left (hi₀ Q0) hk0.le
        _ = ε / 2 * ((g : ℝ) - 1) ^ k := by ring
  rw [hsplit]
  calc _ ≤ ε / 2 * ((g : ℝ) - 1) ^ k + ε / 2 * ((g : ℝ) - 1) ^ k := add_le_add hlow hhigh
    _ = ε * ((g : ℝ) - 1) ^ k := by ring

/-- The model sum over `A` is `𝔖_A(N) (g-1)^k (1 + o(1))`. -/
theorem dg_main_of (hd : dg_digits) (hr : dg_model_ramanujan) (hk : dg_kluyver)
    (hlm : dg_local_main) (hp : dg_pointwise) (hls : dg_large_sieve) (hl : dg_local_l1)
    (ht : dg_threshold) : dg_main := by
  intro g b hg hb ε hε
  have hg2 : 2 ≤ g := by omega
  have hg1 : 1 < g := hg2
  have hE := dg_main_error_of hd hl ht hp hls g b hg hb ε hε
  refine (hE.and (Filter.eventually_ge_atTop (8 * g ^ 3))).mono (fun N hN => ?_)
  obtain ⟨hN1, hN2⟩ := hN
  have hgN : g ≤ N := by
    have : g ≤ g ^ 3 := Nat.le_self_pow (by norm_num) g
    omega
  have hk1 : 1 ≤ kdig g N := Nat.le_log_of_pow_le hg1 (by simpa using hgN)
  have hgk : g ^ kdig g N ≤ N := Nat.pow_log_le_self g (by omega)
  have hgQ : g ≤ Exc.Q0par N := DigitsMain.g_le_Q0par hN2
  have hAle : ∀ a ∈ digitSet g b (kdig g N), a ≤ N := by
    intro a ha
    have h1 := Finset.mem_range.1 ((hd g b (kdig g N) hg2 hb).2.1 ha)
    exact (lt_of_lt_of_le h1 hgk).le
  rw [DigitsMain.digitModel_split hr hlm hg2 hb hk1 hgk hgQ]
  exact (DigitsMain.bad_bound hk g b (kdig g N) N (Exc.Q0par N) hAle).trans hN1

end

end Goldbach
