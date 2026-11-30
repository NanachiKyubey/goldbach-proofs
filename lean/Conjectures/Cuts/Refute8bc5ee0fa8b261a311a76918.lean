import Mathlib

open scoped BigOperators

namespace Refutation

def x1 : ℕ → Finset ℕ :=
  fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ))

def x2 : ℕ → Finset ℕ :=
  fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2)

noncomputable def x3 : ℕ → ℕ → ℝ :=
  fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) *
    ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ))

noncomputable def x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊

def x6 : ℕ → Finset ℕ :=
  fun (x6 : ℕ) => Finset.filter Even (Finset.Icc x6 ((2 : ℕ) * x6))

abbrev x7 : ℕ → ℕ → ℝ → ℝ → Prop :=
  fun (x7 x8 : ℕ) (x9 x10 : ℝ) =>
    x8.primeFactorsList.length = (2 : ℕ) ∧ (↑x7 : ℝ) ^ x9 < (↑x8.minFac : ℝ) ∧
      (↑x8.minFac : ℝ) ≤ (↑x7 : ℝ) ^ x10

noncomputable def x8 : ℝ → ℝ → ℝ :=
  fun (x8 x9 : ℝ) => Real.log (x9 * ((1 : ℝ) - x8) / (x8 * ((1 : ℝ) - x9)))

noncomputable def cnt (x12 x13 x14 x15 : ℝ) (n : ℕ) : ℕ :=
  (Finset.filter (fun (x25 : ℕ) => x25.Coprime n ∧ x7 n x25 x12 x13 ∧
      x7 n (n - x25) x14 x15) (x1 n)).card

lemma minFac_sq_le_of_semiprime {a : ℕ} (h : a.primeFactorsList.length = 2) :
    a.minFac ^ 2 ≤ a := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Nat.primeFactorsList_zero] at h
    simp at h
  obtain ⟨p, q, hpq⟩ : ∃ p q, a.primeFactorsList = [p, q] := List.length_eq_two.mp h
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (by rw [hpq]; simp)
  have haeq : a = p * q := by
    have hprod := Nat.prod_primeFactorsList ha0
    rw [hpq] at hprod
    simpa using hprod.symm
  calc a.minFac ^ 2 = a.minFac * a.minFac := by ring
    _ ≤ p * q := Nat.mul_le_mul
        (Nat.minFac_le_of_dvd hp.two_le (by rw [haeq]; exact dvd_mul_right p q))
        (Nat.minFac_le_of_dvd hq.two_le (by rw [haeq]; exact dvd_mul_left q p))
    _ = a := haeq.symm

lemma no_semiprime {n a : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hlen : a.primeFactorsList.length = 2)
    (hbig : (↑n : ℝ) ^ (1 / 2 - ε) < (↑a.minFac : ℝ))
    (hrange : a ≤ 2 * n / 3)
    (hlog : 2 * ε * Real.log (↑n : ℝ) ≤ Real.log (3 / 2)) : False := by
  have hsq : a.minFac ^ 2 ≤ a := minFac_sq_le_of_semiprime hlen
  have hsqR : ((↑a.minFac : ℝ)) ^ 2 ≤ (↑a : ℝ) := by exact_mod_cast hsq
  have hnn : 0 ≤ (↑n : ℝ) ^ (1 / 2 - ε) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h1 : ((↑n : ℝ) ^ (1 / 2 - ε)) ^ 2 < ((↑a.minFac : ℝ)) ^ 2 := by nlinarith
  have hkey : ((↑n : ℝ) ^ (1 / 2 - ε)) ^ (2 : ℕ) = (↑n : ℝ) ^ ((1 / 2 - ε) * 2) := by
    calc ((↑n : ℝ) ^ (1 / 2 - ε)) ^ (2 : ℕ)
        = ((↑n : ℝ) ^ (1 / 2 - ε)) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = (↑n : ℝ) ^ ((1 / 2 - ε) * 2) :=
          (Real.rpow_mul (Nat.cast_nonneg n) (1 / 2 - ε) 2).symm
  have h2 : (↑n : ℝ) ^ ((1 / 2 - ε) * 2) < (↑a : ℝ) := by linarith [h1, hkey]
  have h3 : (↑n : ℝ) ^ (1 - 2 * ε) < (↑a : ℝ) := by
    have h : (1 / 2 - ε) * 2 = 1 - 2 * ε := by ring
    rwa [h] at h2
  have hr : (↑a : ℝ) ≤ 2 * (↑n : ℝ) / 3 := by
    calc (↑a : ℝ) ≤ ↑(2 * n / 3) := by exact_mod_cast hrange
      _ ≤ (↑(2 * n) : ℝ) / 3 := Nat.cast_div_le
      _ = 2 * (↑n : ℝ) / 3 := by push_cast; ring
  have hnpos : (0 : ℝ) < (↑n : ℝ) := by exact_mod_cast hn
  have h5 : (↑n : ℝ) ^ (1 - 2 * ε) = (↑n : ℝ) * (↑n : ℝ) ^ (-(2 * ε)) := by
    rw [show (1 - 2 * ε) = 1 + (-(2 * ε)) by ring, Real.rpow_add hnpos, Real.rpow_one]
  have h5' : (↑n : ℝ) ^ (-(2 * ε)) * (↑n : ℝ) = (↑n : ℝ) ^ (1 - 2 * ε) := by
    rw [h5, mul_comm]
  have h4 : (↑n : ℝ) ^ (-(2 * ε)) < 2 / 3 := by
    have h6 : (↑n : ℝ) ^ (-(2 * ε)) * (↑n : ℝ) < (2 / 3) * (↑n : ℝ) := by
      linarith [h3, hr, h5']
    by_contra hge
    push_neg at hge
    have h7 : (2 / 3) * (↑n : ℝ) ≤ (↑n : ℝ) ^ (-(2 * ε)) * (↑n : ℝ) :=
      mul_le_mul_of_nonneg_right hge hnpos.le
    linarith
  have ht : 0 < (↑n : ℝ) ^ (2 * ε) := Real.rpow_pos_of_pos hnpos _
  have h6 : ((↑n : ℝ) ^ (2 * ε))⁻¹ < 2 / 3 := by
    rwa [Real.rpow_neg (Nat.cast_nonneg n)] at h4
  have h7 : (3 / 2 : ℝ) < (↑n : ℝ) ^ (2 * ε) := by
    have h := mul_lt_mul_of_pos_right h6 ht
    rw [inv_mul_cancel₀ ht.ne'] at h
    linarith
  have h8 : (↑n : ℝ) ^ (2 * ε) ≤ 3 / 2 := by
    rw [Real.rpow_def_of_pos hnpos]
    have h := Real.exp_le_exp.mpr (by linarith : Real.log (↑n : ℝ) * (2 * ε) ≤ Real.log (3 / 2))
    rwa [Real.exp_log (by norm_num)] at h
  linarith

theorem statement_false :
    ¬ (∃ (x9 : ℝ) (x10 : ℝ), (0 : ℝ) < x10 ∧ (0 : ℝ) < x9 ∧ ∃ (x11 : ℕ),
        ∀ (x12 x13 x14 x15 : ℝ),
          (1 / 3 : ℝ) ≤ x12 → x12 < x13 → x13 ≤ (1 / 2 : ℝ) →
          (1 / 3 : ℝ) ≤ x14 → x14 < x15 → x15 ≤ (1 / 2 : ℝ) →
          ∀ (x22 : ℕ), x11 ≤ x22 →
            ∑ x26 ∈ x6 x22,
                |(↑(cnt x12 x13 x14 x15 x26) : ℝ) / x3 x26 (x5 x26) -
                  ((Real.exp Real.eulerMascheroniConstant / (3 : ℝ)) ^ (2 : ℕ) *
                    x8 x12 x13 * x8 x14 x15)|
              ≤ x9 * (↑x22 : ℝ) ^ (-x10) * (↑(x6 x22).card : ℝ)) := by
  rintro ⟨x9, x10, h10, h9, x11, H⟩
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog32lt : Real.log (3 / 2 : ℝ) < 1 / 2 := by
    have h := Real.log_lt_sub_one_of_pos (x := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
    linarith
  set C : ℝ := (Real.exp Real.eulerMascheroniConstant * Real.log (3 / 2) / 3) ^ 2 / 16
  have hC : 0 < C := by positivity
  set u0 : ℝ := 6 * x9 / (C * x10 ^ 3)
  have hu0 : 0 < u0 := by positivity
  set X : ℕ := max (max x11 2) ⌈Real.exp (u0 + 1)⌉₊
  have hX11 : x11 ≤ X := le_trans (le_max_left _ 2) (le_max_left _ _)
  have hX2 : 2 ≤ X := le_trans (le_max_right x11 2) (le_max_left _ _)
  have hXceil : ⌈Real.exp (u0 + 1)⌉₊ ≤ X := le_max_right _ _
  have hXexp : Real.exp (u0 + 1) ≤ (↑X : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hXceil)
  have hlogX : u0 + 1 ≤ Real.log (↑X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hXexp
    rwa [Real.log_exp] at h
  have hu : 0 < Real.log (↑X : ℝ) := by linarith
  set ε : ℝ := Real.log (3 / 2) / (8 * Real.log (↑X : ℝ))
  have hε : 0 < ε := by positivity
  have h8log : 1 ≤ 8 * Real.log (↑X : ℝ) := by linarith
  have hεle : ε ≤ 1 / 16 := by
    calc ε = Real.log (3 / 2) / (8 * Real.log (↑X : ℝ)) := rfl
      _ ≤ (1 / 2) / (8 * Real.log (↑X : ℝ)) :=
          div_le_div_of_nonneg_right hlog32lt.le (by positivity)
      _ ≤ (1 / 2) / 8 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 1 / 16 := by norm_num

  let x12 : ℝ := 1 / 2 - ε
  let x13 : ℝ := 1 / 2
  let x14 : ℝ := 1 / 2 - ε
  let x15 : ℝ := 1 / 2
  have hA1 : (1 / 3 : ℝ) ≤ x12 := by dsimp only [x12]; linarith
  have hA2 : x12 < x13 := by dsimp only [x12, x13]; linarith
  have hA3 : x13 ≤ (1 / 2 : ℝ) := le_rfl
  have hA4 : (1 / 3 : ℝ) ≤ x14 := hA1
  have hA5 : x14 < x15 := hA2
  have hA6 : x15 ≤ (1 / 2 : ℝ) := le_rfl
  let cntX : ℕ → ℕ := cnt x12 x13 x14 x15
  let c : ℝ := (Real.exp Real.eulerMascheroniConstant / (3 : ℝ)) ^ (2 : ℕ) *
    x8 x12 x13 * x8 x14 x15
  have hbound : (∑ n ∈ x6 X, |(↑(cntX n) : ℝ) / x3 n (x5 n) - c|) ≤
      x9 * (↑X : ℝ) ^ (-x10) * (↑(x6 X).card : ℝ) :=
    H x12 x13 x14 x15 hA1 hA2 hA3 hA4 hA5 hA6 X hX11

  have hcnt : ∀ n ∈ x6 X, cntX n = 0 := by
    intro n hn
    have hnIcc : n ∈ Finset.Icc X (2 * X) := (Finset.mem_filter.mp hn).1
    have hnlo : X ≤ n := (Finset.mem_Icc.mp hnIcc).1
    have hnhi : n ≤ 2 * X := (Finset.mem_Icc.mp hnIcc).2
    have hnpos : 0 < n := by omega
    have hnX2 : (↑n : ℝ) ≤ (↑X : ℝ) ^ 2 := by
      have hX2r : (2 : ℝ) ≤ (↑X : ℝ) := by exact_mod_cast hX2
      calc (↑n : ℝ) ≤ ↑(2 * X : ℕ) := by exact_mod_cast hnhi
        _ = 2 * (↑X : ℝ) := by push_cast; ring
        _ ≤ (↑X : ℝ) ^ 2 := by nlinarith
    have hlogn : Real.log (↑n : ℝ) ≤ 2 * Real.log (↑X : ℝ) := by
      have hnposR : (0 : ℝ) < (↑n : ℝ) := by exact_mod_cast hnpos
      have h := Real.log_le_log hnposR hnX2
      rwa [Real.log_pow] at h
    have h8 : ε * (8 * Real.log (↑X : ℝ)) = Real.log (3 / 2) := by
      dsimp [ε]; field_simp
    have hlog : 2 * ε * Real.log (↑n : ℝ) ≤ Real.log (3 / 2) := by
      have h4 : 2 * ε * Real.log (↑n : ℝ) ≤ 4 * (ε * (8 * Real.log (↑X : ℝ))) / 8 := by
        have h := mul_le_mul_of_nonneg_left hlogn (by linarith : 0 ≤ 2 * ε)
        linarith
      linarith
    dsimp [cntX, cnt]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha ⟨_, h7a, _⟩
    obtain ⟨hlen, hbig, _⟩ := h7a
    have hrange : a ≤ 2 * n / 3 := by
      have h : a ∈ Finset.Icc ((n + 2) / 3) (2 * n / 3) := ha
      exact (Finset.mem_Icc.mp h).2
    exact no_semiprime hnpos hε hlen hbig hrange hlog

  have hL : 2 * ε ≤ x8 x12 x13 := by
    have hpos : 0 < (1 / 2 : ℝ) - ε := by linarith
    have hrw : x8 x12 x13 = Real.log ((1 / 2 + ε) / (1 / 2 - ε)) := by
      simp only [x8, x12, x13]
      congr 1
      have hne : (1 / 2 : ℝ) - ε ≠ 0 := ne_of_gt hpos
      field_simp
      ring
    rw [hrw]
    have hratio : 1 + 4 * ε ≤ (1 / 2 + ε) / (1 / 2 - ε) := by
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg ε]
    have h1 : Real.log (1 + 4 * ε) ≤ Real.log ((1 / 2 + ε) / (1 / 2 - ε)) :=
      Real.log_le_log (by linarith) hratio
    have h2 : 2 * ε ≤ Real.log (1 + 4 * ε) := by
      have hpos2 : 0 < (1 + 4 * ε)⁻¹ := by positivity
      have h3 := Real.log_le_sub_one_of_pos (x := (1 + 4 * ε)⁻¹) hpos2
      rw [Real.log_inv] at h3
      have h4 : (1 + 4 * ε)⁻¹ ≤ 1 - 2 * ε := by
        rw [← one_div, div_le_iff₀ (by linarith)]
        have : 0 ≤ 1 - 4 * ε := by linarith
        nlinarith [hε, this]
      linarith
    linarith
  have hL2 : 2 * ε ≤ x8 x14 x15 := hL
  have hc : 0 < c := by
    have h1 : 0 < x8 x12 x13 := by linarith
    have h2 : 0 < x8 x14 x15 := by linarith
    dsimp [c]
    positivity
  have hcbound : C / (Real.log (↑X : ℝ)) ^ 2 ≤ c := by
    have hident : 4 * (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * ε ^ 2 =
        C / (Real.log (↑X : ℝ)) ^ 2 := by
      dsimp [ε, C]
      have hne : Real.log (↑X : ℝ) ≠ 0 := ne_of_gt hu
      field_simp
      ring
    have h1 : 4 * (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * ε ^ 2 ≤ c := by
      calc 4 * (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * ε ^ 2
          = (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 * ((2 * ε) * (2 * ε)) := by ring
        _ ≤ (Real.exp Real.eulerMascheroniConstant / 3) ^ 2 *
              (x8 x12 x13 * x8 x14 x15) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hL hL2 (by linarith) (by linarith)) (by positivity)
        _ = c := by dsimp [c]; ring
    linarith
  have hkey : x9 * (↑X : ℝ) ^ (-x10) < C / (Real.log (↑X : ℝ)) ^ 2 := by
    set u : ℝ := Real.log (↑X : ℝ)
    have hXpos : (0 : ℝ) < (↑X : ℝ) := by positivity
    have hx10u : 0 ≤ x10 * u := by positivity
    have hexp : (x10 * u) ^ 3 / 6 ≤ Real.exp (x10 * u) := by
      have h := Real.pow_div_factorial_le_exp (x10 * u) hx10u 3
      norm_num [Nat.factorial] at h
      linarith
    have hgt : x9 < C * x10 ^ 3 * u / 6 := by
      have hdiv : 6 * x9 / (C * x10 ^ 3) < u := by linarith
      rw [div_lt_iff₀ (by positivity)] at hdiv
      nlinarith
    have hpos : 0 < Real.exp (x10 * u) := Real.exp_pos _
    have hmain : x9 < C / u ^ 2 * Real.exp (x10 * u) := by
      calc x9 < C * x10 ^ 3 * u / 6 := hgt
        _ = C / u ^ 2 * ((x10 * u) ^ 3 / 6) := by field_simp
        _ ≤ C / u ^ 2 * Real.exp (x10 * u) := by gcongr
    have hrw : (↑X : ℝ) ^ (-x10) = Real.exp (-(x10 * u)) := by
      rw [Real.rpow_def_of_pos hXpos]
      congr 1
      ring
    rw [hrw, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
    exact hmain
  have hcgt : x9 * (↑X : ℝ) ^ (-x10) < c := lt_of_lt_of_le hkey hcbound

  have hsum : (∑ n ∈ x6 X, |(↑(cntX n) : ℝ) / x3 n (x5 n) - c|) =
      c * (↑(x6 X).card : ℝ) := by
    have hterm : ∀ n ∈ x6 X, |(↑(cntX n) : ℝ) / x3 n (x5 n) - c| = c := by
      intro n hn
      rw [hcnt n hn]
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, abs_of_pos hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : 0 < (x6 X).card := by
    rw [Finset.card_pos]
    refine ⟨2 * X, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
    exact ⟨X, by ring⟩
  have hcardR : (0 : ℝ) < (↑(x6 X).card : ℝ) := by exact_mod_cast hcard
  have hbound' : c * (↑(x6 X).card : ℝ) ≤
      x9 * (↑X : ℝ) ^ (-x10) * (↑(x6 X).card : ℝ) := by
    rw [← hsum]; exact hbound
  have hlt : x9 * (↑X : ℝ) ^ (-x10) * (↑(x6 X).card : ℝ) < c * (↑(x6 X).card : ℝ) :=
    mul_lt_mul_of_pos_right hcgt hcardR
  linarith

theorem auto_verbatim :
    ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => Finset.filter Even (Finset.Icc x6 ((2 : ℕ) * x6)); let x7 : ℕ → ℕ → ℝ → ℝ → Prop := fun (x7 x8 : ℕ) (x9 x10 : ℝ) => x8.primeFactorsList.length = (2 : ℕ) ∧ (↑x7 : ℝ) ^ x9 < (↑x8.minFac : ℝ) ∧ (↑x8.minFac : ℝ) ≤ (↑x7 : ℝ) ^ x10; have x8 : ℝ → ℝ → ℝ := fun (x8 x9 : ℝ) => Real.log (x9 * ((1 : ℝ) - x8) / (x8 * ((1 : ℝ) - x9))); ∃ (x9 : ℝ) (x10 : ℝ),   (0 : ℝ) < x10 ∧     (0 : ℝ) < x9 ∧       ∃ (x11 : ℕ),         ∀ (x12 x13 x14 x15 : ℝ),           (1 / 3 : ℝ) ≤ x12 →             x12 < x13 →               x13 ≤ (1 / 2 : ℝ) →                 (1 / 3 : ℝ) ≤ x14 →                   x14 < x15 →                     x15 ≤ (1 / 2 : ℝ) →                       ∀ (x22 : ℕ),                         x11 ≤ x22 →                           have x24 : ℕ → ℕ := fun (x24 : ℕ) => {x25 ∈ x1 x24 | x25.Coprime x24 ∧ x7 x24 x25 x12 x13 ∧ x7 x24 (x24 - x25) x14 x15}.card;                           have x25 : ℝ := (Real.exp Real.eulerMascheroniConstant / (3 : ℝ)) ^ (2 : ℕ) * x8 x12 x13 * x8 x14 x15;                           ∑ x26 ∈ x6 x22, |(↑(x24 x26) : ℝ) / x3 x26 (x5 x26) - x25| ≤ x9 * (↑x22 : ℝ) ^ (-x10) * (↑(x6 x22).card : ℝ)) := by
  exact statement_false

end Refutation

open Refutation in
theorem Conjectures.Cuts.Refute8bc5ee0fa8b261a311a76918 : ¬ (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → Finset ℕ := fun (x6 : ℕ) => Finset.filter Even (Finset.Icc x6 ((2 : ℕ) * x6)); let x7 : ℕ → ℕ → ℝ → ℝ → Prop := fun (x7 x8 : ℕ) (x9 x10 : ℝ) => x8.primeFactorsList.length = (2 : ℕ) ∧ (↑x7 : ℝ) ^ x9 < (↑x8.minFac : ℝ) ∧ (↑x8.minFac : ℝ) ≤ (↑x7 : ℝ) ^ x10; have x8 : ℝ → ℝ → ℝ := fun (x8 x9 : ℝ) => Real.log (x9 * ((1 : ℝ) - x8) / (x8 * ((1 : ℝ) - x9))); ∃ (x9 : ℝ) (x10 : ℝ),   (0 : ℝ) < x10 ∧     (0 : ℝ) < x9 ∧       ∃ (x11 : ℕ),         ∀ (x12 x13 x14 x15 : ℝ),           (1 / 3 : ℝ) ≤ x12 →             x12 < x13 →               x13 ≤ (1 / 2 : ℝ) →                 (1 / 3 : ℝ) ≤ x14 →                   x14 < x15 →                     x15 ≤ (1 / 2 : ℝ) →                       ∀ (x22 : ℕ),                         x11 ≤ x22 →                           have x24 : ℕ → ℕ := fun (x24 : ℕ) => {x25 ∈ x1 x24 | x25.Coprime x24 ∧ x7 x24 x25 x12 x13 ∧ x7 x24 (x24 - x25) x14 x15}.card;                           have x25 : ℝ := (Real.exp Real.eulerMascheroniConstant / (3 : ℝ)) ^ (2 : ℕ) * x8 x12 x13 * x8 x14 x15;                           ∑ x26 ∈ x6 x22, |(↑(x24 x26) : ℝ) / x3 x26 (x5 x26) - x25| ≤ x9 * (↑x22 : ℝ) ^ (-x10) * (↑(x6 x22).card : ℝ)) := by
  first
  | exact Refutation.auto_verbatim
  | exact Refutation.statement_false
  | exact Refutation.no_semiprime
  | exact Refutation.minFac_sq_le_of_semiprime
