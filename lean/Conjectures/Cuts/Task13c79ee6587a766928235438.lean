import Mathlib

open scoped BigOperators
open Finset

namespace Mertens10e9

abbrev SCALE : ℕ := 1000000000000000

-- ============================================================
-- 1. Elementary log / atanh inequalities
-- ============================================================

theorem atanh_series_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    2 * ∑ k ∈ range m, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * ∑ k ∈ range m, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        2 * t ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun x => 2 * ∑ k ∈ range m, x ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - S x
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt f (2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      have h1 : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have h2 : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hq : HasDerivAt (fun y => (1 + y) / (1 - y))
          ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := h1.div h2 h1m.ne'
      have hl := hq.log (div_pos h1p h1m).ne'
      convert hl using 1
      field_simp [h1p.ne', h1m.ne', h1x2]
      ring
    have hS : HasDerivAt S (2 * ∑ k ∈ range m, x ^ (2 * k)) x := by
      have hterm : ∀ k ∈ range m,
          HasDerivAt (fun y : ℝ => y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
            (x ^ (2 * k)) x := by
        intro k _
        have hd := (hasDerivAt_pow (2 * k + 1) x).div_const ((2 * k + 1 : ℕ) : ℝ)
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert hd using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      have hsum : HasDerivAt (fun y : ℝ => ∑ k ∈ range m, y ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))
          (∑ k ∈ range m, x ^ (2 * k)) x := by
        convert HasDerivAt.sum hterm using 1
        ext y; simp [Finset.sum_apply]
      exact hsum.const_mul (2 : ℝ)
    have hgeom : (∑ k ∈ range m, x ^ (2 * k)) * (1 - x ^ 2) = 1 - x ^ (2 * m) := by
      have hpow : ∀ k, x ^ (2 * k) = (x ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hpow]
      exact geom_sum_mul_neg (x ^ 2) m
    have hd := hlog.sub hS
    convert hd using 1
    field_simp [h1x2]
    linarith [hgeom]
  have hf0 : f 0 = 0 := by simp [f, S]
  constructor
  · by_cases hteq : t = 0
    · subst hteq; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hteq)
      have hcont : ContinuousOn f (Set.Icc 0 t) := fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ htpos hcont
        (fun x hx => hf_deriv x ⟨hx.1.le, hx.2.le⟩)
      have hc0 : 0 ≤ c := hc.1.le
      have hc1 : c < 1 := lt_trans hc.2 ht1
      have hden : 0 < 1 - c ^ 2 := by nlinarith
      have hnn : 0 ≤ 2 * c ^ (2 * m) / (1 - c ^ 2) := by positivity
      rw [hf0, sub_zero] at hslope
      have hft : 0 ≤ f t := by
        rcases div_nonneg_iff.mp (hslope ▸ hnn) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp only [f, S] at hft
      linarith
  · by_cases hteq : t = 0
    · subst hteq; simp
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hteq)
      have ht2pos : 0 < 1 - t ^ 2 := by nlinarith
      let g : ℝ → ℝ := fun x =>
        2 * x ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - t ^ 2)) - f x
      have hg0 : g 0 = 0 := by simp [g, hf0]
      have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt g (2 * x ^ (2 * m) / (1 - t ^ 2) - 2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
        intro x hx
        have hp : HasDerivAt (fun y => 2 * y ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - t ^ 2)))
            (2 * x ^ (2 * m) / (1 - t ^ 2)) x := by
          have hd := ((hasDerivAt_pow (2 * m + 1) x).const_mul (2 : ℝ)).div_const
            (((2 * m + 1 : ℕ) : ℝ) * (1 - t ^ 2))
          have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          convert hd using 1
          simp only [Nat.add_sub_cancel]
          field_simp [hne, ht2pos.ne']
        exact hp.sub (hf_deriv x hx)
      have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ htpos hcont
        (fun x hx => hg_deriv x ⟨hx.1.le, hx.2.le⟩)
      have hc0 : 0 ≤ c := hc.1.le
      have hc1 : c < 1 := lt_trans hc.2 ht1
      have hc2pos : 0 < 1 - c ^ 2 := by nlinarith
      have hle : 1 - t ^ 2 ≤ 1 - c ^ 2 := by nlinarith [hc.2]
      have hnn : 0 ≤ 2 * c ^ (2 * m) / (1 - t ^ 2) - 2 * c ^ (2 * m) / (1 - c ^ 2) := by
        have h1 : 2 * c ^ (2 * m) / (1 - c ^ 2) ≤ 2 * c ^ (2 * m) / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) ht2pos hle
        linarith
      rw [hg0, sub_zero] at hslope
      have hgt : 0 ≤ g t := by
        rcases div_nonneg_iff.mp (hslope ▸ hnn) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp only [g, f, S] at hgt
      linarith

theorem log_step_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2 * (b - a) / (a + b) ≤ Real.log b - Real.log a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let t := (b - a) / (a + b)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h := (atanh_series_bounds ht0 ht1 1).1
  simp only [range_one, sum_singleton, mul_zero, zero_add, pow_one, Nat.cast_one, div_one] at h
  have hab_ne : a + b ≠ 0 := by linarith
  have h1mt : 1 - t = 2 * a / (a + b) := by
    dsimp only [t]; field_simp [hab_ne]; ring
  have h1pt : 1 + t = 2 * b / (a + b) := by
    dsimp only [t]; field_simp [hab_ne]; ring
  have hratio : (1 + t) / (1 - t) = b / a := by
    rw [h1pt, h1mt]
    field_simp [ha.ne', hab_ne]
  rw [hratio, Real.log_div hb.ne' ha.ne'] at h
  convert h using 1
  dsimp only [t]
  ring

theorem log_step_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log b - Real.log a ≤ (b - a) * (a + b) / (2 * a * b) := by
  have hb := lt_of_lt_of_le ha hab
  have hratio : 1 ≤ b / a := (one_le_div ha).mpr hab
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hratio)
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos hb ha), Real.log_div hb.ne' ha.ne'] at h
  apply h.trans_eq
  field_simp [ha.ne', hb.ne']
  ring

-- ============================================================
-- 2. Exact rational log calculator via atanh_series_bounds
-- ============================================================

def atanhLoop (p q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, lo, hi => (lo, hi)
  | fuel + 1, k, pp, qq, lo, hi =>
    let num := 2 * SCALE * pp
    let den := (2 * k + 1) * qq
    let nlo := lo + num / den
    let nhi := hi + (num + den - 1) / den
    atanhLoop p q fuel (k + 1) (pp * p * p) (qq * q * q) nlo nhi

def logRatBounds (num den m : ℕ) : ℕ × ℕ :=
  let p := num - den
  let q := num + den
  let res := atanhLoop p q m 0 p q 0 0
  let rnum := 2 * SCALE * p ^ (2 * m + 1)
  let rden := (2 * m + 1) * q ^ (2 * m - 1) * (q * q - p * p)
  (res.1, res.2 + (rnum + rden - 1) / rden)

theorem div_floor_le (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

theorem le_div_ceil (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h : a ≤ (a + b - 1) / b * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [Nat.mul_comm] at h1
    omega
  exact_mod_cast h

private theorem atanhLoop_spec (p q : ℕ) (hq : 0 < q) (fuel k lo hi : ℕ) :
    let res := atanhLoop p q fuel k (p ^ (2 * k + 1)) (q ^ (2 * k + 1)) lo hi
    (res.1 : ℝ) ≤ (lo : ℝ) +
      (SCALE : ℝ) * (2 * ∑ j ∈ range fuel, ((p : ℝ) / (q : ℝ)) ^ (2 * (k + j) + 1) / ((2 * (k + j) + 1 : ℕ) : ℝ)) ∧
    (hi : ℝ) +
      (SCALE : ℝ) * (2 * ∑ j ∈ range fuel, ((p : ℝ) / (q : ℝ)) ^ (2 * (k + j) + 1) / ((2 * (k + j) + 1 : ℕ) : ℝ)) ≤
      (res.2 : ℝ) := by
  induction fuel generalizing k lo hi with
  | zero => simp [atanhLoop]
  | succ fuel ih =>
    dsimp only [atanhLoop]
    have hpp : p ^ (2 * k + 1) * p * p = p ^ (2 * (k + 1) + 1) := by ring
    have hqq : q ^ (2 * k + 1) * q * q = q ^ (2 * (k + 1) + 1) := by ring
    rw [hpp, hqq]
    have hrec := ih (k + 1)
      (lo + 2 * SCALE * p ^ (2 * k + 1) / ((2 * k + 1) * q ^ (2 * k + 1)))
      (hi + (2 * SCALE * p ^ (2 * k + 1) + (2 * k + 1) * q ^ (2 * k + 1) - 1) / ((2 * k + 1) * q ^ (2 * k + 1)))
    dsimp only at hrec
    have hden_pos : 0 < (2 * k + 1) * q ^ (2 * k + 1) := by positivity
    have hterm_eq :
        ((2 * SCALE * p ^ (2 * k + 1) : ℕ) : ℝ) / (((2 * k + 1) * q ^ (2 * k + 1) : ℕ) : ℝ) =
        (SCALE : ℝ) * (2 * (((p : ℝ) / (q : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ))) := by
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hkne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      push_cast
      field_simp [hqne, hkne]
    have hsum_split :
        ∑ j ∈ range (fuel + 1), ((p : ℝ) / (q : ℝ)) ^ (2 * (k + j) + 1) / ((2 * (k + j) + 1 : ℕ) : ℝ) =
        ((p : ℝ) / (q : ℝ)) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) +
        ∑ j ∈ range fuel, ((p : ℝ) / (q : ℝ)) ^ (2 * (k + 1 + j) + 1) / ((2 * (k + 1 + j) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have heq : k + (j + 1) = k + 1 + j := by omega
      rw [heq]
    have hlo_step := div_floor_le (2 * SCALE * p ^ (2 * k + 1)) ((2 * k + 1) * q ^ (2 * k + 1)) hden_pos
    have hhi_step := le_div_ceil (2 * SCALE * p ^ (2 * k + 1)) ((2 * k + 1) * q ^ (2 * k + 1)) hden_pos
    rw [hterm_eq] at hlo_step hhi_step
    constructor
    · apply hrec.1.trans
      rw [Nat.cast_add, hsum_split]
      linarith
    · refine le_trans ?_ hrec.2
      rw [Nat.cast_add, hsum_split]
      linarith

theorem logRatBounds_spec {num den m : ℕ} (hden : 0 < den) (hgt : den < num) (hm : 1 ≤ m) :
    let b := logRatBounds num den m
    (b.1 : ℝ) / (SCALE : ℝ) ≤ Real.log ((num : ℝ) / (den : ℝ)) ∧
    Real.log ((num : ℝ) / (den : ℝ)) ≤ (b.2 : ℝ) / (SCALE : ℝ) := by
  dsimp only [logRatBounds]
  set p := num - den
  set q := num + den
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have hpq : p < q := by omega
  let t : ℝ := (p : ℝ) / (q : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one (by exact_mod_cast hq)).mpr (by exact_mod_cast hpq)
  have hdne : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hsub : (p : ℝ) = (num : ℝ) - (den : ℝ) := Nat.cast_sub hgt.le
  have hadd : (q : ℝ) = (num : ℝ) + (den : ℝ) := Nat.cast_add num den
  have h1pt : 1 + t = 2 * (num : ℝ) / (q : ℝ) := by
    dsimp only [t]; field_simp [hqne]; linarith [hsub, hadd]
  have h1mt : 1 - t = 2 * (den : ℝ) / (q : ℝ) := by
    dsimp only [t]; field_simp [hqne]; linarith [hsub, hadd]
  have hratio : (1 + t) / (1 - t) = (num : ℝ) / (den : ℝ) := by
    rw [h1pt, h1mt]; field_simp [hdne, hqne]
  have hat := atanh_series_bounds ht0 ht1 m
  rw [hratio] at hat
  have hloop := atanhLoop_spec p q hq m 0 0 0
  simp only [Nat.mul_zero, pow_one, Nat.cast_zero, zero_add] at hloop
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  constructor
  · rw [div_le_iff₀ hSpos]
    have hmul : Real.log ((num : ℝ) / (den : ℝ)) * (SCALE : ℝ) =
        (SCALE : ℝ) * Real.log ((num : ℝ) / (den : ℝ)) := mul_comm _ _
    linarith [hloop.1, hat.1]
  · rw [le_div_iff₀ hSpos]
    have hqq : p * p < q * q := Nat.mul_lt_mul'' hpq hpq
    have hrden_pos : 0 < (2 * m + 1) * q ^ (2 * m - 1) * (q * q - p * p) := by
      have h1 : 0 < q * q - p * p := by omega
      positivity
    have hrem_ceil := le_div_ceil (2 * SCALE * p ^ (2 * m + 1))
      ((2 * m + 1) * q ^ (2 * m - 1) * (q * q - p * p)) hrden_pos
    have hrem_eq :
        ((2 * SCALE * p ^ (2 * m + 1) : ℕ) : ℝ) /
          (((2 * m + 1) * q ^ (2 * m - 1) * (q * q - p * p) : ℕ) : ℝ) =
        (SCALE : ℝ) * (2 * t ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - t ^ 2))) := by
      dsimp only [t]
      have hsubsq : ((q * q - p * p : ℕ) : ℝ) = (q : ℝ) ^ 2 - (p : ℝ) ^ 2 := by
        rw [Nat.cast_sub hqq.le]; push_cast; ring
      have hden_cast : (((2 * m + 1) * q ^ (2 * m - 1) * (q * q - p * p) : ℕ) : ℝ) =
          ((2 * m + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 * m - 1) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, hsubsq, Nat.cast_pow]
      have hnum_cast : ((2 * SCALE * p ^ (2 * m + 1) : ℕ) : ℝ) =
          2 * (SCALE : ℝ) * (p : ℝ) ^ (2 * m + 1) := by push_cast; ring
      rw [hden_cast, hnum_cast, div_pow]
      have h1mt2 : 1 - ((p : ℝ) / (q : ℝ)) ^ 2 = ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
        field_simp [hqne]
      have hqm : (q : ℝ) ^ (2 * m + 1) = (q : ℝ) ^ (2 * m - 1) * (q : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hq2p2 : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 ≠ 0 := by
        have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
        nlinarith [show (0 : ℝ) < (p : ℝ) by exact_mod_cast hp]
      rw [h1mt2, hqm]
      field_simp [hqne, hq2p2, (by positivity : ((2 * m + 1 : ℕ) : ℝ) ≠ 0)]
    rw [hrem_eq] at hrem_ceil
    rw [Nat.cast_add]
    have hmul : Real.log ((num : ℝ) / (den : ℝ)) * (SCALE : ℝ) =
        (SCALE : ℝ) * Real.log ((num : ℝ) / (den : ℝ)) := mul_comm _ _
    linarith [hloop.2, hat.2, hrem_ceil]

-- ============================================================
-- 3. Euler-Mascheroni constant certification (n = 200)
-- ============================================================

theorem euler_maclaurin_step (k : ℕ) (hk : 2 ≤ k) :
    let g := fun n : ℕ => (harmonic n : ℝ) - Real.log (n : ℝ) - 1 / (2 * (n : ℝ)) + 1 / (12 * (n : ℝ) ^ 2)
    0 ≤ g k - g (k + 1) ∧ g k - g (k + 1) ≤ 1 / (4 * (k : ℝ) ^ 4) - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 4) := by
  intro g
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  let t : ℝ := 1 / (2 * (k : ℝ) + 1)
  have ht0 : 0 < t := by positivity
  have ht13 : t ≤ 1 / 3 := by
    dsimp only [t]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have ht1 : t < 1 := lt_of_le_of_lt ht13 (by norm_num)
  let h : ℝ → ℝ := fun x =>
    Real.log ((1 + x) / (1 - x)) - 2 * x / (1 - x ^ 2) + 4 * x ^ 3 / (3 * (1 - x ^ 2) ^ 2)
  have hdiff_eq : g k - g (k + 1) = h t := by
    dsimp only [g, h]
    rw [harmonic_succ]
    push_cast
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
    have hk1ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hlog : Real.log (((k : ℝ) + 1) / (k : ℝ)) = Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) :=
      Real.log_div (by linarith) hkpos.ne'
    have h1pt : 1 + t = (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1) := by
      dsimp only [t]; field_simp [h2k1]; ring
    have h1mt : 1 - t = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
      dsimp only [t]; field_simp [h2k1]; ring
    have hrat : (1 + t) / (1 - t) = ((k : ℝ) + 1) / (k : ℝ) := by
      rw [h1pt, h1mt]; field_simp [hkpos.ne', h2k1]
    have h1mt2 : 1 - t ^ 2 = 4 * (k : ℝ) * ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) ^ 2 := by
      dsimp only [t]; field_simp [h2k1]; ring
    have hterm2 : 2 * t / (1 - t ^ 2) = (2 * (k : ℝ) + 1) / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
      rw [h1mt2]; dsimp only [t]; field_simp [hkpos.ne', hk1ne, h2k1]; ring
    have hterm3 : 4 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) =
        (2 * (k : ℝ) + 1) / (12 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
      rw [h1mt2]; dsimp only [t]; field_simp [hkpos.ne', hk1ne, h2k1]; ring
    rw [hrat, hlog, hterm2, hterm3]
    field_simp [hkpos.ne', hk1ne]
    ring
  have hh0 : h 0 = 0 := by simp [h]
  have hh_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (16 * x ^ 4 / (3 * (1 - x ^ 2) ^ 3)) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx1]
    have hd1 : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
      have ha : HasDerivAt (fun y => 1 + y) 1 x := (hasDerivAt_id x).const_add 1
      have hb : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hq : HasDerivAt (fun y => (1 + y) / (1 - y))
          ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := ha.div hb h1m.ne'
      convert hq.log (div_pos h1p h1m).ne' using 1
      field_simp [h1p.ne', h1m.ne', h1x2]; ring
    have hd_den : HasDerivAt (fun y => 1 - y ^ 2) (-2 * x) x := by
      have := (hasDerivAt_pow 2 x).const_sub 1
      convert this using 1; ring
    have hd2 : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
        (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
      have hn : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      convert hn.div hd_den h1x2 using 1
      field_simp [h1x2]; ring
    have hd3 : HasDerivAt (fun y => 4 * y ^ 3 / (3 * (1 - y ^ 2) ^ 2))
        (4 * x ^ 2 * (3 + x ^ 2) / (3 * (1 - x ^ 2) ^ 3)) x := by
      have hn : HasDerivAt (fun y => 4 * y ^ 3) (12 * x ^ 2) x := by
        convert (hasDerivAt_pow 3 x).const_mul (4 : ℝ) using 1; ring
      have hden2 : HasDerivAt (fun y => 3 * (1 - y ^ 2) ^ 2) (-12 * x * (1 - x ^ 2)) x := by
        have hsq := hd_den.pow 2
        convert hsq.const_mul (3 : ℝ) using 1; ring
      have hne3 : 3 * (1 - x ^ 2) ^ 2 ≠ 0 := by positivity
      convert hn.div hden2 hne3 using 1
      field_simp [h1x2]; ring
    convert (hd1.sub hd2).add hd3 using 1
    field_simp [h1x2]; ring
  rw [hdiff_eq]
  have hcont : ContinuousOn h (Set.Icc 0 t) := fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h _ ht0 hcont
    (fun x hx => hh_deriv x ⟨hx.1.le, hx.2.le⟩)
  rw [hh0, sub_zero] at hslope
  have hc0 : 0 ≤ c := hc.1.le
  have hct : c ≤ t := hc.2.le
  have hc13 : c ≤ 1 / 3 := le_trans hct ht13
  have hc2 : 8 / 9 ≤ 1 - c ^ 2 := by nlinarith
  have hc2pos : 0 < 1 - c ^ 2 := by linarith
  have hht_eq : h t = t * (16 * c ^ 4 / (3 * (1 - c ^ 2) ^ 3)) := by
    field_simp [ht0.ne'] at hslope ⊢
    linarith
  constructor
  · rw [hht_eq]; positivity
  · have hcube : (8 / 9 : ℝ) ^ 3 ≤ (1 - c ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hc2 3
    have hc4 : c ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hc0 hct 4
    have hstep1 : h t ≤ 8 * t ^ 5 := by
      rw [hht_eq]
      have hnum : 16 * c ^ 4 ≤ 16 * t ^ 4 := by linarith
      have hdiv : 16 * c ^ 4 / (3 * (1 - c ^ 2) ^ 3) ≤ 16 * t ^ 4 / (3 * (8 / 9 : ℝ) ^ 3) :=
        div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
      have hcoeff : 16 * t ^ 4 / (3 * (8 / 9 : ℝ) ^ 3) ≤ 8 * t ^ 4 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 * (8 / 9 : ℝ) ^ 3)]
        have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0.le 4
        linarith
      have hmid : 16 * c ^ 4 / (3 * (1 - c ^ 2) ^ 3) ≤ 8 * t ^ 4 := le_trans hdiv hcoeff
      calc t * (16 * c ^ 4 / (3 * (1 - c ^ 2) ^ 3)) ≤ t * (8 * t ^ 4) :=
            mul_le_mul_of_nonneg_left hmid ht0.le
        _ = 8 * t ^ 5 := by ring
    have hstep2 : 8 * t ^ 5 ≤ 1 / (4 * (k : ℝ) ^ 5) := by
      dsimp only [t]
      have hpow : (2 * (k : ℝ)) ^ 5 ≤ (2 * (k : ℝ) + 1) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 5
      rw [div_pow, one_pow]
      have hden1 : 0 < (2 * (k : ℝ) + 1) ^ 5 := by positivity
      have hden2 : 0 < 4 * (k : ℝ) ^ 5 := by positivity
      rw [mul_div_assoc', mul_one, div_le_div_iff₀ hden1 hden2]
      calc 8 * (4 * (k : ℝ) ^ 5) = (2 * (k : ℝ)) ^ 5 := by ring
        _ ≤ (2 * (k : ℝ) + 1) ^ 5 := hpow
        _ = 1 * (2 * (k : ℝ) + 1) ^ 5 := by ring
    have hstep3 : 1 / (4 * (k : ℝ) ^ 5) ≤ 1 / (4 * (k : ℝ) ^ 4) - 1 / (4 * ((k + 1 : ℕ) : ℝ) ^ 4) := by
      push_cast
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : 0 ≤ 3 * (k : ℝ) ^ 4 + 2 * (k : ℝ) ^ 3 - 2 * (k : ℝ) ^ 2 - 3 * (k : ℝ) - 1 := by
        nlinarith [sq_nonneg ((k : ℝ) - 2)]
      have hcore : ((k : ℝ) + 1) ^ 4 ≤ (k : ℝ) * (((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4) := by linarith
      have hscale : 16 * (k : ℝ) ^ 4 * ((k : ℝ) + 1) ^ 4 ≤
          16 * (k : ℝ) ^ 4 * ((k : ℝ) * (((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4)) :=
        mul_le_mul_of_nonneg_left hcore (by positivity)
      linarith
    linarith

theorem euler_maclaurin_bounds (n : ℕ) (hn : 2 ≤ n) :
    let g := fun m : ℕ => (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ)) + 1 / (12 * (m : ℝ) ^ 2)
    g n - 1 / (4 * (n : ℝ) ^ 4) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ g n := by
  intro g
  have htel : ∀ d : ℕ,
      0 ≤ g n - g (n + d) ∧ g n - g (n + d) ≤ 1 / (4 * (n : ℝ) ^ 4) - 1 / (4 * ((n + d : ℕ) : ℝ) ^ 4) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hs := euler_maclaurin_step (n + d) (by omega)
      dsimp only at hs
      have hsplit : g n - g (n + (d + 1)) = (g n - g (n + d)) + (g (n + d) - g (n + d + 1)) := by
        rw [Nat.add_assoc]; ring
      rw [hsplit]
      constructor
      · linarith [ih.1, hs.1]
      · have hcast : ((n + (d + 1) : ℕ) : ℝ) = ((n + d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith [ih.2, hs.2]
  have htend : Filter.Tendsto (fun d : ℕ => g (n + d)) Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h1 : Filter.Tendsto (fun m : ℕ => (harmonic m : ℝ) - Real.log (m : ℝ))
        Filter.atTop (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
    have h2 : Filter.Tendsto (fun m : ℕ => 1 / (2 * (m : ℝ))) Filter.atTop (nhds 0) := by
      have : Filter.Tendsto (fun m : ℕ => (2 : ℝ) * (m : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop this
    have h3 : Filter.Tendsto (fun m : ℕ => 1 / (12 * (m : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) hsq)
    have hall : Filter.Tendsto g Filter.atTop (nhds Real.eulerMascheroniConstant) := by
      have := (h1.sub h2).add h3
      simpa only [g, sub_zero, add_zero] using this
    have hshift : Filter.Tendsto (fun d : ℕ => n + d) Filter.atTop Filter.atTop := by
      simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat n
    exact hall.comp hshift
  constructor
  · have hle : ∀ d : ℕ, g n - 1 / (4 * (n : ℝ) ^ 4) ≤ g (n + d) := by
      intro d
      have hpos : (0 : ℝ) ≤ 1 / (4 * ((n + d : ℕ) : ℝ) ^ 4) := by positivity
      linarith [(htel d).2]
    exact ge_of_tendsto' htend hle
  · have hge : ∀ d : ℕ, g (n + d) ≤ g n := fun d => by linarith [(htel d).1]
    exact le_of_tendsto' htend hge

-- ============================================================
-- 4. Odd-only GMP Periodic Bitmask Sieve (exact biconditional!)
-- ============================================================

def prepMask (w d : ℕ) : ℕ :=
  ((1 <<< (d * (2 + w / d))) - 1) / ((1 <<< d) - 1) * ((1 <<< d) - 2)

private def repDigits (d n : ℕ) : ℕ :=
  (∑ k ∈ range n, (2 ^ d : ℕ) ^ k) * (2 ^ d - 2)

private theorem shiftLeft_one_eq (i : ℕ) : (1 <<< i : ℕ) = 2 ^ i := by
  simp [Nat.shiftLeft_eq]

private theorem prepMask_eq (w d : ℕ) (hd : 2 ≤ d) :
    prepMask w d = repDigits d (2 + w / d) := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  simp only [prepMask, shiftLeft_one_eq, pow_mul, repDigits]
  rw [← geom_sum_mul_of_one_le hb.le, Nat.mul_div_cancel _ (by omega)]

private theorem repDigits_succ (d n : ℕ) :
    repDigits d (n + 1) = 2 ^ d * repDigits d n + (2 ^ d - 2) := by
  simp only [repDigits, geom_sum_succ]
  ring

private theorem repDigits_testBit (d n j : ℕ) (hd : 2 ≤ d) (hj : j < d * n) :
    (repDigits d n).testBit j = decide (¬ d ∣ j) := by
  have hb : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    rw [repDigits_succ, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hlt
    · by_cases hj0 : j = 0
      · subst hj0
        have hsub : 2 ^ d - 2 = 2 * (2 ^ (d - 1) - 1) := by
          have : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
          omega
        simp [hsub]
      · have hndvd : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt (by omega) hlt
        have hbit1 : (1 : ℕ).testBit j = false :=
          Nat.testBit_lt_two_pow (one_lt_pow₀ (by decide) hj0)
        rw [show (2 : ℕ) = 1 + 1 by decide, Nat.testBit_two_pow_sub_succ hb, hbit1]
        simp [hlt, hndvd]
    · have hdle : d ≤ j := by omega
      have hrec := ih (j - d) (by rw [Nat.mul_succ] at hj; omega)
      rw [hrec]
      congr 1
      exact propext ⟨fun h hm => h (Nat.dvd_sub hm (dvd_refl d)),
        fun h hm => h (Nat.sub_add_cancel hdle ▸ dvd_add hm (dvd_refl d))⟩

theorem prepMask_shift_testBit (w d off i : ℕ) (hd : 2 ≤ d) (hoff : off < d) (hi : i < w) :
    ((prepMask w d) >>> off).testBit i = decide (¬ d ∣ (off + i)) := by
  rw [Nat.testBit_shiftRight, prepMask_eq w d hd]
  apply repDigits_testBit d _ _ hd
  have h1 := Nat.div_add_mod w d
  have h2 := Nat.mod_lt w (by omega : 0 < d)
  rw [Nat.mul_add, Nat.mul_two]
  omega

theorem odd_dvd_iff (d startIdx i : ℕ) (hodd : Odd d) :
    d ∣ (HMod.hMod (startIdx + (d + 1) / 2) d + i) ↔ d ∣ (2 * (startIdx + i) + 1) := by
  obtain ⟨k, rfl⟩ := hodd
  have hhalf : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hhalf]
  have hcop : Nat.Coprime 2 (2 * k + 1) := by
    rw [Nat.coprime_two_left]; exact ⟨k, rfl⟩
  have hmod : (2 * k + 1) ∣ (HMod.hMod (startIdx + (k + 1)) (2 * k + 1) + i) ↔
      (2 * k + 1) ∣ (startIdx + (k + 1) + i) := by
    have hdiv : (2 * k + 1) * ((startIdx + (k + 1)) / (2 * k + 1)) +
        HMod.hMod (startIdx + (k + 1)) (2 * k + 1) = startIdx + (k + 1) :=
      Nat.div_add_mod (startIdx + (k + 1)) (2 * k + 1)
    constructor
    · intro h
      have heq : startIdx + (k + 1) + i =
          (2 * k + 1) * ((startIdx + (k + 1)) / (2 * k + 1)) +
          (HMod.hMod (startIdx + (k + 1)) (2 * k + 1) + i) := by omega
      rw [heq]; exact dvd_add (dvd_mul_right _ _) h
    · intro h
      have heq : HMod.hMod (startIdx + (k + 1)) (2 * k + 1) + i =
          (startIdx + (k + 1) + i) - (2 * k + 1) * ((startIdx + (k + 1)) / (2 * k + 1)) := by omega
      rw [heq]; exact Nat.dvd_sub h (dvd_mul_right _ _)
  rw [hmod]
  constructor
  · intro h
    have h2 : (2 * k + 1) ∣ 2 * (startIdx + (k + 1) + i) := dvd_mul_of_dvd_right h 2
    have heq : 2 * (startIdx + i) + 1 = 2 * (startIdx + (k + 1) + i) - (2 * k + 1) := by omega
    rw [heq]; exact Nat.dvd_sub h2 (dvd_refl _)
  · intro h
    have heq : 2 * (startIdx + (k + 1) + i) = (2 * (startIdx + i) + 1) + (2 * k + 1) := by omega
    have h2 : (2 * k + 1) ∣ 2 * (startIdx + (k + 1) + i) := by
      rw [heq]; exact dvd_add h (dvd_refl _)
    exact hcop.symm.dvd_of_dvd_mul_left h2

theorem fold_sieve_testBit (w startIdx i : ℕ) (ds : List ℕ) (hi : i < w)
    (hds : ∀ d ∈ ds, 3 ≤ d ∧ Odd d) :
    ((ds.foldl (fun acc d =>
      acc &&& ((prepMask w d) >>> (HMod.hMod (startIdx + (d + 1) / 2) d))) ((1 <<< w) - 1)).testBit i = true) ↔
    (∀ d ∈ ds, ¬ d ∣ (2 * (startIdx + i) + 1)) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (∀ d ∈ l, 3 ≤ d ∧ Odd d) →
      ((l.foldl (fun a d => a &&& ((prepMask w d) >>> (HMod.hMod (startIdx + (d + 1) / 2) d))) acc).testBit i = true ↔
        acc.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ (2 * (startIdx + i) + 1)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons d tl ih =>
      intro acc hl
      have hd := hl d (by simp)
      have htl : ∀ x ∈ tl, 3 ≤ x ∧ Odd x := fun x hx => hl x (by simp [hx])
      simp only [List.foldl_cons, ih _ htl, Nat.testBit_and, Bool.and_eq_true, List.mem_cons,
        forall_eq_or_imp]
      have hoff : HMod.hMod (startIdx + (d + 1) / 2) d < d := Nat.mod_lt _ (by omega)
      rw [prepMask_shift_testBit w d _ i (by omega) hoff hi, decide_eq_true_eq, odd_dvd_iff d startIdx i hd.2]
      tauto
  have hfull : ((1 <<< w) - 1 : ℕ).testBit i = true := by
    rw [shiftLeft_one_eq]
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  simpa [hfull] using hgen ds ((1 <<< w) - 1) hds

-- ============================================================
-- 4b. Precomputed Half-Masks (wrapped in halfMaskDef so simp never evaluates 1 <<< 2097152!)
-- ============================================================

def halfMaskDef (k : ℕ) : ℕ := (1 <<< k) - 1

private theorem halfMaskDef_testBit (k i : ℕ) (hi : i < k) :
    (halfMaskDef k).testBit i = true := by
  unfold halfMaskDef
  rw [shiftLeft_one_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private theorem halfMaskDef_testBit_iff (k i : ℕ) :
    (halfMaskDef k).testBit i = decide (i < k) := by
  unfold halfMaskDef
  rw [shiftLeft_one_eq, Nat.testBit_two_pow_sub_one]

def hm1 : ℕ := halfMaskDef 1
def hm2 : ℕ := halfMaskDef 2
def hm3 : ℕ := halfMaskDef 4
def hm4 : ℕ := halfMaskDef 8
def hm5 : ℕ := halfMaskDef 16
def hm6 : ℕ := halfMaskDef 32
def hm7 : ℕ := halfMaskDef 64
def hm8 : ℕ := halfMaskDef 128
def hm9 : ℕ := halfMaskDef 256
def hm10 : ℕ := halfMaskDef 512
def hm11 : ℕ := halfMaskDef 1024
def hm12 : ℕ := halfMaskDef 2048
def hm13 : ℕ := halfMaskDef 4096
def hm14 : ℕ := halfMaskDef 8192
def hm15 : ℕ := halfMaskDef 16384
def hm16 : ℕ := halfMaskDef 32768
def hm17 : ℕ := halfMaskDef 65536
def hm18 : ℕ := halfMaskDef 131072
def hm19 : ℕ := halfMaskDef 262144
def hm20 : ℕ := halfMaskDef 524288
def hm21 : ℕ := halfMaskDef 1048576
def hm22 : ℕ := halfMaskDef 2097152

def getHM : ℕ → ℕ
  | 1 => hm1 | 2 => hm2 | 3 => hm3 | 4 => hm4 | 5 => hm5
  | 6 => hm6 | 7 => hm7 | 8 => hm8 | 9 => hm9 | 10 => hm10
  | 11 => hm11 | 12 => hm12 | 13 => hm13 | 14 => hm14 | 15 => hm15
  | 16 => hm16 | 17 => hm17 | 18 => hm18 | 19 => hm19 | 20 => hm20
  | 21 => hm21 | 22 => hm22 | _ => 0

private theorem getHM_testBit_iff (d i : ℕ) (hd1 : 1 ≤ d) (hd22 : d ≤ 22) :
    (getHM d).testBit i = decide (i < 2 ^ (d - 1)) := by
  have h : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨
      d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨
      d = 21 ∨ d = 22 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact halfMaskDef_testBit_iff 1 i
  · exact halfMaskDef_testBit_iff 2 i
  · exact halfMaskDef_testBit_iff 4 i
  · exact halfMaskDef_testBit_iff 8 i
  · exact halfMaskDef_testBit_iff 16 i
  · exact halfMaskDef_testBit_iff 32 i
  · exact halfMaskDef_testBit_iff 64 i
  · exact halfMaskDef_testBit_iff 128 i
  · exact halfMaskDef_testBit_iff 256 i
  · exact halfMaskDef_testBit_iff 512 i
  · exact halfMaskDef_testBit_iff 1024 i
  · exact halfMaskDef_testBit_iff 2048 i
  · exact halfMaskDef_testBit_iff 4096 i
  · exact halfMaskDef_testBit_iff 8192 i
  · exact halfMaskDef_testBit_iff 16384 i
  · exact halfMaskDef_testBit_iff 32768 i
  · exact halfMaskDef_testBit_iff 65536 i
  · exact halfMaskDef_testBit_iff 131072 i
  · exact halfMaskDef_testBit_iff 262144 i
  · exact halfMaskDef_testBit_iff 524288 i
  · exact halfMaskDef_testBit_iff 1048576 i
  · exact halfMaskDef_testBit_iff 2097152 i

private theorem getHM_testBit (d i : ℕ) (hd1 : 1 ≤ d) (hd22 : d ≤ 22) (hi : i < 2 ^ (d - 1)) :
    (getHM d).testBit i = true := by
  rw [getHM_testBit_iff d i hd1 hd22, decide_eq_true hi]

-- ============================================================
-- 5. Bootstrap exact odd primes <= 32767 via 41-prime binary-tree sieve!
-- ============================================================

def tinyPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

theorem tinyPrimes_spec :
    tinyPrimes.all (fun d => decide (3 ≤ d ∧ HMod.hMod d 2 = 1 ∧ d ≤ 181 ∧ Nat.Prime d)) = true := by
  decide +kernel

theorem tinyPrimes_sorted : tinyPrimes.Pairwise (· < ·) := by
  decide +kernel

theorem tinyPrimes_complete (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) (hle : p ≤ 185) :
    p ∈ tinyPrimes := by
  have hall : (List.range 186).all (fun n =>
      decide (n < 3 ∨ HMod.hMod n 2 = 0 ∨ n ∈ tinyPrimes ∨
        ∃ d ∈ List.range 14, 2 ≤ d ∧ d < n ∧ HMod.hMod n d = 0)) = true := by
    decide +kernel
  have hmem := (List.all_eq_true.mp hall) p (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq] at hmem
  rcases hmem with hlt3 | heven | hin | ⟨d, _, hd2, hdlt, hdmod⟩
  · omega
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
  · exact hin
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h | h <;> omega

def smallMask : ℕ :=
  tinyPrimes.foldl (fun acc d => acc &&& ((prepMask 16384 d) >>> (HMod.hMod ((d + 1) / 2) d)))
    ((1 <<< 16384) - 1)

def extractTree (lim : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, idx, mask, acc =>
    let p := 2 * idx + 1
    if decide (mask = 1 ∧ 185 < p ∧ p ≤ lim) then p :: acc else acc
  | d + 1, idx, mask, acc =>
    if mask == 0 then acc
    else
      let half := 1 <<< d
      let accR := extractTree lim d (idx + half) (mask >>> half) acc
      extractTree lim d idx (mask &&& getHM (d + 1)) accR

def oddPrimesUpTo (lim : ℕ) : List ℕ :=
  tinyPrimes ++ extractTree lim 14 0 smallMask []

private theorem extractTree_props (lim : ℕ) (d : ℕ) :
    ∀ (idx mask : ℕ) (acc : List ℕ),
      d ≤ 14 → mask < 2 ^ (2 ^ d) →
      acc.Pairwise (· < ·) →
      (∀ x ∈ acc, 2 * (idx + 2 ^ d) + 1 ≤ x) →
      (∀ x, x ∈ extractTree lim d idx mask acc ↔
        x ∈ acc ∨ ∃ i < 2 ^ d, x = 2 * (idx + i) + 1 ∧ 185 < x ∧ x ≤ lim ∧ mask.testBit i = true) ∧
      (extractTree lim d idx mask acc).Pairwise (· < ·) ∧
      (∀ x ∈ extractTree lim d idx mask acc, 2 * idx + 1 ≤ x) := by
  induction d with
  | zero =>
    intro idx mask acc _ hmlt hacc hacc_gt
    dsimp only [extractTree]
    have hlt2 : mask < 2 := by simpa using hmlt
    have hbit0 : mask.testBit 0 = true ↔ mask = 1 := by
      have : mask = 0 ∨ mask = 1 := by omega
      rcases this with rfl | rfl <;> decide
    split_ifs with hc
    · rcases decide_eq_true_eq.mp hc with ⟨hm1, hlo, hhi⟩
      refine ⟨fun x => ?_, ?_, ?_⟩
      · simp only [List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact Or.inr ⟨0, by decide, by omega, hlo, hhi, hbit0.mpr hm1⟩
          · exact Or.inl h
        · rintro (h | ⟨i, hi, rfl, _, _, _⟩)
          · exact Or.inr h
          · have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact Or.inl (by omega)
      · rw [List.pairwise_cons]
        exact ⟨fun y hy => by have := hacc_gt y hy; simp at this; omega, hacc⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | h
        · omega
        · have := hacc_gt x h; simp at this; omega
    · have hnot : ¬ (mask = 1 ∧ 185 < 2 * idx + 1 ∧ 2 * idx + 1 ≤ lim) := by
        simpa only [decide_eq_true_eq] using hc
      refine ⟨fun x => ?_, hacc, fun x hx => by have := hacc_gt x hx; simp at this; omega⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨i, hi, rfl, hlo, hhi, hbit⟩)
        · exact h
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          exact absurd ⟨hbit0.mp (by simpa using hbit), by simpa using hlo, by simpa using hhi⟩ hnot
  | succ d ih =>
    intro idx mask acc hd14 hmlt hacc hacc_gt
    dsimp only [extractTree]
    split_ifs with hm0
    · have hmz : mask = 0 := by simpa using hm0
      subst hmz
      refine ⟨fun x => ?_, hacc, fun x hx => by have := hacc_gt x hx; have h0 := Nat.zero_le (2 ^ (d + 1)); linarith⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨i, _, _, _, _, hbit⟩)
        · exact h
        · simp at hbit
    · have hsh : (1 <<< d : ℕ) = 2 ^ d := shiftLeft_one_eq d
      rw [hsh]
      have hmaskR_lt : mask >>> (2 ^ d) < 2 ^ (2 ^ d) := by
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ (2 ^ d) * 2 ^ (2 ^ d) = 2 ^ (2 ^ (d + 1)) := by
          rw [← pow_add, pow_succ, Nat.mul_two]
        rw [hpow]; exact hmlt
      have hmaskL_lt : mask &&& getHM (d + 1) < 2 ^ (2 ^ d) := by
        apply Nat.lt_of_le_of_lt Nat.and_le_right
        have hhm : ∀ j, 2 ^ d ≤ j → (getHM (d + 1)).testBit j = false := fun j hj => by
          rw [getHM_testBit_iff (d + 1) j (by omega) (by omega)]
          simp only [Nat.add_sub_cancel, decide_eq_false_iff_not]; omega
        by_contra hge
        push Not at hge
        have h1 : (getHM (d + 1)) / 2 ^ (2 ^ d) ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨by positivity, hge⟩
        have hpos : 0 < (getHM (d + 1)) / 2 ^ (2 ^ d) := Nat.pos_of_ne_zero h1
        obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h1
        have htb : (getHM (d + 1)).testBit (2 ^ d + k) = true := by
          rwa [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow]
        have hfalse := hhm (2 ^ d + k) (by omega)
        rw [htb] at hfalse; contradiction
      have haccR_gt : ∀ x ∈ acc, 2 * (idx + 2 ^ d + 2 ^ d) + 1 ≤ x := fun x hx => by
        have := hacc_gt x hx; rw [pow_succ] at this; omega
      have hR := ih (idx + 2 ^ d) (mask >>> (2 ^ d)) acc (by omega) hmaskR_lt hacc haccR_gt
      have hL := ih idx (mask &&& getHM (d + 1)) (extractTree lim d (idx + 2 ^ d) (mask >>> (2 ^ d)) acc)
        (by omega) hmaskL_lt hR.2.1 hR.2.2
      refine ⟨fun x => ?_, hL.2.1, hL.2.2⟩
      rw [hL.1, hR.1]
      constructor
      · rintro ((h | ⟨i, hi, rfl, hlo, hhi, hbit⟩) | ⟨i, hi, rfl, hlo, hhi, hbit⟩)
        · exact Or.inl h
        · right
          rw [Nat.testBit_shiftRight] at hbit
          exact ⟨2 ^ d + i, by rw [pow_succ]; omega, by omega, hlo, hhi, hbit⟩
        · right
          rw [Nat.testBit_and, getHM_testBit (d + 1) i (by omega) (by omega) (by simpa using hi), Bool.and_true] at hbit
          exact ⟨i, lt_trans hi (Nat.pow_lt_pow_right (by decide) (by omega)), rfl, hlo, hhi, hbit⟩
      · rintro (h | ⟨i, hi, rfl, hlo, hhi, hbit⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hilt : i < 2 ^ d
          · right
            refine ⟨i, hilt, rfl, hlo, hhi, ?_⟩
            rw [Nat.testBit_and, getHM_testBit (d + 1) i (by omega) (by omega) (by simpa using hilt), Bool.and_true]
            exact hbit
          · left; right
            refine ⟨i - 2 ^ d, by rw [pow_succ] at hi; omega, by omega, hlo, hhi, ?_⟩
            rw [Nat.testBit_shiftRight]
            have : 2 ^ d + (i - 2 ^ d) = i := by omega
            rw [this]; exact hbit

theorem oddPrimesUpTo_props (lim : ℕ) (hlim : 185 ≤ lim) (hlim2 : lim ≤ 32767) :
    (∀ d ∈ oddPrimesUpTo lim, 3 ≤ d ∧ Odd d ∧ d ≤ lim ∧ Nat.Prime d) ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ lim → p ∈ oddPrimesUpTo lim) ∧
    (oddPrimesUpTo lim).Pairwise (· < ·) := by
  have ht : ∀ d ∈ tinyPrimes, 3 ≤ d ∧ Odd d := by
    intro d hd
    have h := (List.all_eq_true.mp tinyPrimes_spec) d hd
    simp only [decide_eq_true_eq] at h
    exact ⟨h.1, Nat.odd_iff.mpr h.2.1⟩
  have htle : ∀ d ∈ tinyPrimes, d ≤ 181 ∧ Nat.Prime d := by
    intro d hd
    have h := (List.all_eq_true.mp tinyPrimes_spec) d hd
    simp only [decide_eq_true_eq] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  have hsm_lt : smallMask < 2 ^ (2 ^ 14) := by
    have hfold_le : ∀ (l : List ℕ) (acc : ℕ),
        l.foldl (fun a d => a &&& ((prepMask 16384 d) >>> (HMod.hMod ((d + 1) / 2) d))) acc ≤ acc := by
      intro l
      induction l with
      | nil => intro acc; exact le_rfl
      | cons d tl ih =>
        intro acc
        exact le_trans (ih _) Nat.and_le_left
    have hle := hfold_le tinyPrimes ((1 <<< 16384) - 1)
    have hpow : (1 <<< 16384 : ℕ) = 2 ^ (2 ^ 14) := by rw [shiftLeft_one_eq]; congr 1
    exact lt_of_le_of_lt hle (by rw [hpow]; exact Nat.sub_lt (by positivity) (by decide))
  have hex := extractTree_props lim 14 0 smallMask [] le_rfl hsm_lt List.Pairwise.nil (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    simp only [oddPrimesUpTo, List.mem_append] at hd
    rcases hd with hd | hd
    · exact ⟨(ht d hd).1, (ht d hd).2, le_trans (htle d hd).1 (by omega), (htle d hd).2⟩
    · have hm := (hex.1 d).mp hd
      simp only [List.not_mem_nil, false_or, Nat.zero_add] at hm
      obtain ⟨i, hi, rfl, hlo, hhi, hbit⟩ := hm
      have hi16k : i < 16384 := by simpa using hi
      refine ⟨by omega, ⟨i, rfl⟩, hhi, ?_⟩
      have hndvd := (fold_sieve_testBit 16384 0 i tinyPrimes hi16k ht).mp (by simpa [smallMask] using hbit)
      by_contra hnp
      set n := 2 * i + 1
      have hn1 : n ≠ 1 := by omega
      have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmin_ne2 : n.minFac ≠ 2 := by
        intro h2; rw [h2] at hmin_dvd; omega
      have hmin_ge3 : 3 ≤ n.minFac := by have := hmin_p.two_le; omega
      have hmin_le : n.minFac ≤ 185 := by
        have hsq_lt : n.minFac * n.minFac < 32768 := lt_of_le_of_lt hmin_sq (by dsimp only [n]; omega)
        by_contra h
        push Not at h
        have h186 : 186 * 186 ≤ n.minFac * n.minFac := Nat.mul_le_mul h h
        omega
      have hmem : n.minFac ∈ tinyPrimes := tinyPrimes_complete n.minFac hmin_p hmin_ge3 hmin_le
      exact hndvd n.minFac hmem (by simpa [n] using hmin_dvd)
  · intro p hp h3 hple
    simp only [oddPrimesUpTo, List.mem_append]
    by_cases h185 : p ≤ 185
    · exact Or.inl (tinyPrimes_complete p hp h3 h185)
    · right
      have hpodd : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨i, rfl⟩ := hpodd
      rw [hex.1]
      right
      refine ⟨i, by rw [show (2 ^ 14 : ℕ) = 16384 by decide]; omega, by omega, by omega, hple, ?_⟩
      have hbit := (fold_sieve_testBit 16384 0 i tinyPrimes (by omega) ht).mpr
      simpa only [smallMask, Nat.zero_add] using hbit (fun d hd hdiv => by
        rw [Nat.zero_add] at hdiv
        rcases hp.eq_one_or_self_of_dvd d hdiv with h | h
        · have := (ht d hd).1; omega
        · have := (htle d hd).1; omega)
  · rw [oddPrimesUpTo, List.pairwise_append]
    refine ⟨tinyPrimes_sorted, hex.2.1, fun a ha b hb => ?_⟩
    have hbm := (hex.1 b).mp hb
    simp only [List.not_mem_nil, false_or, Nat.zero_add] at hbm
    obtain ⟨_, _, rfl, hlo, _, _⟩ := hbm
    have := (htle a ha).1
    omega

theorem mem_takeWhile_of_pairwise {l : List ℕ} (hs : l.Pairwise (· < ·)) (B : ℕ)
    {x : ℕ} (hx : x ∈ l) (hB : x * x ≤ B) :
    x ∈ l.takeWhile (fun d => decide (d * d ≤ B)) := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.pairwise_cons] at hs
    rw [List.mem_cons] at hx
    rcases hx with rfl | htl
    · simp [hB]
    · have hax : a < x := hs.1 x htl
      have haB : a * a ≤ B := le_trans (Nat.mul_le_mul hax.le hax.le) hB
      simp only [List.takeWhile_cons, decide_eq_true haB, ↓reduceIte, List.mem_cons]
      exact Or.inr (ih hs.2 htl)

-- ============================================================
-- 6. Packed16: count + first moment in 16 GMP mods!
-- ============================================================

def u16 : ℕ := 65535
def u16sq : ℕ := 65535 * 65535

def laneMask16 (rows : ℕ) : ℕ := ((1 <<< (16 * rows)) - 1) / u16

def bitVal (v i : ℕ) : ℕ := (v.testBit i).toNat

private theorem laneMask16_sum (rows : ℕ) :
    laneMask16 rows = ∑ j ∈ range rows, (2 ^ 16 : ℕ) ^ j := by
  simp only [laneMask16, u16, shiftLeft_one_eq, pow_mul]
  exact (Nat.geomSum_eq (by decide : 1 < 2 ^ 16) rows).symm

private theorem laneMask16_lt (rows : ℕ) : laneMask16 rows < 2 ^ (16 * rows) := by
  rw [laneMask16_sum, pow_mul]
  exact Nat.geomSum_lt (by decide : 1 < 2 ^ 16) (fun _ hj => mem_range.mp hj)

private theorem packed16_add (rows v : ℕ) :
    (v &&& laneMask16 (rows + 1)) =
      (v &&& laneMask16 rows) + 2 ^ (16 * rows) * bitVal v (16 * rows) := by
  let d := 2 ^ (16 * rows)
  have hd : 0 < d := by positivity
  have sm : laneMask16 (rows + 1) = laneMask16 rows + d := by
    rw [laneMask16_sum, laneMask16_sum, sum_range_succ, ← pow_mul]
  have hm : laneMask16 rows < d := laneMask16_lt rows
  have hlow : HMod.hMod (v &&& laneMask16 (rows + 1)) d = v &&& laneMask16 rows := by
    dsimp only [d]
    rw [Nat.and_mod_two_pow, sm]
    change HMod.hMod v d &&& HMod.hMod (laneMask16 rows + d) d = _
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have re := Nat.and_mod_two_pow (a := v) (b := laneMask16 rows) (n := 16 * rows)
    have lt : v &&& laneMask16 rows < d := Nat.and_le_right.trans_lt hm
    change HMod.hMod (v &&& laneMask16 rows) d = HMod.hMod v d &&& HMod.hMod (laneMask16 rows) d at re
    rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt lt] at re
    exact re.symm
  have hhigh : (v &&& laneMask16 (rows + 1)) / d = bitVal v (16 * rows) := by
    dsimp only [d]
    rw [Nat.and_div_two_pow, sm]
    change v / d &&& (laneMask16 rows + d) / d = _
    rw [Nat.add_div_right _ hd, Nat.div_eq_of_lt hm]
    simp [bitVal, Nat.toNat_testBit, d]
  calc v &&& laneMask16 (rows + 1)
      = HMod.hMod (v &&& laneMask16 (rows + 1)) d + d * ((v &&& laneMask16 (rows + 1)) / d) :=
        (Nat.mod_add_div _ _).symm
    _ = _ := by rw [hlow, hhigh]

private theorem pow_one_add_lift (u j : ℕ) : ∃ t : ℕ, (1 + u) ^ j = 1 + u * j + u ^ 2 * t := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨j + t * (1 + u), ?_⟩
    rw [pow_succ, ht]; ring

private theorem packed16_lift (rows v : ℕ) :
    ∃ t : ℕ, (v &&& laneMask16 rows) =
      (∑ j ∈ range rows, bitVal v (16 * j)) +
      u16 * (∑ j ∈ range rows, j * bitVal v (16 * j)) +
      u16sq * t := by
  induction rows with
  | zero => exact ⟨0, by simp [laneMask16]⟩
  | succ rows ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨s, hs⟩ := pow_one_add_lift u16 rows
    have hb : 1 + u16 = 2 ^ 16 := by decide
    have hsq : u16 ^ 2 = u16sq := by decide
    rw [hb, ← pow_mul, hsq] at hs
    refine ⟨t + s * bitVal v (16 * rows), ?_⟩
    rw [packed16_add, ht, hs, sum_range_succ, sum_range_succ]
    ring

def unpack16Go (v lm : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, m => (c, m)
  | r + 1, c, m =>
    let z := HMod.hMod ((v >>> r) &&& lm) u16sq
    let cr := HMod.hMod z u16
    let mr := z / u16
    unpack16Go v lm r (c + cr) (m + r * cr + 16 * mr)

def lm5 : ℕ := laneMask16 2
def lm6 : ℕ := laneMask16 4
def lm7 : ℕ := laneMask16 8
def lm8 : ℕ := laneMask16 16
def lm9 : ℕ := laneMask16 32
def lm10 : ℕ := laneMask16 64
def lm11 : ℕ := laneMask16 128
def lm12 : ℕ := laneMask16 256

def getLM16 : ℕ → ℕ
  | 5 => lm5 | 6 => lm6 | 7 => lm7 | 8 => lm8
  | 9 => lm9 | 10 => lm10 | 11 => lm11 | _ => lm12

def unpack16 (v depth : ℕ) : ℕ × ℕ :=
  unpack16Go v (getLM16 depth) 16 0 0

private theorem sum_range_twice (n : ℕ) : 2 * ∑ j ∈ range n, j = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem decode_lane_eq (v rows : ℕ) (hrows : rows ≤ 256) :
    let z := HMod.hMod (v &&& laneMask16 rows) u16sq
    HMod.hMod z u16 = ∑ j ∈ range rows, bitVal v (16 * j) ∧
    z / u16 = ∑ j ∈ range rows, j * bitVal v (16 * j) := by
  obtain ⟨t, ht⟩ := packed16_lift rows v
  set c := ∑ j ∈ range rows, bitVal v (16 * j)
  set m := ∑ j ∈ range rows, j * bitVal v (16 * j)
  have hbit_le : ∀ i, bitVal v i ≤ 1 := fun i => by
    unfold bitVal; cases v.testBit i <;> decide
  have hc : c < u16 := by
    have h1 : c ≤ ∑ _j ∈ range rows, 1 := Finset.sum_le_sum fun j _ => hbit_le _
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    have hu : u16 = 65535 := rfl
    omega
  have hm : m < u16 := by
    have h1 : m ≤ ∑ j ∈ range rows, j := Finset.sum_le_sum fun j _ => by
      have := hbit_le (16 * j); nlinarith
    have h2 := sum_range_twice rows
    have h3 : rows * (rows - 1) ≤ 256 * 255 := Nat.mul_le_mul hrows (by omega)
    have hu : u16 = 65535 := rfl
    omega
  have hcm : c + u16 * m < u16sq := by
    have h1 : c + u16 * m < u16 + u16 * m := Nat.add_lt_add_right hc _
    have h2 : u16 + u16 * m = u16 * (m + 1) := by ring
    have h3 : u16 * (m + 1) ≤ u16 * u16 := Nat.mul_le_mul_left _ hm
    have h4 : u16sq = u16 * u16 := rfl
    omega
  have hz : HMod.hMod (v &&& laneMask16 rows) u16sq = c + u16 * m := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcm]
  dsimp only
  rw [hz]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [Nat.add_mul_div_left _ _ (by decide : 0 < u16), Nat.div_eq_of_lt hc, Nat.zero_add]

private theorem getLM16_eq (depth : ℕ) (hd5 : 5 ≤ depth) (hd12 : depth ≤ 12) :
    getLM16 depth = laneMask16 (2 ^ (depth - 4)) := by
  have h : depth = 5 ∨ depth = 6 ∨ depth = 7 ∨ depth = 8 ∨ depth = 9 ∨ depth = 10 ∨ depth = 11 ∨ depth = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change lm5 = laneMask16 (2 ^ 1); rw [show (2 ^ 1 : ℕ) = 2 by decide]; rfl
  · change lm6 = laneMask16 (2 ^ 2); rw [show (2 ^ 2 : ℕ) = 4 by decide]; rfl
  · change lm7 = laneMask16 (2 ^ 3); rw [show (2 ^ 3 : ℕ) = 8 by decide]; rfl
  · change lm8 = laneMask16 (2 ^ 4); rw [show (2 ^ 4 : ℕ) = 16 by decide]; rfl
  · change lm9 = laneMask16 (2 ^ 5); rw [show (2 ^ 5 : ℕ) = 32 by decide]; rfl
  · change lm10 = laneMask16 (2 ^ 6); rw [show (2 ^ 6 : ℕ) = 64 by decide]; rfl
  · change lm11 = laneMask16 (2 ^ 7); rw [show (2 ^ 7 : ℕ) = 128 by decide]; rfl
  · change lm12 = laneMask16 (2 ^ 8); rw [show (2 ^ 8 : ℕ) = 256 by decide]; rfl

private theorem unpack16_aux (v rows k : ℕ) (hrows_le : rows ≤ 256) (hk : k = 16) :
    unpack16Go v (laneMask16 rows) k 0 0 =
      (∑ i ∈ range (k * rows), bitVal v i, ∑ i ∈ range (k * rows), i * bitVal v i) := by
  have hgo : ∀ (n c m : ℕ),
      unpack16Go v (laneMask16 rows) n c m =
        (c + ∑ r ∈ range n, ∑ j ∈ range rows, bitVal v (r + 16 * j),
         m + ∑ r ∈ range n, (r * (∑ j ∈ range rows, bitVal v (r + 16 * j)) +
           16 * (∑ j ∈ range rows, j * bitVal v (r + 16 * j)))) := by
    intro n
    induction n with
    | zero => intro c m; simp [unpack16Go]
    | succ n ih =>
      intro c m
      dsimp only [unpack16Go]
      have hd := decode_lane_eq (v >>> n) rows hrows_le
      dsimp only at hd
      rw [hd.1, hd.2, ih]
      simp only [bitVal, Nat.testBit_shiftRight, sum_range_succ, Prod.mk.injEq]
      constructor <;> ring
  rw [hgo k 0 0, Nat.zero_add, Nat.zero_add]
  have hgrid : ∀ (f : ℕ → ℕ),
      ∑ i ∈ range (k * rows), f i = ∑ r ∈ range k, ∑ j ∈ range rows, f (r + 16 * j) := by
    intro f
    have hbij : ∑ i ∈ range (k * rows), f i =
        ∑ p ∈ range k ×ˢ range rows, f (p.1 + 16 * p.2) := by
      refine Finset.sum_nbij' (fun i => (HMod.hMod i 16, i / 16)) (fun p => p.1 + 16 * p.2) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_product, mem_range] at hi ⊢
        refine ⟨by rw [hk]; exact Nat.mod_lt i (by decide), ?_⟩
        rw [hk] at hi
        exact Nat.div_lt_of_lt_mul (by linarith)
      · intro p hp
        simp only [mem_product, mem_range] at hp ⊢
        have : p.2 + 1 ≤ rows := hp.2
        nlinarith [hp.1, hk]
      · intro i _
        have h := Nat.div_add_mod i 16
        linarith
      · intro p hp
        simp only [mem_product, mem_range] at hp
        ext
        · exact (Nat.add_mul_mod_self_left p.1 16 p.2).trans (Nat.mod_eq_of_lt (hk ▸ hp.1))
        · exact (Nat.add_mul_div_left p.1 p.2 (by decide : 0 < 16)).trans
            (by rw [Nat.div_eq_of_lt (hk ▸ hp.1), Nat.zero_add])
      · intro i _
        dsimp only
        have h := Nat.div_add_mod i 16
        congr 1; linarith
    rw [hbij, Finset.sum_product]
  rw [hgrid (fun i => bitVal v i), hgrid (fun i => i * bitVal v i)]
  rw [Prod.mk.injEq]
  refine ⟨rfl, Finset.sum_congr rfl fun r _ => ?_⟩
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem unpack16_eq (v depth : ℕ) (hd5 : 5 ≤ depth) (hd12 : depth ≤ 12) :
    unpack16 v depth =
      (∑ i ∈ range (2 ^ depth), bitVal v i, ∑ i ∈ range (2 ^ depth), i * bitVal v i) := by
  have hrows_eq : 2 ^ depth = 16 * 2 ^ (depth - 4) := by
    have : depth = 4 + (depth - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hrows_le : 2 ^ (depth - 4) ≤ 256 := by
    have : depth - 4 ≤ 8 := by omega
    exact le_trans (Nat.pow_le_pow_right (by decide) this) (by decide)
  dsimp only [unpack16]
  rw [getLM16_eq depth hd5 hd12, hrows_eq]
  exact unpack16_aux v (2 ^ (depth - 4)) 16 hrows_le rfl

-- ============================================================
-- 7. Parameterized Segment Sieve Biconditional
-- ============================================================

def W : ℕ := 4194304
def SEG_LEN : ℕ := 8388608
def A0 : ℕ := 32768
def fullMask : ℕ := halfMaskDef W

def sieveSegW (w fmask : ℕ) (ms : List (ℕ × ℕ)) (segIdx : ℕ) : ℕ :=
  let startIdx := segIdx * w
  let segEnd := (segIdx + 1) * (2 * w)
  let used := ms.takeWhile (fun pm => decide (pm.1 * pm.1 ≤ segEnd))
  used.foldl (fun acc pm => acc &&& (pm.2 >>> (HMod.hMod (startIdx + (pm.1 + 1) / 2) pm.1))) fmask

theorem sieveSegW_iff (w : ℕ) (ps : List ℕ) (segIdx i : ℕ) (hw : 5 ≤ w) (hi : i < w)
    (hodd_ps : ∀ d ∈ ps, 3 ≤ d ∧ Odd d)
    (hsorted : ps.Pairwise (· < ·))
    (hcomplete : ∀ p : ℕ, p.Prime → 3 ≤ p → p * p ≤ (segIdx + 1) * (2 * w) → p ∈ ps)
    (hsmall : ∀ d ∈ ps, d < 2 * (segIdx * w + i) + 1) :
    (sieveSegW w ((1 <<< w) - 1) (ps.map (fun d => (d, prepMask w d))) segIdx).testBit i = true ↔
      Nat.Prime (2 * (segIdx * w + i) + 1) := by
  set n := 2 * (segIdx * w + i) + 1
  set used := ps.takeWhile (fun d => decide (d * d ≤ (segIdx + 1) * (2 * w)))
  have hsub : used ⊆ ps := List.takeWhile_subset _
  have hused_odd : ∀ d ∈ used, 3 ≤ d ∧ Odd d := fun d hd => hodd_ps d (hsub hd)
  have hrew : sieveSegW w ((1 <<< w) - 1) (ps.map (fun d => (d, prepMask w d))) segIdx =
      used.foldl (fun acc d => acc &&& ((prepMask w d) >>> (HMod.hMod (segIdx * w + (d + 1) / 2) d)))
        ((1 <<< w) - 1) := by
    simp only [sieveSegW, used, List.takeWhile_map, List.foldl_map, Function.comp_def]
  rw [hrew, fold_sieve_testBit w (segIdx * w) i used hi hused_odd]
  constructor
  · intro hndvd
    by_contra hnp
    have hn1 : n ≠ 1 := by
      have h3mem : 3 ∈ ps := hcomplete 3 (by decide) (by decide) (by nlinarith)
      have := hsmall 3 h3mem; omega
    have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmin_sq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmin_ne2 : n.minFac ≠ 2 := by
      intro h2; rw [h2] at hmin_dvd; omega
    have hmin_ge3 : 3 ≤ n.minFac := by have := hmin_p.two_le; omega
    have hn_lt : n < (segIdx + 1) * (2 * w) := by dsimp only [n]; nlinarith
    have hmin_sq_le : n.minFac * n.minFac ≤ (segIdx + 1) * (2 * w) := le_trans hmin_sq hn_lt.le
    have hmem_ps : n.minFac ∈ ps := hcomplete n.minFac hmin_p hmin_ge3 hmin_sq_le
    have hmem_used : n.minFac ∈ used := mem_takeWhile_of_pairwise hsorted _ hmem_ps hmin_sq_le
    exact hndvd n.minFac hmem_used hmin_dvd
  · intro hp d hd hdiv
    rcases hp.eq_one_or_self_of_dvd d hdiv with h1 | hself
    · have := (hused_odd d hd).1; omega
    · have := hsmall d (hsub hd); omega

theorem sum_filter_prime_Ico_even (base h : ℕ) (f : ℕ → ℝ) (v : ℕ)
    (hbase : 2 ≤ base)
    (hv : ∀ i < h, v.testBit i = true ↔ Nat.Prime (2 * (base + i) + 1)) :
    ∑ p ∈ (Finset.Ico (2 * base) (2 * (base + h))).filter Nat.Prime, f p =
      ∑ i ∈ range h, (bitVal v i : ℝ) * f (2 * (base + i) + 1) := by
  have hrew_rhs : ∑ i ∈ range h, (bitVal v i : ℝ) * f (2 * (base + i) + 1) =
      ∑ i ∈ (range h).filter (fun i => v.testBit i = true), f (2 * (base + i) + 1) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bitVal
    cases v.testBit i <;> simp
  rw [hrew_rhs]
  symm
  refine Finset.sum_nbij' (fun i => 2 * (base + i) + 1) (fun p => (p - 1) / 2 - base) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range, mem_Ico] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, (hv i hi.1).mp hi.2⟩
  · intro p hp
    simp only [mem_filter, mem_Ico, mem_range] at hp ⊢
    have hp_ne2 : p ≠ 2 := by omega
    have hp_odd : Odd p := hp.2.odd_of_ne_two hp_ne2
    obtain ⟨k, rfl⟩ := hp_odd
    have hidx : (2 * k + 1 - 1) / 2 - base = k - base := by omega
    rw [hidx]
    refine ⟨by omega, (hv (k - base) (by omega)).mpr ?_⟩
    have : 2 * (base + (k - base)) + 1 = 2 * k + 1 := by omega
    rw [this]; exact hp.2
  · intro i _
    omega
  · intro p hp
    simp only [mem_filter, mem_Ico] at hp
    have hp_ne2 : p ≠ 2 := by omega
    obtain ⟨k, rfl⟩ := hp.2.odd_of_ne_two hp_ne2
    omega
  · intro i _
    rfl

-- ============================================================
-- 8. Certification of Meissel-Mertens Constant M & Initial State
-- ============================================================

noncomputable def negTerm (p : ℕ) : ℝ :=
  -(Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))

noncomputable def M_const : ℝ :=
  Real.eulerMascheroniConstant +
    ∑' (p : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (p.val : ℝ)) + (1 : ℝ) / (p.val : ℝ))

noncomputable def primeRecipSum (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

theorem negTerm_eq {p : ℕ} (hp : 2 ≤ p) :
    negTerm p = Real.log ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) - 1 / (p : ℝ) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
  have h1m : 1 - 1 / (p : ℝ) = ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by
    rw [hsub]; field_simp [hppos.ne']
  unfold negTerm
  rw [h1m, Real.log_div hpm1.ne' hppos.ne', Real.log_div hppos.ne' hpm1.ne']
  ring

theorem negTerm_bounds_general {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x ^ 2 / 2 ≤ -(Real.log (1 - x) + x) ∧ -(Real.log (1 - x) + x) ≤ x ^ 2 := by
  let f : ℝ → ℝ := fun y => -(Real.log (1 - y) + y) - y ^ 2 / 2
  let g : ℝ → ℝ := fun y => y ^ 2 - (-(Real.log (1 - y) + y))
  have hlog_d : ∀ y : ℝ, 0 < 1 - y → HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - y)) y := by
    intro y h1my
    have h1 : HasDerivAt (fun z => 1 - z) (-1) y := by
      simpa using (hasDerivAt_id' y).const_sub 1
    exact h1.log h1my.ne'
  have hf_d : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (y ^ 2 / (1 - y)) y := by
    intro y hy
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h1 : HasDerivAt (fun z => -(Real.log (1 - z) + z)) (-(-1 / (1 - y) + 1)) y :=
      ((hlog_d y h1my).add (hasDerivAt_id' y)).neg
    have h2 : HasDerivAt (fun z => z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    convert h1.sub h2 using 1
    field_simp [h1my.ne']; ring
  have hg_d : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (y * (1 - 2 * y) / (1 - y)) y := by
    intro y hy
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have h1 : HasDerivAt (fun z => -(Real.log (1 - z) + z)) (-(-1 / (1 - y) + 1)) y :=
      ((hlog_d y h1my).add (hasDerivAt_id' y)).neg
    have h2 : HasDerivAt (fun z => z ^ 2) (2 * y) y := by
      convert hasDerivAt_pow 2 y using 1; ring
    convert h2.sub h1 using 1
    field_simp [h1my.ne']; ring
  constructor
  · by_cases h0 : x = 0
    · subst h0; simp
    · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hcont : ContinuousOn f (Set.Icc 0 x) := fun y hy => (hf_d y hy).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hpos hcont
        (fun y hy => hf_d y ⟨hy.1.le, hy.2.le⟩)
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero] at hslope
      have h1mc : 0 < 1 - c := by linarith [hc.2]
      have hnn : 0 ≤ c ^ 2 / (1 - c) := by positivity
      have hfx : 0 ≤ f x := by
        rcases div_nonneg_iff.mp (hslope ▸ hnn) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp only [f] at hfx; linarith
  · by_cases h0 : x = 0
    · subst h0; simp
    · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hcont : ContinuousOn g (Set.Icc 0 x) := fun y hy => (hg_d y hy).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hpos hcont
        (fun y hy => hg_d y ⟨hy.1.le, hy.2.le⟩)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero] at hslope
      have h1mc : 0 < 1 - c := by linarith [hc.2]
      have h1m2c : 0 ≤ 1 - 2 * c := by linarith [hc.2]
      have hnn : 0 ≤ c * (1 - 2 * c) / (1 - c) := div_nonneg (mul_nonneg hc.1.le h1m2c) h1mc.le
      have hgx : 0 ≤ g x := by
        rcases div_nonneg_iff.mp (hslope ▸ hnn) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      dsimp only [g] at hgx; linarith

theorem negTerm_upper_tight {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3) :
    -(Real.log (1 - x) + x) ≤ x ^ 2 / 2 + x ^ 3 / 2 := by
  let g : ℝ → ℝ := fun y => y ^ 2 / 2 + y ^ 3 / 2 - (-(Real.log (1 - y) + y))
  have hg_d : ∀ y ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (y ^ 2 * (1 - 3 * y) / (2 * (1 - y))) y := by
    intro y hy
    have h1my : 0 < 1 - y := by linarith [hy.2]
    have hlog : HasDerivAt (fun z => Real.log (1 - z)) (-1 / (1 - y)) y := by
      have h1 : HasDerivAt (fun z => 1 - z) (-1) y := by
        simpa using (hasDerivAt_id' y).const_sub 1
      exact h1.log h1my.ne'
    have h1 : HasDerivAt (fun z => -(Real.log (1 - z) + z)) (-(-1 / (1 - y) + 1)) y :=
      (hlog.add (hasDerivAt_id' y)).neg
    have h2 : HasDerivAt (fun z => z ^ 2 / 2) y y := by
      convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun z => z ^ 3 / 2) (3 * y ^ 2 / 2) y := by
      convert (hasDerivAt_pow 3 y).div_const 2 using 1
    have h23 : HasDerivAt (fun z => z ^ 2 / 2 + z ^ 3 / 2) (y + 3 * y ^ 2 / 2) y := h2.add h3
    convert h23.sub h1 using 1
    field_simp [h1my.ne']; ring
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
    have hcont : ContinuousOn g (Set.Icc 0 x) := fun y hy => (hg_d y hy).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hpos hcont
      (fun y hy => hg_d y ⟨hy.1.le, hy.2.le⟩)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero] at hslope
    have h1mc : 0 < 1 - c := by linarith [hc.2]
    have h1m3c : 0 ≤ 1 - 3 * c := by linarith [hc.2]
    have hnn : 0 ≤ c ^ 2 * (1 - 3 * c) / (2 * (1 - c)) :=
      div_nonneg (mul_nonneg (sq_nonneg c) h1m3c) (by linarith)
    have hgx : 0 ≤ g x := by
      rcases div_nonneg_iff.mp (hslope ▸ hnn) with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    dsimp only [g] at hgx; linarith

theorem negTerm_bounds_p {p : ℕ} (hp : 3 ≤ p) :
    1 / (2 * (p : ℝ) ^ 2) ≤ negTerm p ∧
    negTerm p ≤ 1 / (2 * (p : ℝ) ^ 2) + 1 / (2 * (p : ℝ) ^ 3) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hx0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have hx13 : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hp3
  have h1 := (negTerm_bounds_general hx0 (le_trans hx13 (by norm_num))).1
  have h2 := negTerm_upper_tight hx0 hx13
  unfold negTerm
  constructor
  · convert h1 using 1; ring
  · convert h2 using 1; ring

theorem summable_negTerm : Summable (fun p : Nat.Primes => negTerm p.val) := by
  have hsq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hsqP : Summable (fun p : Nat.Primes => (1 : ℝ) / (p.val : ℝ) ^ 2) :=
    hsq.comp_injective Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hsqP
  · have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
    have h := (negTerm_bounds_general (by positivity : (0 : ℝ) ≤ 1 / (p.val : ℝ))
      (one_div_le_one_div_of_le (by norm_num) hp2)).1
    unfold negTerm
    exact le_trans (by positivity) h
  · have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
    have h := (negTerm_bounds_general (by positivity : (0 : ℝ) ≤ 1 / (p.val : ℝ))
      (one_div_le_one_div_of_le (by norm_num) hp2)).2
    unfold negTerm
    convert h using 1; ring

theorem M_const_eq :
    M_const = Real.eulerMascheroniConstant - ∑' (p : Nat.Primes), negTerm p.val := by
  unfold M_const negTerm
  rw [tsum_neg]
  ring

-- 8a. Concrete logs
def log2B : ℕ × ℕ := logRatBounds 2 1 25
def log54B : ℕ × ℕ := logRatBounds 5 4 12
def log200_lo : ℕ := 7 * log2B.1 + 2 * log54B.1
def log200_hi : ℕ := 7 * log2B.2 + 2 * log54B.2
def log32k_lo : ℕ := 15 * log2B.1
def log32k_hi : ℕ := 15 * log2B.2
def ll32k_lo : ℕ := 3 * log2B.1 + (logRatBounds log32k_lo (8 * SCALE) 12).1
def ll32k_hi : ℕ := 3 * log2B.2 + (logRatBounds log32k_hi (8 * SCALE) 12).2

theorem log2_bounds :
    (log2B.1 : ℝ) / (SCALE : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (log2B.2 : ℝ) / (SCALE : ℝ) := by
  have h := logRatBounds_spec (num := 2) (den := 1) (m := 25) (by decide) (by decide) (by decide)
  simpa [log2B] using h

theorem log54_bounds :
    (log54B.1 : ℝ) / (SCALE : ℝ) ≤ Real.log ((5 : ℝ) / 4) ∧
    Real.log ((5 : ℝ) / 4) ≤ (log54B.2 : ℝ) / (SCALE : ℝ) := by
  have h := logRatBounds_spec (num := 5) (den := 4) (m := 12) (by decide) (by decide) (by decide)
  simpa [log54B] using h

theorem log200_bounds :
    (log200_lo : ℝ) / (SCALE : ℝ) ≤ Real.log 200 ∧
    Real.log 200 ≤ (log200_hi : ℝ) / (SCALE : ℝ) := by
  have h200 : (200 : ℝ) = (2 : ℝ) ^ (7 : ℕ) * ((5 : ℝ) / 4) ^ (2 : ℕ) := by norm_num
  have hlog : Real.log 200 = 7 * Real.log 2 + 2 * Real.log ((5 : ℝ) / 4) := by
    rw [h200, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog]
  have h2 := log2_bounds
  have h54 := log54_bounds
  dsimp only [log200_lo, log200_hi]
  push_cast
  constructor <;> linarith

theorem log32k_bounds :
    (log32k_lo : ℝ) / (SCALE : ℝ) ≤ Real.log (A0 : ℝ) ∧
    Real.log (A0 : ℝ) ≤ (log32k_hi : ℝ) / (SCALE : ℝ) := by
  have h32k : (A0 : ℝ) = (2 : ℝ) ^ (15 : ℕ) := by norm_num [A0]
  have hlog : Real.log (A0 : ℝ) = 15 * Real.log 2 := by
    rw [h32k, Real.log_pow]; push_cast; ring
  rw [hlog]
  have h2 := log2_bounds
  dsimp only [log32k_lo, log32k_hi]
  push_cast
  constructor <;> linarith

theorem ll32k_bounds :
    (ll32k_lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((log32k_lo : ℝ) / (SCALE : ℝ)) ∧
    Real.log ((log32k_hi : ℝ) / (SCALE : ℝ)) ≤ (ll32k_hi : ℝ) / (SCALE : ℝ) := by
  have hgt_lo : 8 * SCALE < log32k_lo := by decide +kernel
  have hgt_hi : 8 * SCALE < log32k_hi := by decide +kernel
  have h2 := log2_bounds
  have hr_lo := logRatBounds_spec (num := log32k_lo) (den := 8 * SCALE) (m := 12) (by decide) hgt_lo (by decide)
  have hr_hi := logRatBounds_spec (num := log32k_hi) (den := 8 * SCALE) (m := 12) (by decide) hgt_hi (by decide)
  have heq : ∀ n : ℕ, 0 < n →
      Real.log ((n : ℝ) / (SCALE : ℝ)) = 3 * Real.log 2 + Real.log ((n : ℝ) / ((8 * SCALE : ℕ) : ℝ)) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
    have hmul : (n : ℝ) / (SCALE : ℝ) = (2 : ℝ) ^ (3 : ℕ) * ((n : ℝ) / ((8 * SCALE : ℕ) : ℝ)) := by
      push_cast; field_simp [hSpos.ne']; ring
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  dsimp only [ll32k_lo, ll32k_hi]
  constructor
  · rw [heq log32k_lo (by omega)]
    have hc : ((3 * log2B.1 + (logRatBounds log32k_lo (8 * SCALE) 12).1 : ℕ) : ℝ) / (SCALE : ℝ) =
        3 * ((log2B.1 : ℝ) / (SCALE : ℝ)) + (((logRatBounds log32k_lo (8 * SCALE) 12).1 : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; ring
    rw [hc]; linarith [h2.1, hr_lo.1]
  · rw [heq log32k_hi (by omega)]
    have hc : ((3 * log2B.2 + (logRatBounds log32k_hi (8 * SCALE) 12).2 : ℕ) : ℝ) / (SCALE : ℝ) =
        3 * ((log2B.2 : ℝ) / (SCALE : ℝ)) + (((logRatBounds log32k_hi (8 * SCALE) 12).2 : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; ring
    rw [hc]; linarith [h2.2, hr_hi.2]

-- 8b. Harmonic sum & gamma bounds at n = 200
def harmBoundsGo : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := harmBoundsGo k
    (p.1 + SCALE / (k + 1), p.2 + (SCALE + k) / (k + 1))

theorem harmBoundsGo_spec (n : ℕ) :
    ((harmBoundsGo n).1 : ℝ) / (SCALE : ℝ) ≤ (harmonic n : ℝ) ∧
    (harmonic n : ℝ) ≤ ((harmBoundsGo n).2 : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  induction n with
  | zero => simp [harmBoundsGo, harmonic]
  | succ k ih =>
    dsimp only [harmBoundsGo]
    rw [harmonic_succ]
    push_cast
    have hk1 : 0 < k + 1 := by omega
    have hlo := div_floor_le SCALE (k + 1) hk1
    have hhi := le_div_ceil SCALE (k + 1) hk1
    have hceil_eq : SCALE + (k + 1) - 1 = SCALE + k := by omega
    rw [hceil_eq] at hhi
    have hlo' : ((SCALE / (k + 1) : ℕ) : ℝ) / (SCALE : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_iff₀ hSpos]
      calc ((SCALE / (k + 1) : ℕ) : ℝ) ≤ (SCALE : ℝ) / ((k + 1 : ℕ) : ℝ) := hlo
        _ = 1 / ((k : ℝ) + 1) * (SCALE : ℝ) := by push_cast; ring
    have hhi' : 1 / ((k : ℝ) + 1) ≤ (((SCALE + k) / (k + 1) : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      calc 1 / ((k : ℝ) + 1) * (SCALE : ℝ) = (SCALE : ℝ) / ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((SCALE + k) / (k + 1) : ℕ) : ℝ) := hhi
    rw [add_div, add_div, ← one_div]
    constructor <;> linarith [ih.1, ih.2, hlo', hhi']

def gamma_lo : ℕ :=
  (harmBoundsGo 200).1 - log200_hi - (SCALE + 399) / 400 + SCALE / 480000 - (SCALE + 6399999999) / 6400000000

def gamma_hi : ℕ :=
  (harmBoundsGo 200).2 - log200_lo - SCALE / 400 + (SCALE + 479999) / 480000

theorem gamma_bounds :
    (gamma_lo : ℝ) / (SCALE : ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (gamma_hi : ℝ) / (SCALE : ℝ) := by
  have hem := euler_maclaurin_bounds 200 (by decide)
  dsimp only at hem
  have hh := harmBoundsGo_spec 200
  have hl := log200_bounds
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  have h400_lo : ((SCALE / 400 : ℕ) : ℝ) / (SCALE : ℝ) ≤ 1 / 400 := by
    rw [div_le_iff₀ hSpos]; have := div_floor_le SCALE 400 (by decide); push_cast at this; linarith
  have h400_hi : 1 / 400 ≤ (((SCALE + 399) / 400 : ℕ) : ℝ) / (SCALE : ℝ) := by
    rw [le_div_iff₀ hSpos]; have := le_div_ceil SCALE 400 (by decide); push_cast at this; linarith
  have h480k_lo : ((SCALE / 480000 : ℕ) : ℝ) / (SCALE : ℝ) ≤ 1 / 480000 := by
    rw [div_le_iff₀ hSpos]; have := div_floor_le SCALE 480000 (by decide); push_cast at this; linarith
  have h480k_hi : 1 / 480000 ≤ (((SCALE + 479999) / 480000 : ℕ) : ℝ) / (SCALE : ℝ) := by
    rw [le_div_iff₀ hSpos]; have := le_div_ceil SCALE 480000 (by decide); push_cast at this; linarith
  have h64_hi : 1 / (4 * (200 : ℝ) ^ 4) ≤ (((SCALE + 6399999999) / 6400000000 : ℕ) : ℝ) / (SCALE : ℝ) := by
    rw [le_div_iff₀ hSpos]
    have := le_div_ceil SCALE 6400000000 (by decide)
    have heq : 1 / (4 * (200 : ℝ) ^ 4) * (SCALE : ℝ) = (SCALE : ℝ) / (6400000000 : ℕ) := by
      push_cast; norm_num
    rw [heq]; exact this
  have hsub_ok :
      gamma_lo + log200_hi + (SCALE + 399) / 400 + (SCALE + 6399999999) / 6400000000 =
        (harmBoundsGo 200).1 + SCALE / 480000 ∧
      gamma_hi + log200_lo + SCALE / 400 =
        (harmBoundsGo 200).2 + (SCALE + 479999) / 480000 := by
    decide +kernel
  have hcast1 : ((gamma_lo : ℝ) + (log200_hi : ℝ) + (((SCALE + 399) / 400 : ℕ) : ℝ) +
      (((SCALE + 6399999999) / 6400000000 : ℕ) : ℝ)) / (SCALE : ℝ) =
      (((harmBoundsGo 200).1 : ℝ) + ((SCALE / 480000 : ℕ) : ℝ)) / (SCALE : ℝ) := by
    have h1 : (((gamma_lo + log200_hi + (SCALE + 399) / 400 + (SCALE + 6399999999) / 6400000000 : ℕ) : ℝ)) =
        (((harmBoundsGo 200).1 + SCALE / 480000 : ℕ) : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) hsub_ok.1
    simp only [Nat.cast_add] at h1
    rw [h1]
  have hcast2 : ((gamma_hi : ℝ) + (log200_lo : ℝ) + ((SCALE / 400 : ℕ) : ℝ)) / (SCALE : ℝ) =
      (((harmBoundsGo 200).2 : ℝ) + (((SCALE + 479999) / 480000 : ℕ) : ℝ)) / (SCALE : ℝ) := by
    have h2 : (((gamma_hi + log200_lo + SCALE / 400 : ℕ) : ℝ)) =
        (((harmBoundsGo 200).2 + (SCALE + 479999) / 480000 : ℕ) : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) hsub_ok.2
    simp only [Nat.cast_add] at h2
    rw [h2]
  have h200a : 1 / (2 * ((200 : ℕ) : ℝ)) = 1 / 400 := by norm_num
  have h200b : 1 / (12 * ((200 : ℕ) : ℝ) ^ 2) = 1 / 480000 := by norm_num
  have h200c : 1 / (4 * ((200 : ℕ) : ℝ) ^ 4) = 1 / (4 * (200 : ℝ) ^ 4) := by norm_num
  rw [h200a, h200b, h200c] at hem
  constructor
  · have := hcast1; simp only [add_div] at this; linarith [hem.1, hh.1, hl.2, h400_hi, h480k_lo, h64_hi]
  · have := hcast2; simp only [add_div] at this; linarith [hem.2, hh.2, hl.1, h400_lo, h480k_hi]

-- 8c. Small primes (p < 32768)
def primes32k : List ℕ := 2 :: oddPrimesUpTo 32767

theorem primes32k_nodup : primes32k.Nodup := by
  have hp := (oddPrimesUpTo_props 32767 (by decide) (by decide))
  rw [primes32k, List.nodup_cons]
  refine ⟨?_, hp.2.2.imp fun h => ne_of_lt h⟩
  intro h2
  have := (hp.1 2 h2).1; omega

theorem mem_primes32k (p : ℕ) : p ∈ primes32k ↔ Nat.Prime p ∧ p < 32768 := by
  have hp := oddPrimesUpTo_props 32767 (by decide) (by decide)
  rw [primes32k, List.mem_cons]
  constructor
  · rintro (rfl | h)
    · exact ⟨by decide, by decide⟩
    · have := hp.1 p h; exact ⟨this.2.2.2, by omega⟩
  · rintro ⟨hpr, hlt⟩
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      have h3 : 3 ≤ p := by have := hpr.two_le; omega
      exact hp.2.1 p hpr h3 (by omega)

theorem sum_primes_lt_32k (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.range 32768).filter Nat.Prime, f p = (primes32k.map f).sum := by
  have hset : (Finset.range 32768).filter Nat.Prime = primes32k.toFinset := by
    ext p; simp [mem_primes32k]; tauto
  rw [hset, List.sum_toFinset _ primes32k_nodup]

def mOfPrime (p : ℕ) : ℕ :=
  if p < 20 then 12 else if p < 200 then 4 else 2

def smallLoop : List ℕ → Bool × ℕ × ℕ × ℕ × ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | [], acc => acc
  | p :: ps, (ok, sLo, sHi, nLo, nHi) =>
    let invLo := SCALE / p
    let invHi := (SCALE + p - 1) / p
    let lg := logRatBounds p (p - 1) (mOfPrime p)
    let nok := ok && decide (invHi ≤ lg.1 ∧ invLo ≤ lg.2)
    smallLoop ps (nok, sLo + invLo, sHi + invHi, nLo + (lg.1 - invHi), nHi + (lg.2 - invLo))

private theorem smallLoop_spec (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p)
    (ok : Bool) (sLo sHi nLo nHi : ℕ) :
    (smallLoop l (ok, sLo, sHi, nLo, nHi)).1 = true →
    ((smallLoop l (ok, sLo, sHi, nLo, nHi)).2.1 : ℝ) / (SCALE : ℝ) ≤ (sLo : ℝ) / (SCALE : ℝ) + (l.map (fun p : ℕ => (1 : ℝ) / (p : ℝ))).sum ∧
    (sHi : ℝ) / (SCALE : ℝ) + (l.map (fun p : ℕ => (1 : ℝ) / (p : ℝ))).sum ≤ ((smallLoop l (ok, sLo, sHi, nLo, nHi)).2.2.1 : ℝ) / (SCALE : ℝ) ∧
    ((smallLoop l (ok, sLo, sHi, nLo, nHi)).2.2.2.1 : ℝ) / (SCALE : ℝ) ≤ (nLo : ℝ) / (SCALE : ℝ) + (l.map negTerm).sum ∧
    (nHi : ℝ) / (SCALE : ℝ) + (l.map negTerm).sum ≤ ((smallLoop l (ok, sLo, sHi, nLo, nHi)).2.2.2.2 : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  have hok_mono : ∀ (ls : List ℕ) (b : Bool) (a1 a2 a3 a4 : ℕ),
      (smallLoop ls (b, a1, a2, a3, a4)).1 = true → b = true := by
    intro ls
    induction ls with
    | nil => intro b a1 a2 a3 a4 h; exact h
    | cons q qs ihq =>
      intro b a1 a2 a3 a4 h
      have := ihq _ _ _ _ _ h
      exact (Bool.and_eq_true _ _).mp this |>.1
  induction l generalizing ok sLo sHi nLo nHi with
  | nil => intro _; simp [smallLoop]
  | cons p ps ih =>
    intro hres_ok
    dsimp only [smallLoop] at hres_ok ⊢
    have hstep_ok := hok_mono ps _ _ _ _ _ hres_ok
    have hnu_p : (SCALE + p - 1) / p ≤ (logRatBounds p (p - 1) (mOfPrime p)).1 ∧
        SCALE / p ≤ (logRatBounds p (p - 1) (mOfPrime p)).2 := by
      have h2 := (Bool.and_eq_true _ _).mp hstep_ok |>.2
      exact decide_eq_true_eq.mp h2
    have hp2 : 2 ≤ p := hl p (by simp)
    have hpm1 : 0 < p - 1 := by omega
    have hgt : p - 1 < p := by omega
    have hm1 : 1 ≤ mOfPrime p := by unfold mOfPrime; split_ifs <;> omega
    have hlg := logRatBounds_spec hpm1 hgt hm1
    have hinv_lo : ((SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) ≤ 1 / (p : ℝ) := by
      rw [div_le_iff₀ hSpos]
      have := div_floor_le SCALE p (by omega)
      calc ((SCALE / p : ℕ) : ℝ) ≤ (SCALE : ℝ) / (p : ℝ) := this
        _ = 1 / (p : ℝ) * (SCALE : ℝ) := by ring
    have hinv_hi : 1 / (p : ℝ) ≤ (((SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      have := le_div_ceil SCALE p (by omega)
      calc 1 / (p : ℝ) * (SCALE : ℝ) = (SCALE : ℝ) / (p : ℝ) := by ring
        _ ≤ (((SCALE + p - 1) / p : ℕ) : ℝ) := this
    have hneg_lo : (((logRatBounds p (p - 1) (mOfPrime p)).1 - (SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) ≤ negTerm p := by
      rw [Nat.cast_sub hnu_p.1, sub_div, negTerm_eq hp2]
      linarith [hlg.1, hinv_hi]
    have hneg_hi : negTerm p ≤ (((logRatBounds p (p - 1) (mOfPrime p)).2 - SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [Nat.cast_sub hnu_p.2, sub_div, negTerm_eq hp2]
      linarith [hlg.2, hinv_lo]
    have hrec := ih (fun q hq => hl q (by simp [hq]))
      (ok && decide ((SCALE + p - 1) / p ≤ (logRatBounds p (p - 1) (mOfPrime p)).1 ∧
        SCALE / p ≤ (logRatBounds p (p - 1) (mOfPrime p)).2))
      (sLo + SCALE / p) (sHi + (SCALE + p - 1) / p)
      (nLo + ((logRatBounds p (p - 1) (mOfPrime p)).1 - (SCALE + p - 1) / p))
      (nHi + ((logRatBounds p (p - 1) (mOfPrime p)).2 - SCALE / p)) hres_ok
    simp only [List.map_cons, List.sum_cons]
    have hc1 : ((sLo + SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) = (sLo : ℝ) / (SCALE : ℝ) + ((SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    have hc2 : ((sHi + (SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) =
        (sHi : ℝ) / (SCALE : ℝ) + (((SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    have hc3 : ((nLo + ((logRatBounds p (p - 1) (mOfPrime p)).1 - (SCALE + p - 1) / p) : ℕ) : ℝ) / (SCALE : ℝ) =
        (nLo : ℝ) / (SCALE : ℝ) + (((logRatBounds p (p - 1) (mOfPrime p)).1 - (SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    have hc4 : ((nHi + ((logRatBounds p (p - 1) (mOfPrime p)).2 - SCALE / p) : ℕ) : ℝ) / (SCALE : ℝ) =
        (nHi : ℝ) / (SCALE : ℝ) + (((logRatBounds p (p - 1) (mOfPrime p)).2 - SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2, hc1, hc2, hc3, hc4, hinv_lo, hinv_hi, hneg_lo, hneg_hi]

def smallRes : Bool × ℕ × ℕ × ℕ × ℕ := smallLoop primes32k (true, 0, 0, 0, 0)

theorem smallRes_eq :
    smallRes = (true, 2603416618081863, 2603416618085373, 315717105152082, 315717105166636) := by
  decide +kernel

theorem smallRes_spec :
    (2603416618081863 : ℝ) / (SCALE : ℝ) ≤ primeRecipSum A0 ∧
    primeRecipSum A0 ≤ (2603416618085373 : ℝ) / (SCALE : ℝ) ∧
    (315717105152082 : ℝ) / (SCALE : ℝ) ≤ ∑ p ∈ (Finset.range A0).filter Nat.Prime, negTerm p ∧
    ∑ p ∈ (Finset.range A0).filter Nat.Prime, negTerm p ≤ (315717105166636 : ℝ) / (SCALE : ℝ) := by
  have hl : ∀ p ∈ primes32k, 2 ≤ p := fun p hp => ((mem_primes32k p).mp hp).1.two_le
  have hok : smallRes.1 = true := by rw [smallRes_eq]
  have h := smallLoop_spec primes32k hl true 0 0 0 0 hok
  have hdef : smallLoop primes32k (true, 0, 0, 0, 0) = smallRes := rfl
  rw [hdef, smallRes_eq] at h
  unfold primeRecipSum; dsimp only [A0]
  rw [sum_primes_lt_32k, sum_primes_lt_32k]
  simpa only [Nat.cast_zero, zero_div, zero_add, Nat.cast_ofNat] using h

-- 8d. Mid primes [32768, 16777216) for M via W_MID = 524288 (16 segs, binary-tree midTree!)
def W_MID : ℕ := 524288
def fullMaskMid : ℕ := halfMaskDef W_MID
def midPrimes : List ℕ := oddPrimesUpTo 4096
def midMasks : List (ℕ × ℕ) := midPrimes.map (fun d => (d, prepMask W_MID d))

def midTree (targetD : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | d, baseOdd, v =>
    if d ≤ targetD then
      let step := 1 <<< d
      let c := (unpack16 v d).1
      let a := 2 * baseOdd + 1
      let b := 2 * (baseOdd + step) - 1
      ((c * SCALE) / (2 * b * b),
       (c * SCALE + 2 * a * a - 1) / (2 * a * a) + (c * SCALE + 2 * a * a * a - 1) / (2 * a * a * a))
    else
      let half := 1 <<< (d - 1)
      let r1 := midTree targetD (d - 1) baseOdd (v &&& getHM d)
      let r2 := midTree targetD (d - 1) (baseOdd + half) (v >>> half)
      (r1.1 + r2.1, r1.2 + r2.2)

theorem midTree_spec (targetD : ℕ) (ht5 : 5 ≤ targetD) (ht12 : targetD ≤ 12) :
    ∀ (d baseOdd v : ℕ), targetD ≤ d → d ≤ 19 → 2 ≤ baseOdd →
      (∀ i < 2 ^ d, v.testBit i = true ↔ Nat.Prime (2 * (baseOdd + i) + 1)) →
      let res := midTree targetD d baseOdd v
      (res.1 : ℝ) / (SCALE : ℝ) ≤
        ∑ p ∈ (Finset.Ico (2 * baseOdd) (2 * (baseOdd + 2 ^ d))).filter Nat.Prime, negTerm p ∧
      ∑ p ∈ (Finset.Ico (2 * baseOdd) (2 * (baseOdd + 2 ^ d))).filter Nat.Prime, negTerm p ≤
        (res.2 : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  intro d
  induction d with
  | zero => intro baseOdd v htd; omega
  | succ d ih =>
    intro baseOdd v htd hd19 hbase hv
    rw [midTree]
    split_ifs with hle
    · have hdeq : d + 1 = targetD := by omega
      subst hdeq
      set h := 2 ^ (d + 1)
      have hsh : (1 <<< (d + 1) : ℕ) = h := shiftLeft_one_eq (d + 1)
      rw [hsh]
      have hsum := sum_filter_prime_Ico_even baseOdd h negTerm v hbase hv
      have hunp := unpack16_eq v (d + 1) ht5 ht12
      set c := (unpack16 v (d + 1)).1
      have hc_eq : (c : ℝ) = ∑ i ∈ range h, (bitVal v i : ℝ) := by
        have : c = ∑ i ∈ range h, bitVal v i := by rw [show c = (unpack16 v (d + 1)).1 from rfl, hunp]
        rw [this]; push_cast; rfl
      set a := 2 * baseOdd + 1
      set b := 2 * (baseOdd + h) - 1
      have hhpos : 0 < h := Nat.one_le_pow _ _ (by decide)
      have ha3 : 3 ≤ a := by dsimp only [a]; omega
      have hterm_lo : (c : ℝ) / (2 * (b : ℝ) ^ 2) ≤
          ∑ i ∈ range h, (bitVal v i : ℝ) * negTerm (2 * (baseOdd + i) + 1) := by
        rw [hc_eq, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < h := mem_range.mp hi
        have hp3 : 3 ≤ 2 * (baseOdd + i) + 1 := by omega
        have hple : ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (show 2 * (baseOdd + i) + 1 ≤ b by dsimp only [b]; omega)
        have hneg_lo := (negTerm_bounds_p hp3).1
        have hmono : 1 / (2 * (b : ℝ) ^ 2) ≤ 1 / (2 * ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hp_pos : (0 : ℝ) ≤ ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        have hbv : (0 : ℝ) ≤ (bitVal v i : ℝ) := by positivity
        calc (bitVal v i : ℝ) / (2 * (b : ℝ) ^ 2)
            = (bitVal v i : ℝ) * (1 / (2 * (b : ℝ) ^ 2)) := by ring
          _ ≤ (bitVal v i : ℝ) * negTerm (2 * (baseOdd + i) + 1) :=
              mul_le_mul_of_nonneg_left (le_trans hmono hneg_lo) hbv
      have hterm_hi : ∑ i ∈ range h, (bitVal v i : ℝ) * negTerm (2 * (baseOdd + i) + 1) ≤
          (c : ℝ) / (2 * (a : ℝ) ^ 2) + (c : ℝ) / (2 * (a : ℝ) ^ 3) := by
        rw [hc_eq, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hp3 : 3 ≤ 2 * (baseOdd + i) + 1 := by omega
        have hage : (a : ℝ) ≤ ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show a ≤ 2 * (baseOdd + i) + 1 by dsimp only [a]; omega)
        have hneg_hi := (negTerm_bounds_p hp3).2
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have hmono2 : 1 / (2 * ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * (a : ℝ) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_; nlinarith
        have hmono3 : 1 / (2 * ((2 * (baseOdd + i) + 1 : ℕ) : ℝ) ^ 3) ≤ 1 / (2 * (a : ℝ) ^ 3) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have := pow_le_pow_left₀ ha_pos.le hage 3; linarith
        have hbv : (0 : ℝ) ≤ (bitVal v i : ℝ) := by positivity
        calc (bitVal v i : ℝ) * negTerm (2 * (baseOdd + i) + 1)
            ≤ (bitVal v i : ℝ) * (1 / (2 * (a : ℝ) ^ 2) + 1 / (2 * (a : ℝ) ^ 3)) :=
              mul_le_mul_of_nonneg_left (by linarith) hbv
          _ = (bitVal v i : ℝ) / (2 * (a : ℝ) ^ 2) + (bitVal v i : ℝ) / (2 * (a : ℝ) ^ 3) := by ring
      have hfl_lo : ((c * SCALE / (2 * b * b) : ℕ) : ℝ) / (SCALE : ℝ) ≤ (c : ℝ) / (2 * (b : ℝ) ^ 2) := by
        rw [div_le_iff₀ hSpos]
        have hb_pos : 0 < b := by dsimp only [b]; omega
        have h1 := div_floor_le (c * SCALE) (2 * b * b) (by positivity)
        calc ((c * SCALE / (2 * b * b) : ℕ) : ℝ) ≤ ((c * SCALE : ℕ) : ℝ) / ((2 * b * b : ℕ) : ℝ) := h1
          _ = (c : ℝ) / (2 * (b : ℝ) ^ 2) * (SCALE : ℝ) := by push_cast; ring
      have hce_hi2 : (c : ℝ) / (2 * (a : ℝ) ^ 2) ≤ (((c * SCALE + 2 * a * a - 1) / (2 * a * a) : ℕ) : ℝ) / (SCALE : ℝ) := by
        rw [le_div_iff₀ hSpos]
        have h1 := le_div_ceil (c * SCALE) (2 * a * a) (by positivity)
        calc (c : ℝ) / (2 * (a : ℝ) ^ 2) * (SCALE : ℝ) = ((c * SCALE : ℕ) : ℝ) / ((2 * a * a : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (((c * SCALE + 2 * a * a - 1) / (2 * a * a) : ℕ) : ℝ) := h1
      have hce_hi3 : (c : ℝ) / (2 * (a : ℝ) ^ 3) ≤ (((c * SCALE + 2 * a * a * a - 1) / (2 * a * a * a) : ℕ) : ℝ) / (SCALE : ℝ) := by
        rw [le_div_iff₀ hSpos]
        have h1 := le_div_ceil (c * SCALE) (2 * a * a * a) (by positivity)
        calc (c : ℝ) / (2 * (a : ℝ) ^ 3) * (SCALE : ℝ) = ((c * SCALE : ℕ) : ℝ) / ((2 * a * a * a : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (((c * SCALE + 2 * a * a * a - 1) / (2 * a * a * a) : ℕ) : ℝ) := h1
      rw [hsum]
      constructor
      · exact le_trans hfl_lo hterm_lo
      · rw [Nat.cast_add, add_div]; linarith [hterm_hi, hce_hi2, hce_hi3]
    · simp only [Nat.add_sub_cancel]
      have hsh : (1 <<< d : ℕ) = 2 ^ d := shiftLeft_one_eq d
      rw [hsh]
      have hv1 : ∀ i < 2 ^ d, (v &&& getHM (d + 1)).testBit i = true ↔ Nat.Prime (2 * (baseOdd + i) + 1) := by
        intro i hi
        rw [Nat.testBit_and, getHM_testBit (d + 1) i (by omega) (by omega) (by simpa using hi), Bool.and_true]
        exact hv i (lt_trans hi (Nat.pow_lt_pow_right (by decide) (by omega)))
      have hv2 : ∀ i < 2 ^ d, (v >>> (2 ^ d)).testBit i = true ↔ Nat.Prime (2 * (baseOdd + 2 ^ d + i) + 1) := by
        intro i hi
        rw [Nat.testBit_shiftRight, Nat.add_assoc]
        exact hv (2 ^ d + i) (by rw [pow_succ]; omega)
      have hr1 := ih baseOdd (v &&& getHM (d + 1)) (by omega) (by omega) hbase hv1
      have hr2 := ih (baseOdd + 2 ^ d) (v >>> (2 ^ d)) (by omega) (by omega) (Nat.le_add_right_of_le hbase) hv2
      dsimp only at hr1 hr2
      have hsplit :
          ∑ p ∈ (Finset.Ico (2 * baseOdd) (2 * (baseOdd + 2 ^ (d + 1)))).filter Nat.Prime, negTerm p =
          ∑ p ∈ (Finset.Ico (2 * baseOdd) (2 * (baseOdd + 2 ^ d))).filter Nat.Prime, negTerm p +
          ∑ p ∈ (Finset.Ico (2 * (baseOdd + 2 ^ d)) (2 * (baseOdd + 2 ^ d + 2 ^ d))).filter Nat.Prime, negTerm p := by
        have heq : 2 * (baseOdd + 2 ^ (d + 1)) = 2 * (baseOdd + 2 ^ d + 2 ^ d) := by rw [pow_succ]; ring
        rw [heq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        symm
        have h2d0 : 0 ≤ 2 ^ d := Nat.zero_le _
        exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
      rw [hsplit]
      constructor
      · rw [Nat.cast_add, add_div]; linarith [hr1.1, hr2.1]
      · rw [Nat.cast_add, add_div]; linarith [hr1.2, hr2.2]

def midSeg (sIdx : ℕ) : ℕ × ℕ :=
  let v := sieveSegW W_MID fullMaskMid midMasks sIdx
  let baseOdd := sIdx * W_MID
  if sIdx = 0 then
    let r1 := midTree 6 14 16384 ((v >>> 16384) &&& hm15)
    let r2 := midTree 7 15 32768 ((v >>> 32768) &&& hm16)
    let r3 := midTree 7 16 65536 ((v >>> 65536) &&& hm17)
    let r4 := midTree 9 17 131072 ((v >>> 131072) &&& hm18)
    let r5 := midTree 9 18 262144 (v >>> 262144)
    (r1.1 + r2.1 + r3.1 + r4.1 + r5.1, r1.2 + r2.2 + r3.2 + r4.2 + r5.2)
  else
    midTree 11 19 baseOdd v

def midSegsGo : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | rem + 1, sIdx =>
    let r1 := midSeg sIdx
    let r2 := midSegsGo rem (sIdx + 1)
    (r1.1 + r2.1, r1.2 + r2.2)

def midRes : ℕ × ℕ := midSegsGo 16 0

theorem midRes_eq : midRes = (1341583124, 1348827464) := by
  decide +kernel

theorem midSegs_spec :
    (1341583124 : ℝ) / (SCALE : ℝ) ≤
      ∑ p ∈ (Finset.Ico 32768 16777216).filter Nat.Prime, negTerm p ∧
    ∑ p ∈ (Finset.Ico 32768 16777216).filter Nat.Prime, negTerm p ≤
      (1348827464 : ℝ) / (SCALE : ℝ) := by
  have hmp := oddPrimesUpTo_props 4096 (by decide) (by decide)
  have hodd : ∀ d ∈ midPrimes, 3 ≤ d ∧ Odd d := fun d hd => ⟨(hmp.1 d hd).1, (hmp.1 d hd).2.1⟩
  have hsorted : midPrimes.Pairwise (· < ·) := hmp.2.2
  have hseg_iff : ∀ (sIdx i : ℕ), sIdx < 16 → i < W_MID → 16384 ≤ sIdx * W_MID + i →
      ((sieveSegW W_MID fullMaskMid midMasks sIdx).testBit i = true ↔
        Nat.Prime (2 * (sIdx * W_MID + i) + 1)) := by
    intro sIdx i hs hi hbig
    refine sieveSegW_iff W_MID midPrimes sIdx i (by decide) hi hodd hsorted ?_ ?_
    · intro p hp h3 hsq
      have hle : p ≤ 4096 := by
        have hbound : (sIdx + 1) * (2 * W_MID) ≤ 16777216 := by dsimp [W_MID]; nlinarith
        nlinarith
      exact hmp.2.1 p hp h3 hle
    · intro d hd
      have := (hmp.1 d hd).2.2.1
      omega
  have hseg_spec : ∀ sIdx, 1 ≤ sIdx → sIdx < 16 →
      ((midSeg sIdx).1 : ℝ) / (SCALE : ℝ) ≤
        ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + 1) * (2 * W_MID))).filter Nat.Prime, negTerm p ∧
      ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + 1) * (2 * W_MID))).filter Nat.Prime, negTerm p ≤
        ((midSeg sIdx).2 : ℝ) / (SCALE : ℝ) := by
    intro sIdx hs1 hs16
    have hne0 : sIdx ≠ 0 := by omega
    dsimp only [midSeg]
    simp only [hne0, ↓reduceIte]
    have ht := midTree_spec 11 (by decide) (by decide) 19 (sIdx * W_MID)
      (sieveSegW W_MID fullMaskMid midMasks sIdx) (by decide) (by decide) (by dsimp [W_MID]; nlinarith)
      (fun i hi => hseg_iff sIdx i hs16 (by dsimp [W_MID]; omega) (by dsimp [W_MID]; nlinarith))
    have heq1 : 2 * (sIdx * W_MID) = sIdx * (2 * W_MID) := by ring
    have heq2 : 2 * (sIdx * W_MID + 2 ^ 19) = (sIdx + 1) * (2 * W_MID) := by dsimp [W_MID]; ring
    rw [heq1, heq2] at ht
    exact ht
  have hloop : ∀ (rem sIdx : ℕ), 1 ≤ sIdx → sIdx + rem ≤ 16 →
      ((midSegsGo rem sIdx).1 : ℝ) / (SCALE : ℝ) ≤
        ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + rem) * (2 * W_MID))).filter Nat.Prime, negTerm p ∧
      ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + rem) * (2 * W_MID))).filter Nat.Prime, negTerm p ≤
        ((midSegsGo rem sIdx).2 : ℝ) / (SCALE : ℝ) := by
    intro rem
    induction rem with
    | zero => intro sIdx _ _; simp [midSegsGo]
    | succ rem ih =>
      intro sIdx hs1 hsle
      dsimp only [midSegsGo]
      have h1 := hseg_spec sIdx hs1 (by omega)
      have h2 := ih (sIdx + 1) (by omega) (by omega)
      have hsplit :
          ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + (rem + 1)) * (2 * W_MID))).filter Nat.Prime, negTerm p =
          ∑ p ∈ (Finset.Ico (sIdx * (2 * W_MID)) ((sIdx + 1) * (2 * W_MID))).filter Nat.Prime, negTerm p +
          ∑ p ∈ (Finset.Ico ((sIdx + 1) * (2 * W_MID)) ((sIdx + 1 + rem) * (2 * W_MID))).filter Nat.Prime, negTerm p := by
        have heq : sIdx + (rem + 1) = sIdx + 1 + rem := by omega
        rw [heq, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
        symm
        exact Finset.sum_Ico_consecutive _ (by nlinarith) (by nlinarith)
      rw [hsplit]
      constructor
      · rw [Nat.cast_add, add_div]; linarith [h1.1, h2.1]
      · rw [Nat.cast_add, add_div]; linarith [h1.2, h2.2]
  have hseg0_spec :
      ((midSeg 0).1 : ℝ) / (SCALE : ℝ) ≤
        ∑ p ∈ (Finset.Ico 32768 (1 * (2 * W_MID))).filter Nat.Prime, negTerm p ∧
      ∑ p ∈ (Finset.Ico 32768 (1 * (2 * W_MID))).filter Nat.Prime, negTerm p ≤
        ((midSeg 0).2 : ℝ) / (SCALE : ℝ) := by
    dsimp only [midSeg]
    simp only [↓reduceIte]
    set v := sieveSegW W_MID fullMaskMid midMasks 0
    have hv0 : ∀ i < W_MID, 16384 ≤ i → (v.testBit i = true ↔ Nat.Prime (2 * i + 1)) := by
      intro i hi hbig
      simpa only [Nat.zero_mul, Nat.zero_add] using hseg_iff 0 i (by decide) hi (by omega)
    have hblk : ∀ (tD d off : ℕ), 5 ≤ tD → tD ≤ 12 → tD ≤ d → d ≤ 18 → off = 2 ^ d →
        ∀ w, (∀ i < 2 ^ d, w.testBit i = true ↔ Nat.Prime (2 * (off + i) + 1)) →
        ((midTree tD d off w).1 : ℝ) / (SCALE : ℝ) ≤
          ∑ p ∈ (Finset.Ico (2 * off) (2 * (off + 2 ^ d))).filter Nat.Prime, negTerm p ∧
        ∑ p ∈ (Finset.Ico (2 * off) (2 * (off + 2 ^ d))).filter Nat.Prime, negTerm p ≤
          ((midTree tD d off w).2 : ℝ) / (SCALE : ℝ) := by
      intro tD d off ht5 ht12 htd hd18 hoff w hw
      have h2 : 2 ≤ off := by rw [hoff]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      exact midTree_spec tD ht5 ht12 d off w htd (by omega) h2 hw
    have hb1 := hblk 6 14 16384 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((v >>> 16384) &&& hm15) (fun i hi => by
        rw [Nat.testBit_and, show hm15.testBit i = true from halfMaskDef_testBit 16384 i (by omega), Bool.and_true, Nat.testBit_shiftRight]
        exact hv0 (16384 + i) (by dsimp [W_MID]; omega) (by omega))
    have hb2 := hblk 7 15 32768 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((v >>> 32768) &&& hm16) (fun i hi => by
        rw [Nat.testBit_and, show hm16.testBit i = true from halfMaskDef_testBit 32768 i (by omega), Bool.and_true, Nat.testBit_shiftRight]
        exact hv0 (32768 + i) (by dsimp [W_MID]; omega) (by omega))
    have hb3 := hblk 7 16 65536 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((v >>> 65536) &&& hm17) (fun i hi => by
        rw [Nat.testBit_and, show hm17.testBit i = true from halfMaskDef_testBit 65536 i (by omega), Bool.and_true, Nat.testBit_shiftRight]
        exact hv0 (65536 + i) (by dsimp [W_MID]; omega) (by omega))
    have hb4 := hblk 9 17 131072 (by decide) (by decide) (by decide) (by decide) (by decide)
      ((v >>> 131072) &&& hm18) (fun i hi => by
        rw [Nat.testBit_and, show hm18.testBit i = true from halfMaskDef_testBit 131072 i (by omega), Bool.and_true, Nat.testBit_shiftRight]
        exact hv0 (131072 + i) (by dsimp [W_MID]; omega) (by omega))
    have hb5 := hblk 9 18 262144 (by decide) (by decide) (by decide) (by decide) (by decide)
      (v >>> 262144) (fun i hi => by
        rw [Nat.testBit_shiftRight]
        exact hv0 (262144 + i) (by dsimp [W_MID]; omega) (by omega))
    have hsplit5 :
        ∑ p ∈ (Finset.Ico 32768 (1 * (2 * W_MID))).filter Nat.Prime, negTerm p =
        ∑ p ∈ (Finset.Ico (2 * 16384) (2 * (16384 + 2 ^ 14))).filter Nat.Prime, negTerm p +
        ∑ p ∈ (Finset.Ico (2 * 32768) (2 * (32768 + 2 ^ 15))).filter Nat.Prime, negTerm p +
        ∑ p ∈ (Finset.Ico (2 * 65536) (2 * (65536 + 2 ^ 16))).filter Nat.Prime, negTerm p +
        ∑ p ∈ (Finset.Ico (2 * 131072) (2 * (131072 + 2 ^ 17))).filter Nat.Prime, negTerm p +
        ∑ p ∈ (Finset.Ico (2 * 262144) (2 * (262144 + 2 ^ 18))).filter Nat.Prime, negTerm p := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
        Finset.sum_filter, Finset.sum_filter]
      have h12 := Finset.sum_Ico_consecutive (fun p => if Nat.Prime p then negTerm p else 0)
        (m := 32768) (n := 65536) (k := 131072) (by decide) (by decide)
      have h13 := Finset.sum_Ico_consecutive (fun p => if Nat.Prime p then negTerm p else 0)
        (m := 32768) (n := 131072) (k := 262144) (by decide) (by decide)
      have h14 := Finset.sum_Ico_consecutive (fun p => if Nat.Prime p then negTerm p else 0)
        (m := 32768) (n := 262144) (k := 524288) (by decide) (by decide)
      have h15 := Finset.sum_Ico_consecutive (fun p => if Nat.Prime p then negTerm p else 0)
        (m := 32768) (n := 524288) (k := 1048576) (by decide) (by decide)
      have heq0 : 1 * (2 * W_MID) = 1048576 := by decide
      rw [heq0]
      norm_num at h12 h13 h14 h15 ⊢
      linarith
    rw [hsplit5]
    constructor
    · simp only [Nat.cast_add, add_div]; linarith [hb1.1, hb2.1, hb3.1, hb4.1, hb5.1]
    · simp only [Nat.cast_add, add_div]; linarith [hb1.2, hb2.2, hb3.2, hb4.2, hb5.2]
  have hrest := hloop 15 1 (by decide) (by decide)
  have heq_end : (1 + 15) * (2 * W_MID) = 16777216 := by decide
  rw [heq_end] at hrest
  have hsplit_all :
      ∑ p ∈ (Finset.Ico 32768 16777216).filter Nat.Prime, negTerm p =
      ∑ p ∈ (Finset.Ico 32768 (1 * (2 * W_MID))).filter Nat.Prime, negTerm p +
      ∑ p ∈ (Finset.Ico (1 * (2 * W_MID)) 16777216).filter Nat.Prime, negTerm p := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    symm
    exact Finset.sum_Ico_consecutive _ (by dsimp [W_MID]; decide) (by dsimp [W_MID]; decide)
  have hmr : midRes = ((midSeg 0).1 + (midSegsGo 15 1).1, (midSeg 0).2 + (midSegsGo 15 1).2) := rfl
  have hmr1 : (midSeg 0).1 + (midSegsGo 15 1).1 = 1341583124 := by
    have := congrArg Prod.fst (hmr.symm.trans midRes_eq); exact this
  have hmr2 : (midSeg 0).2 + (midSegsGo 15 1).2 = 1348827464 := by
    have := congrArg Prod.snd (hmr.symm.trans midRes_eq); exact this
  have hmr1R : ((midSeg 0).1 : ℝ) + ((midSegsGo 15 1).1 : ℝ) = 1341583124 := by exact_mod_cast hmr1
  have hmr2R : ((midSeg 0).2 : ℝ) + ((midSegsGo 15 1).2 : ℝ) = 1348827464 := by exact_mod_cast hmr2
  rw [hsplit_all]
  constructor
  · have hsum : (1341583124 : ℝ) / (SCALE : ℝ) = ((midSeg 0).1 : ℝ) / (SCALE : ℝ) + ((midSegsGo 15 1).1 : ℝ) / (SCALE : ℝ) := by
      rw [← add_div, hmr1R]
    linarith [hseg0_spec.1, hrest.1, hsum]
  · have hsum : (1348827464 : ℝ) / (SCALE : ℝ) = ((midSeg 0).2 : ℝ) / (SCALE : ℝ) + ((midSegsGo 15 1).2 : ℝ) / (SCALE : ℝ) := by
      rw [← add_div, hmr2R]
    linarith [hseg0_spec.2, hrest.2, hsum]

-- 8e. Tail primes (p >= 16777216) via 6k +/- 1 telescoping!
def K0 : ℕ := 2796202
def neg_tail_hi : ℕ := (500001 * SCALE + 18000000 * (K0 - 1) - 1) / (18000000 * (K0 - 1))

private theorem prime_ge5_mod6 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    HMod.hMod p 6 = 1 ∨ HMod.hMod p 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h1 <;> omega
  have h3 : ¬ 3 ∣ p := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h1 <;> omega
  have hr : HMod.hMod p 6 < 6 := Nat.mod_lt p (by decide)
  have hdiv := Nat.div_add_mod p 6
  have hne0 : HMod.hMod p 6 ≠ 0 := fun h => h2 ⟨3 * (p / 6), by omega⟩
  have hne2 : HMod.hMod p 6 ≠ 2 := fun h => h2 ⟨3 * (p / 6) + 1, by omega⟩
  have hne3 : HMod.hMod p 6 ≠ 3 := fun h => h3 ⟨2 * (p / 6) + 1, by omega⟩
  have hne4 : HMod.hMod p 6 ≠ 4 := fun h => h2 ⟨3 * (p / 6) + 2, by omega⟩
  omega

private theorem telescope_inv_sum (a n : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Ico a (a + n), ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
      1 / ((a - 1 : ℕ) : ℝ) - 1 / ((a + n - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq : a + (n + 1) = (a + n) + 1 := by omega
    rw [heq, Finset.sum_Ico_succ_top (by omega), ih]
    have hsub : a + n + 1 - 1 = a + n := by omega
    rw [hsub]; ring

private theorem negTerm_tail_bound_of (S16 : Finset Nat.Primes)
    (hS16_iff : ∀ p : Nat.Primes, p ∈ S16 ↔ p.val < 16777216) :
    0 ≤ ∑' (p : {p : Nat.Primes // p ∉ S16}), negTerm p.val.val ∧
    ∑' (p : {p : Nat.Primes // p ∉ S16}), negTerm p.val.val ≤ (neg_tail_hi : ℝ) / (SCALE : ℝ) := by
  have hnonneg : ∀ p : {p : Nat.Primes // p ∉ S16}, 0 ≤ negTerm p.val.val := by
    intro p
    have hge : 16777216 ≤ p.val.val := by
      have := mt (hS16_iff p.val).mpr p.prop; omega
    exact le_trans (by positivity) (negTerm_bounds_p (by omega)).1
  have hs_sub : Summable (fun p : {p : Nat.Primes // p ∉ S16} => negTerm p.val.val) :=
    summable_negTerm.subtype _
  constructor
  · exact tsum_nonneg hnonneg
  · have hbound_real : (500001 : ℝ) / (18000000 * ((K0 - 1 : ℕ) : ℝ)) ≤ (neg_tail_hi : ℝ) / (SCALE : ℝ) := by
      have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
      rw [le_div_iff₀ hSpos]
      have hce := le_div_ceil (500001 * SCALE) (18000000 * (K0 - 1)) (by dsimp [K0]; decide)
      calc (500001 : ℝ) / (18000000 * ((K0 - 1 : ℕ) : ℝ)) * (SCALE : ℝ)
          = ((500001 * SCALE : ℕ) : ℝ) / ((18000000 * (K0 - 1) : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (neg_tail_hi : ℝ) := hce
    refine le_trans ?_ hbound_real
    refine le_of_tendsto hs_sub.hasSum (Filter.Eventually.of_forall fun F => ?_)
    let M : ℕ := F.sup (fun p => (p.val.val + 1) / 6) + K0 + 1
    let g : ℕ → ℝ := fun n => if 16777216 ≤ n then (500001 : ℝ) / (1000000 * (n : ℝ) ^ 2) else 0
    have hF_inj : ∀ x ∈ F, ∀ y ∈ F, x.val.val = y.val.val → x = y := fun x _ y _ h => Subtype.ext (Subtype.ext h)
    have hstep1 : ∑ p ∈ F, negTerm p.val.val ≤ ∑ n ∈ F.image (fun p => p.val.val), g n := by
      rw [Finset.sum_image hF_inj]
      refine Finset.sum_le_sum fun p _ => ?_
      have hge : 16777216 ≤ p.val.val := by
        have := mt (hS16_iff p.val).mpr p.prop; omega
      simp only [g, hge, ↓reduceIte]
      have hnt := (negTerm_bounds_p (by omega : 3 ≤ p.val.val)).2
      have hp_pos : (0 : ℝ) < (p.val.val : ℝ) := by exact_mod_cast (by omega : 0 < p.val.val)
      have hp_big : (500000 : ℝ) ≤ (p.val.val : ℝ) := by exact_mod_cast (by omega : 500000 ≤ p.val.val)
      have hcube : 1 / (2 * (p.val.val : ℝ) ^ 3) ≤ 1 / (1000000 * (p.val.val : ℝ) ^ 2) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [sq_pos_of_pos hp_pos]
      have hsum_eq : 1 / (2 * (p.val.val : ℝ) ^ 2) + 1 / (1000000 * (p.val.val : ℝ) ^ 2) =
          500001 / (1000000 * (p.val.val : ℝ) ^ 2) := by ring
      linarith
    let S6 : Finset ℕ := (Finset.Ico K0 M).biUnion (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ))
    have hsub_S6 : F.image (fun p => p.val.val) ⊆ S6 := by
      refine Finset.image_subset_iff.mpr fun p hpF => ?_
      have hge : 16777216 ≤ p.val.val := by
        have := mt (hS16_iff p.val).mpr p.prop; omega
      have hmod := prime_ge5_mod6 p.val.prop (by omega)
      have hdiv := Nat.div_add_mod p.val.val 6
      have hsup : (p.val.val + 1) / 6 ≤ F.sup (fun q => (q.val.val + 1) / 6) :=
        Finset.le_sup (f := fun q => (q.val.val + 1) / 6) hpF
      simp only [S6, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
      have hM_def : M = F.sup (fun p => (p.val.val + 1) / 6) + K0 + 1 := rfl
      have hK0_def : K0 = 2796202 := rfl
      rcases hmod with h1 | h5
      · refine ⟨p.val.val / 6, ⟨by omega, by omega⟩, Or.inr (by omega)⟩
      · refine ⟨p.val.val / 6 + 1, ⟨by omega, by omega⟩, Or.inl (by omega)⟩
    have hstep2 : ∑ n ∈ F.image (fun p => p.val.val), g n ≤ ∑ n ∈ S6, g n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_S6 (fun n _ _ => by dsimp only [g]; split_ifs <;> positivity)
    have hstep3 : ∑ n ∈ S6, g n ≤
        ∑ k ∈ Finset.Ico K0 M, (500001 : ℝ) / 18000000 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      have hbiu : ∀ (T : Finset ℕ) (f : ℕ → Finset ℕ),
          ∑ n ∈ T.biUnion f, g n ≤ ∑ k ∈ T, ∑ n ∈ f k, g n := by
        intro T f
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := f a) (s₂ := T.biUnion f) (f := g)
          have hnn : 0 ≤ ∑ n ∈ f a ∩ T.biUnion f, g n :=
            Finset.sum_nonneg fun n _ => by dsimp only [g]; split_ifs <;> positivity
          linarith
      refine le_trans (hbiu (Finset.Ico K0 M) (fun k => ({6 * k - 1, 6 * k + 1} : Finset ℕ))) ?_
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ge : K0 ≤ k := (Finset.mem_Ico.mp hk).1
      have hk2 : 2 ≤ k := by dsimp [K0] at hk_ge; omega
      have hne : 6 * k - 1 ≠ 6 * k + 1 := by omega
      rw [Finset.sum_pair hne]
      have hg_le : ∀ n : ℕ, g n ≤ 500001 / (1000000 * (n : ℝ) ^ 2) := fun n => by
        dsimp only [g]; split_ifs
        · exact le_rfl
        · positivity
      have h1 : g (6 * k - 1) ≤ 500001 / (1000000 * ((6 * k - 1 : ℕ) : ℝ) ^ 2) := hg_le _
      have h2 : g (6 * k + 1) ≤ 500001 / (1000000 * ((6 * k + 1 : ℕ) : ℝ) ^ 2) := hg_le _
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
      have h6m_cast : ((6 * k - 1 : ℕ) : ℝ) = 6 * (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h6p_cast : ((6 * k + 1 : ℕ) : ℝ) = 6 * (k : ℝ) + 1 := by push_cast; ring
      have hsq1 : 36 * ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ ((6 * k - 1 : ℕ) : ℝ) ^ 2 := by
        rw [hkm1_cast, h6m_cast]
        have : (6 * (k : ℝ) - 1) ^ 2 - 36 * ((k : ℝ) - 1) * (k : ℝ) = 24 * (k : ℝ) + 1 := by ring
        linarith
      have hsq2 : 36 * ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ ((6 * k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [hkm1_cast, h6p_cast]
        have : (6 * (k : ℝ) + 1) ^ 2 - 36 * ((k : ℝ) - 1) * (k : ℝ) = 48 * (k : ℝ) + 1 := by ring
        linarith
      have hb1 : 500001 / (1000000 * ((6 * k - 1 : ℕ) : ℝ) ^ 2) ≤
          500001 / (36000000 * ((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_; linarith
      have hb2 : 500001 / (1000000 * ((6 * k + 1 : ℕ) : ℝ) ^ 2) ≤
          500001 / (36000000 * ((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_; linarith
      have hdiff_eq : (500001 : ℝ) / 18000000 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          500001 / (36000000 * ((k - 1 : ℕ) : ℝ) * (k : ℝ)) +
          500001 / (36000000 * ((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        field_simp [hk_pos.ne', hkm1_pos.ne']
        rw [hkm1_cast]; ring
      linarith
    have hstep4 : ∑ k ∈ Finset.Ico K0 M, (500001 : ℝ) / 18000000 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
        500001 / (18000000 * ((K0 - 1 : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum]
      have hM_def : M = F.sup (fun p => (p.val.val + 1) / 6) + K0 + 1 := rfl
      have hMeq : M = K0 + (M - K0) := by omega
      rw [hMeq, telescope_inv_sum K0 (M - K0) (by dsimp [K0]; decide)]
      have hpos : (0 : ℝ) ≤ 1 / ((K0 + (M - K0) - 1 : ℕ) : ℝ) := by positivity
      have hmul_nn : (0 : ℝ) ≤ (500001 : ℝ) / 18000000 * (1 / ((K0 + (M - K0) - 1 : ℕ) : ℝ)) :=
        mul_nonneg (by norm_num) hpos
      have heq : (500001 : ℝ) / 18000000 * (1 / ((K0 - 1 : ℕ) : ℝ)) =
          500001 / (18000000 * ((K0 - 1 : ℕ) : ℝ)) := by ring
      have hsub_mul : (500001 : ℝ) / 18000000 * (1 / ((K0 - 1 : ℕ) : ℝ) - 1 / ((K0 + (M - K0) - 1 : ℕ) : ℝ)) =
          500001 / (18000000 * ((K0 - 1 : ℕ) : ℝ)) -
          (500001 : ℝ) / 18000000 * (1 / ((K0 + (M - K0) - 1 : ℕ) : ℝ)) := by ring
      linarith
    linarith

theorem negTerm_tail_bound :
    let S16 : Finset Nat.Primes :=
      ((Finset.range 16777216).filter Nat.Prime).attach.map
        ⟨fun (x : {n // n ∈ (Finset.range 16777216).filter Nat.Prime}) =>
          (⟨x.val, (Finset.mem_filter.mp x.prop).2⟩ : Nat.Primes),
         fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
    0 ≤ ∑' (p : {p : Nat.Primes // p ∉ S16}), negTerm p.val.val ∧
    ∑' (p : {p : Nat.Primes // p ∉ S16}), negTerm p.val.val ≤ (neg_tail_hi : ℝ) / (SCALE : ℝ) := by
  intro S16
  have hS16_iff : ∀ p : Nat.Primes, p ∈ S16 ↔ p.val < 16777216 := by
    intro p
    simp only [S16, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, h⟩
      have hval : a = p.val := congrArg Subtype.val h
      rw [← hval]
      exact Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    · intro hlt
      exact ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, p.prop⟩, Subtype.ext rfl⟩
  exact negTerm_tail_bound_of S16 hS16_iff

-- 8f. Concrete certified constants for M and initial state at A0 = 32768!
def M_lo_val : ℕ := 261497200822026
def M_hi_val : ℕ := 261497218171694

theorem M_bounds :
    (M_lo_val : ℝ) / (SCALE : ℝ) ≤ M_const ∧ M_const ≤ (M_hi_val : ℝ) / (SCALE : ℝ) := by
  let S16 : Finset Nat.Primes :=
    ((Finset.range 16777216).filter Nat.Prime).attach.map
      ⟨fun (x : {n // n ∈ (Finset.range 16777216).filter Nat.Prime}) =>
        (⟨x.val, (Finset.mem_filter.mp x.prop).2⟩ : Nat.Primes),
       fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => p.val) h)⟩
  have htsum_split : ∑' (p : Nat.Primes), negTerm p.val =
      (∑ p ∈ S16, negTerm p.val) + ∑' (p : {p : Nat.Primes // p ∉ S16}), negTerm p.val.val := by
    exact (summable_negTerm.sum_add_tsum_compl (s := S16)).symm
  have hS16_sum : ∑ p ∈ S16, negTerm p.val =
      ∑ p ∈ (Finset.range 16777216).filter Nat.Prime, negTerm p := by
    dsimp only [S16]
    rw [Finset.sum_map]
    change ∑ x ∈ ((Finset.range 16777216).filter Nat.Prime).attach, negTerm x.val = _
    exact Finset.sum_attach ((Finset.range 16777216).filter Nat.Prime) negTerm
  have h16_split : ∑ p ∈ (Finset.range 16777216).filter Nat.Prime, negTerm p =
      (∑ p ∈ (Finset.range A0).filter Nat.Prime, negTerm p) +
      (∑ p ∈ (Finset.Ico A0 16777216).filter Nat.Prime, negTerm p) := by
    have h1 : Finset.range 16777216 = Finset.Ico 0 16777216 := (Nat.Ico_zero_eq_range _).symm
    have h2 : Finset.range A0 = Finset.Ico 0 A0 := (Nat.Ico_zero_eq_range _).symm
    rw [h1, h2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    symm
    exact Finset.sum_Ico_consecutive _ (by dsimp [A0]; decide) (by dsimp [A0]; decide)
  have hg := gamma_bounds
  have hs := smallRes_spec
  have hm := midSegs_spec
  have ht := negTerm_tail_bound
  dsimp only at ht
  have hnat_ok :
      M_lo_val + 315717105166636 + 1348827464 + neg_tail_hi ≤ gamma_lo ∧
      gamma_hi ≤ M_hi_val + 315717105152082 + 1341583124 := by
    decide +kernel
  have hr1 : ((M_lo_val : ℝ) + (315717105166636 : ℝ) + (1348827464 : ℝ) + (neg_tail_hi : ℝ)) / (SCALE : ℝ) ≤
      (gamma_lo : ℝ) / (SCALE : ℝ) := by
    have h1 : (((M_lo_val + 315717105166636 + 1348827464 + neg_tail_hi : ℕ) : ℝ)) ≤ (gamma_lo : ℝ) :=
      Nat.cast_le.mpr hnat_ok.1
    simp only [Nat.cast_add, Nat.cast_ofNat] at h1
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hr2 : (gamma_hi : ℝ) / (SCALE : ℝ) ≤
      ((M_hi_val : ℝ) + (315717105152082 : ℝ) + (1341583124 : ℝ)) / (SCALE : ℝ) := by
    have h2 : (gamma_hi : ℝ) ≤ (((M_hi_val + 315717105152082 + 1341583124 : ℕ) : ℝ)) :=
      Nat.cast_le.mpr hnat_ok.2
    simp only [Nat.cast_add, Nat.cast_ofNat] at h2
    exact div_le_div_of_nonneg_right h2 (by positivity)
  simp only [add_div] at hr1 hr2
  rw [M_const_eq, htsum_split, hS16_sum, h16_split]
  dsimp only [A0] at hs hm ⊢
  constructor <;> linarith [hg.1, hg.2, hs.2.2.1, hs.2.2.2, hm.1, hm.2, ht.1, ht.2, hr1, hr2]


-- ============================================================
-- 8g. Bridge from A0 = 32768 to A0_210 = 33600 = 210 * 160 (86 primes!)
-- ============================================================

def A0_210 : ℕ := 33600

def bridge33k : List ℕ :=
  [
   32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831, 32833, 32839, 32843, 32869, 32887, 32909, 32911, 32917, 32933, 32939,
   32941, 32957, 32969, 32971, 32983, 32987, 32993, 32999, 33013, 33023, 33029, 33037, 33049, 33053, 33071, 33073, 33083, 33091,
   33107, 33113, 33119, 33149, 33151, 33161, 33179, 33181, 33191, 33199, 33203, 33211, 33223, 33247, 33287, 33289, 33301, 33311,
   33317, 33329, 33331, 33343, 33347, 33349, 33353, 33359, 33377, 33391, 33403, 33409, 33413, 33427, 33457, 33461, 33469, 33479,
   33487, 33493, 33503, 33521, 33529, 33533, 33547, 33563, 33569, 33577, 33581, 33587, 33589, 33599
  ]

theorem bridge33k_sorted : bridge33k.Pairwise (· < ·) := by
  decide +kernel

theorem bridge33k_all_check :
    bridge33k.all (fun p =>
      decide (32768 ≤ p ∧ p < 33600 ∧ HMod.hMod p 2 = 1 ∧
        tinyPrimes.all (fun d => decide (HMod.hMod p d ≠ 0)))) = true := by
  decide +kernel

theorem bridge33k_all_prime (p : ℕ) (hp : p ∈ bridge33k) :
    32768 ≤ p ∧ p < 33600 ∧ Nat.Prime p := by
  have h := decide_eq_true_eq.mp ((List.all_eq_true.mp bridge33k_all_check) p hp)
  refine ⟨h.1, h.2.1, ?_⟩
  by_contra hnp
  have hn1 : p ≠ 1 := by omega
  have hmin_p : p.minFac.Prime := Nat.minFac_prime hn1
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmin_sq : p.minFac * p.minFac ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmin_ne2 : p.minFac ≠ 2 := fun h2 => by rw [h2] at hmin_dvd; omega
  have hmin_ge3 : 3 ≤ p.minFac := by have := hmin_p.two_le; omega
  have hmin_le : p.minFac ≤ 185 := by
    by_contra hgt; push Not at hgt
    have : 186 * 186 ≤ p.minFac * p.minFac := Nat.mul_le_mul hgt hgt
    omega
  have hmem : p.minFac ∈ tinyPrimes := tinyPrimes_complete p.minFac hmin_p hmin_ge3 hmin_le
  have hnd := decide_eq_true_eq.mp ((List.all_eq_true.mp h.2.2.2) p.minFac hmem)
  exact hnd (Nat.mod_eq_zero_of_dvd hmin_dvd)

theorem bridge33k_complete_check :
    (List.range 832).all (fun i =>
      decide ((32768 + i) ∈ bridge33k ∨ HMod.hMod (32768 + i) 2 = 0 ∨
        tinyPrimes.any (fun d => Nat.beq (HMod.hMod (32768 + i) d) 0))) = true := by
  decide +kernel

theorem bridge33k_toFinset :
    (Finset.Ico 32768 33600).filter Nat.Prime = bridge33k.toFinset := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hmem := (List.all_eq_true.mp bridge33k_complete_check) (p - 32768) (List.mem_range.mpr (by omega))
    have hadd : 32768 + (p - 32768) = p := by omega
    rw [hadd, decide_eq_true_eq] at hmem
    rcases hmem with hin | heven | hdiv
    · exact hin
    · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero heven) with h | h <;> omega
    · rw [List.any_eq_true] at hdiv
      obtain ⟨d, hd_mem, hd_beq⟩ := hdiv
      have hd_mod : HMod.hMod p d = 0 := Nat.beq_eq.mp hd_beq
      have hd_spec := (List.all_eq_true.mp tinyPrimes_spec) d hd_mem
      rw [decide_eq_true_eq] at hd_spec
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_mod) with h | h <;> omega
  · intro hin
    have h := bridge33k_all_prime p hin
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

def bridgeLoop : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], acc => acc
  | p :: ps, (lo, hi) => bridgeLoop ps (lo + SCALE / p, hi + (SCALE + p - 1) / p)

theorem bridgeLoop_spec (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) (lo hi : ℕ) :
    ((bridgeLoop l (lo, hi)).1 : ℝ) / (SCALE : ℝ) ≤
      (lo : ℝ) / (SCALE : ℝ) + (l.map (fun p : ℕ => (1 : ℝ) / (p : ℝ))).sum ∧
    (hi : ℝ) / (SCALE : ℝ) + (l.map (fun p : ℕ => (1 : ℝ) / (p : ℝ))).sum ≤
      ((bridgeLoop l (lo, hi)).2 : ℝ) / (SCALE : ℝ) := by
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  induction l generalizing lo hi with
  | nil => simp [bridgeLoop]
  | cons p ps ih =>
    dsimp only [bridgeLoop]
    have hp2 : 2 ≤ p := hl p (by simp)
    have hinv_lo : ((SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) ≤ 1 / (p : ℝ) := by
      rw [div_le_iff₀ hSpos]
      calc ((SCALE / p : ℕ) : ℝ) ≤ (SCALE : ℝ) / (p : ℝ) := div_floor_le SCALE p (by omega)
        _ = 1 / (p : ℝ) * (SCALE : ℝ) := by ring
    have hinv_hi : 1 / (p : ℝ) ≤ (((SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      calc 1 / (p : ℝ) * (SCALE : ℝ) = (SCALE : ℝ) / (p : ℝ) := by ring
        _ ≤ (((SCALE + p - 1) / p : ℕ) : ℝ) := le_div_ceil SCALE p (by omega)
    have hrec := ih (fun q hq => hl q (by simp [hq])) (lo + SCALE / p) (hi + (SCALE + p - 1) / p)
    simp only [List.map_cons, List.sum_cons]
    have hc1 : ((lo + SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) = (lo : ℝ) / (SCALE : ℝ) + ((SCALE / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    have hc2 : ((hi + (SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) =
        (hi : ℝ) / (SCALE : ℝ) + (((SCALE + p - 1) / p : ℕ) : ℝ) / (SCALE : ℝ) := by
      push_cast; rw [add_div]
    constructor <;> linarith [hrec.1, hrec.2, hc1, hc2, hinv_lo, hinv_hi]

theorem bridgeSum_eq : bridgeLoop bridge33k (0, 0) = (2591716474178, 2591716474264) := by
  decide +kernel

theorem primeRecipSum_33600_bounds :
    (2606008334556041 : ℝ) / (SCALE : ℝ) ≤ primeRecipSum A0_210 ∧
    primeRecipSum A0_210 ≤ (2606008334559637 : ℝ) / (SCALE : ℝ) := by
  have hs := smallRes_spec
  have hl : ∀ p ∈ bridge33k, 2 ≤ p := fun p hp => (bridge33k_all_prime p hp).2.2.two_le
  have hb := bridgeLoop_spec bridge33k hl 0 0
  rw [bridgeSum_eq] at hb
  simp only [Nat.cast_zero, zero_div, zero_add] at hb
  have hnodup : bridge33k.Nodup := bridge33k_sorted.nodup
  have hsum_ico : ∑ p ∈ (Finset.Ico 32768 33600).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (bridge33k.map (fun p : ℕ => (1 : ℝ) / (p : ℝ))).sum := by
    rw [bridge33k_toFinset, List.sum_toFinset _ hnodup]
  have hsplit : primeRecipSum A0_210 = primeRecipSum A0 +
      ∑ p ∈ (Finset.Ico 32768 33600).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    unfold primeRecipSum A0_210 A0
    have hr1 : Finset.range 33600 = Finset.Ico 0 33600 := (Nat.Ico_zero_eq_range _).symm
    have hr2 : Finset.range 32768 = Finset.Ico 0 32768 := (Nat.Ico_zero_eq_range _).symm
    rw [hr1, hr2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    symm
    exact Finset.sum_Ico_consecutive _ (by decide) (by decide)
  rw [hsplit, hsum_ico]
  have h1 : (2606008334556041 : ℝ) / (SCALE : ℝ) = (2603416618081863 : ℝ) / (SCALE : ℝ) + (2591716474178 : ℝ) / (SCALE : ℝ) := by
    norm_num [SCALE]
  have h2 : (2606008334559637 : ℝ) / (SCALE : ℝ) = (2603416618085373 : ℝ) / (SCALE : ℝ) + (2591716474264 : ℝ) / (SCALE : ℝ) := by
    norm_num [SCALE]
  constructor <;> linarith [hs.1, hs.2.1, hb.1, hb.2, h1, h2]

theorem log33k_bounds :
    (10422281345951168 : ℝ) / (SCALE : ℝ) ≤ Real.log (A0_210 : ℝ) ∧
    Real.log (A0_210 : ℝ) ≤ (10422281345951563 : ℝ) / (SCALE : ℝ) := by
  have h32 := log32k_bounds
  have hrat := logRatBounds_spec (num := 525) (den := 512) (m := 4) (by decide) (by decide) (by decide)
  have heq : logRatBounds 525 512 4 = (25073637552113, 25073637552118) := by decide +kernel
  dsimp only at hrat
  rw [heq] at hrat
  have hlog_eq : Real.log (A0_210 : ℝ) = Real.log (A0 : ℝ) + Real.log ((525 : ℝ) / (512 : ℝ)) := by
    rw [← Real.log_mul (by unfold A0; norm_num) (by norm_num)]
    congr 1; unfold A0_210 A0; norm_num
  have h1 : (10422281345951168 : ℝ) / (SCALE : ℝ) = (log32k_lo : ℝ) / (SCALE : ℝ) + (25073637552113 : ℝ) / (SCALE : ℝ) := by
    rw [← add_div]; congr 1
    have hnat : 10422281345951168 = log32k_lo + 25073637552113 := by decide +kernel
    have hR := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hR
  have h2 : (10422281345951563 : ℝ) / (SCALE : ℝ) = (log32k_hi : ℝ) / (SCALE : ℝ) + (25073637552118 : ℝ) / (SCALE : ℝ) := by
    rw [← add_div]; congr 1
    have hnat : 10422281345951563 = log32k_hi + 25073637552118 := by decide +kernel
    have hR := congrArg (Nat.cast (R := ℝ)) hnat
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hR
  rw [hlog_eq]
  constructor <;> linarith [h32.1, h32.2, hrat.1, hrat.2, h1, h2]

theorem ll33k_bounds :
    (2343945951512297 : ℝ) / (SCALE : ℝ) ≤ Real.log ((10422281345951168 : ℝ) / (SCALE : ℝ)) ∧
    Real.log ((10422281345951563 : ℝ) / (SCALE : ℝ)) ≤ (2343945951512430 : ℝ) / (SCALE : ℝ) := by
  have hll32 := ll32k_bounds
  have hrat1 := logRatBounds_spec (num := 10422281345951168) (den := log32k_lo) (m := 3) (by decide +kernel) (by decide +kernel) (by decide)
  have heq1 : (logRatBounds 10422281345951168 log32k_lo 3).1 = 2408670991792 := by decide +kernel
  have hrat2 := logRatBounds_spec (num := 10422281345951563) (den := log32k_hi) (m := 3) (by decide +kernel) (by decide +kernel) (by decide)
  have heq2 : (logRatBounds 10422281345951563 log32k_hi 3).2 = 2408670991796 := by decide +kernel
  dsimp only at hrat1 hrat2
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  have hlog1 : Real.log ((10422281345951168 : ℝ) / (SCALE : ℝ)) =
      Real.log ((log32k_lo : ℝ) / (SCALE : ℝ)) + Real.log ((10422281345951168 : ℝ) / (log32k_lo : ℝ)) := by
    have hpos1 : (0 : ℝ) < (log32k_lo : ℝ) := by exact_mod_cast (by decide +kernel : 0 < log32k_lo)
    rw [← Real.log_mul (div_pos hpos1 hSpos).ne' (div_pos (by norm_num) hpos1).ne']
    congr 1; field_simp [hpos1.ne', hSpos.ne']
  have hlog2 : Real.log ((10422281345951563 : ℝ) / (SCALE : ℝ)) =
      Real.log ((log32k_hi : ℝ) / (SCALE : ℝ)) + Real.log ((10422281345951563 : ℝ) / (log32k_hi : ℝ)) := by
    have hpos2 : (0 : ℝ) < (log32k_hi : ℝ) := by exact_mod_cast (by decide +kernel : 0 < log32k_hi)
    rw [← Real.log_mul (div_pos hpos2 hSpos).ne' (div_pos (by norm_num) hpos2).ne']
    congr 1; field_simp [hpos2.ne', hSpos.ne']
  have h1 : (2343945951512297 : ℝ) / (SCALE : ℝ) ≤ (ll32k_lo : ℝ) / (SCALE : ℝ) + (2408670991792 : ℝ) / (SCALE : ℝ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hSpos.le
    have : 2343945951512297 ≤ ll32k_lo + 2408670991792 := by decide +kernel
    exact_mod_cast this
  have h2 : (ll32k_hi : ℝ) / (SCALE : ℝ) + (2408670991796 : ℝ) / (SCALE : ℝ) ≤ (2343945951512430 : ℝ) / (SCALE : ℝ) := by
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hSpos.le
    have : ll32k_hi + 2408670991796 ≤ 2343945951512430 := by decide +kernel
    exact_mod_cast this
  rw [hlog1, hlog2]
  constructor
  · linarith [hll32.1, heq1 ▸ hrat1.1, h1]
  · linarith [hll32.2, heq2 ▸ hrat2.2, h2]

-- ============================================================
-- 9a. Whole-Segment SWAR Lane-Folding Infrastructure (W64K = 65536)
-- ============================================================

def W64K : ℕ := 65536
def SEG_LEN_210 : ℕ := 13762560
def fm64K : ℕ := halfMaskDef W64K

def prepMaskFast (w d : ℕ) : ℕ :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul d (Nat.add 2 (Nat.div w d)))) 1) (Nat.sub (Nat.shiftLeft 1 d) 1)) (Nat.sub (Nat.shiftLeft 1 d) 2)

private theorem prepMaskFast_eq (w d : ℕ) : prepMaskFast w d = prepMask w d := rfl

def repMask (bits step lowOnes : ℕ) : ℕ :=
  Nat.mul (Nat.div (Nat.sub (Nat.shiftLeft 1 bits) 1) (Nat.sub (Nat.shiftLeft 1 step) 1)) (Nat.sub (Nat.shiftLeft 1 lowOnes) 1)

def M1 : ℕ := repMask 65536 2 1
def M2 : ℕ := repMask 65536 4 2
def M4 : ℕ := repMask 65536 8 4
def M8 : ℕ := repMask 65536 16 8
def M16 : ℕ := repMask 65536 32 16
def M32 : ℕ := repMask 65536 64 32

def M32_1 : ℕ := repMask 65536 32 1
def M32_2 : ℕ := repMask 65536 32 2
def M32_4 : ℕ := repMask 65536 32 4
def M32_8 : ℕ := repMask 65536 32 8

private def packLanes (w n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range n, 2 ^ (w * j) * f j

private theorem packLanes_congr_n (w n1 n2 : ℕ) (f : ℕ → ℕ) (h : n1 = n2) :
    packLanes w n1 f = packLanes w n2 f := by rw [h]

private theorem packLanes_congr_f (w n : ℕ) (f g : ℕ → ℕ) (h : ∀ j < n, f j = g j) :
    packLanes w n f = packLanes w n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

private theorem packLanes_zero (w n : ℕ) : packLanes w n (fun _ => 0) = 0 := by
  unfold packLanes; simp

private theorem packLanes_one (w : ℕ) (f : ℕ → ℕ) : packLanes w 1 f = f 0 := by
  unfold packLanes; simp

private theorem packLanes_lt (w n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2 ^ w) :
    packLanes w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [packLanes]
  | succ n ih =>
    unfold packLanes
    rw [sum_range_succ]
    have h1 : packLanes w n f < 2 ^ (w * n) := ih (fun j hj => hf j (by omega))
    have h2 : f n + 1 ≤ 2 ^ w := hf n (by omega)
    have h3 : 2 ^ (w * n) * (f n + 1) ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ h2
    have h4 : 2 ^ (w * n) * 2 ^ w = 2 ^ (w * (n + 1)) := by rw [← pow_add, Nat.mul_add, Nat.mul_one]
    unfold packLanes at h1
    linarith

private theorem add_mul_two_pow_testBit (A B m i : ℕ) (hA : A < 2 ^ m) :
    (A + 2 ^ m * B).testBit i = if i < m then A.testBit i else B.testBit (i - m) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with him
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hm : m = i + (m - i) := by omega
    have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, ← hm]
    have h2 : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
      have : m - i = (m - i - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), h2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hi : i = m + (i - m) := by omega
    have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add, ← hi]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, Nat.zero_add]

private theorem packLanes_testBit (w n i : ℕ) (f : ℕ → ℕ) (hw : 0 < w) (hf : ∀ j < n, f j < 2 ^ w) :
    (packLanes w n f).testBit i = if i / w < n then (f (i / w)).testBit (HMod.hMod i w) else false := by
  induction n with
  | zero => simp [packLanes]
  | succ n ih =>
    have hrew : packLanes w (n + 1) f = packLanes w n f + 2 ^ (w * n) * f n := by
      unfold packLanes; rw [sum_range_succ]
    rw [hrew, add_mul_two_pow_testBit _ _ _ _ (packLanes_lt w n f (fun j hj => hf j (by omega)))]
    have hdm := Nat.div_add_mod i w
    have hmlt : HMod.hMod i w < w := Nat.mod_lt i hw
    by_cases hlt : i < w * n
    · have hq : i / w < n := Nat.div_lt_of_lt_mul (by linarith)
      have hq1 : i / w < n + 1 := by omega
      simp only [hlt, hq, hq1, ↓reduceIte, ih (fun j hj => hf j (by omega))]
    · simp only [hlt, ↓reduceIte]
      have hqge : n ≤ i / w := by
        by_contra h
        push Not at h
        have : w * (i / w) + HMod.hMod i w < w * n := by nlinarith
        omega
      by_cases hqeq : i / w < n + 1
      · have hn : i / w = n := by omega
        have hwn : w * (i / w) = w * n := by rw [hn]
        have hsub : i - w * n = HMod.hMod i w := by omega
        rw [if_pos hqeq, hn, hsub]
      · rw [if_neg hqeq]
        have hqge1 : n + 1 ≤ i / w := by omega
        have hwn1 : w * (n + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w hqge1
        have hwn_add : w * (n + 1) = w * n + w := by ring
        have hsub_ge : w ≤ i - w * n := by omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf n (by omega)) (Nat.pow_le_pow_right (by decide) hsub_ge))

private theorem repMask_eq_packLanes_gen (step lowOnes n : ℕ) (hstep : 0 < step) :
    repMask (step * n) step lowOnes = packLanes step n (fun _ => 2 ^ lowOnes - 1) := by
  change ((1 <<< (step * n) - 1) / (1 <<< step - 1)) * (1 <<< lowOnes - 1) =
    ∑ j ∈ range n, 2 ^ (step * j) * (2 ^ lowOnes - 1)
  simp only [Nat.shiftLeft_eq, one_mul]
  have hb : 1 < 2 ^ step := by
    have : 2 ≤ 2 ^ step := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hgs : (2 ^ (step * n) - 1) / (2 ^ step - 1) = ∑ j ∈ range n, (2 ^ step) ^ j := by
    rw [pow_mul]
    exact (Nat.geomSum_eq hb n).symm
  rw [hgs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_mul]

private theorem packLanes_extractSub (w q n s : ℕ) (f : ℕ → ℕ)
    (hw : 0 < w) (hq : 0 < q) (hs : s < q) (hf : ∀ j < n * q, f j < 2 ^ w) :
    Nat.land (Nat.shiftRight (packLanes w (n * q) f) (Nat.mul s w)) (repMask (q * w * n) (q * w) w) =
      packLanes (q * w) n (fun j => f (q * j + s)) := by
  have hqw : 0 < q * w := Nat.mul_pos hq hw
  have hw_le_qw : w ≤ q * w := Nat.le_mul_of_pos_left w hq
  have hf2 : ∀ j < n, f (q * j + s) < 2 ^ (q * w) := fun j hj => by
    have hidx : q * j + s < n * q := by nlinarith
    exact lt_of_lt_of_le (hf (q * j + s) hidx) (Nat.pow_le_pow_right (by decide) hw_le_qw)
  have hm2 : ∀ j < n, 2 ^ w - 1 < 2 ^ (q * w) := fun j _ =>
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) hw_le_qw)
  apply Nat.eq_of_testBit_eq
  intro i
  change (((packLanes w (n * q) f) >>> (s * w)) &&& repMask (q * w * n) (q * w) w).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, repMask_eq_packLanes_gen (q * w) w n hqw,
    packLanes_testBit w (n * q) (s * w + i) f hw hf,
    packLanes_testBit (q * w) n i (fun _ => 2 ^ w - 1) hqw hm2,
    packLanes_testBit (q * w) n i (fun j => f (q * j + s)) hqw hf2]
  have hdm := Nat.div_add_mod i (q * w)
  have hmlt : HMod.hMod i (q * w) < q * w := Nat.mod_lt i hqw
  by_cases hq_lt : i / (q * w) < n
  · rw [if_pos hq_lt, if_pos hq_lt, Nat.testBit_two_pow_sub_one]
    by_cases hr : HMod.hMod i (q * w) < w
    · rw [decide_eq_true hr, Bool.and_true]
      have hdiv : (s * w + i) / w = q * (i / (q * w)) + s := by
        have heq : s * w + i = w * (q * (i / (q * w)) + s) + HMod.hMod i (q * w) := by
          have : q * w * (i / (q * w)) = w * (q * (i / (q * w))) := by ring
          linarith
        conv_lhs => rw [heq]
        rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hmod : HMod.hMod (s * w + i) w = HMod.hMod i (q * w) := by
        have heq : s * w + i = w * (q * (i / (q * w)) + s) + HMod.hMod i (q * w) := by
          have : q * w * (i / (q * w)) = w * (q * (i / (q * w))) := by ring
          linarith
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hidx : q * (i / (q * w)) + s < n * q := by nlinarith
      rw [hdiv, hmod, if_pos hidx]
    · rw [decide_eq_false hr, Bool.and_false]
      symm
      have hidx : q * (i / (q * w)) + s < n * q := by nlinarith
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf (q * (i / (q * w)) + s) hidx)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [if_neg hq_lt, if_neg hq_lt, Bool.and_false]

private theorem packLanes_add (w n : ℕ) (f g : ℕ → ℕ) :
    Nat.add (packLanes w n f) (packLanes w n g) = packLanes w n (fun j => f j + g j) := by
  change packLanes w n f + packLanes w n g = packLanes w n (fun j => f j + g j)
  unfold packLanes
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem packLanes_mul_const (w n c : ℕ) (f : ℕ → ℕ) :
    Nat.mul c (packLanes w n f) = packLanes w n (fun j => c * f j) := by
  change c * packLanes w n f = packLanes w n (fun j => c * f j)
  unfold packLanes
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem packLanes_shiftLeft (w n k : ℕ) (f : ℕ → ℕ) :
    Nat.shiftLeft (packLanes w n f) k = packLanes w n (fun j => 2 ^ k * f j) := by
  change (packLanes w n f) <<< k = packLanes w n (fun j => 2 ^ k * f j)
  rw [Nat.shiftLeft_eq]
  unfold packLanes
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem packLanes_slice (w n off len : ℕ) (f : ℕ → ℕ)
    (hw : 0 < w) (hlen : off + len ≤ n) (hf : ∀ j < n, f j < 2 ^ w) :
    Nat.land (Nat.shiftRight (packLanes w n f) (Nat.mul w off)) (halfMaskDef (w * len)) =
      packLanes w len (fun j => f (off + j)) := by
  have hf2 : ∀ j < len, f (off + j) < 2 ^ w := fun j hj => hf (off + j) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  change (((packLanes w n f) >>> (w * off)) &&& halfMaskDef (w * len)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, halfMaskDef_testBit_iff,
    packLanes_testBit w n (w * off + i) f hw hf,
    packLanes_testBit w len i (fun j => f (off + j)) hw hf2]
  have hdiv : (w * off + i) / w = off + i / w := Nat.mul_add_div hw off i
  have hmod : HMod.hMod (w * off + i) w = HMod.hMod i w := Nat.mul_add_mod w off i
  have hdm := Nat.div_add_mod i w
  have hmlt : HMod.hMod i w < w := Nat.mod_lt i hw
  by_cases hlt : i < w * len
  · have hq : i / w < len := Nat.div_lt_of_lt_mul (by linarith)
    rw [decide_eq_true hlt, Bool.and_true, hdiv, hmod, if_pos (by omega), if_pos hq]
  · have hqge : ¬ i / w < len := by
      intro h; have : w * (i / w) + HMod.hMod i w < w * len := by nlinarith
      omega
    rw [decide_eq_false hlt, Bool.and_false, if_neg hqge]

private theorem packLanes_splitL (w n : ℕ) (f : ℕ → ℕ)
    (hw : 0 < w) (hf : ∀ j < 2 * n, f j < 2 ^ w) :
    Nat.land (packLanes w (2 * n) f) (halfMaskDef (w * n)) = packLanes w n f := by
  have h := packLanes_slice w (2 * n) 0 n f hw (by omega) hf
  have hm0 : Nat.mul w 0 = 0 := Nat.mul_zero w
  have hsr0 : Nat.shiftRight (packLanes w (2 * n) f) 0 = packLanes w (2 * n) f := rfl
  rw [hm0, hsr0] at h
  exact h.trans (packLanes_congr_f w n _ f fun j _ => by simp)

private theorem packLanes_splitR (w n : ℕ) (f : ℕ → ℕ)
    (hw : 0 < w) (hf : ∀ j < 2 * n, f j < 2 ^ w) :
    Nat.shiftRight (packLanes w (2 * n) f) (w * n) = packLanes w n (fun j => f (n + j)) := by
  have hf2 : ∀ j < n, f (n + j) < 2 ^ w := fun j hj => hf (n + j) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  change ((packLanes w (2 * n) f) >>> (w * n)).testBit i = _
  rw [Nat.testBit_shiftRight,
    packLanes_testBit w (2 * n) (w * n + i) f hw hf,
    packLanes_testBit w n i (fun j => f (n + j)) hw hf2]
  have hdiv : (w * n + i) / w = n + i / w := Nat.mul_add_div hw n i
  have hmod : HMod.hMod (w * n + i) w = HMod.hMod i w := Nat.mul_add_mod w n i
  rw [hdiv, hmod]
  by_cases hq : i / w < n
  · rw [if_pos (by omega), if_pos hq]
  · rw [if_neg (by omega), if_neg hq]

private def laneCnt (v w j : ℕ) : ℕ := ∑ r ∈ range w, bitVal v (w * j + r)
private def laneMom (v w j : ℕ) : ℕ := ∑ r ∈ range w, r * bitVal v (w * j + r)

private theorem bitVal_le_one (v i : ℕ) : bitVal v i ≤ 1 := by
  unfold bitVal; cases v.testBit i <;> decide

private theorem laneCnt_le (v w j : ℕ) : laneCnt v w j ≤ w := by
  calc laneCnt v w j ≤ ∑ _r ∈ range w, 1 := Finset.sum_le_sum fun r _ => bitVal_le_one v _
    _ = w := by simp

private theorem laneMom_le (v w j : ℕ) : 2 * laneMom v w j ≤ w * (w - 1) := by
  have h1 : laneMom v w j ≤ ∑ r ∈ range w, r := Finset.sum_le_sum fun r _ => by
    have := bitVal_le_one v (w * j + r); nlinarith
  have h2 := sum_range_twice w
  omega

private theorem laneCnt_double (v w j : ℕ) :
    laneCnt v (2 * w) j = laneCnt v w (2 * j) + laneCnt v w (2 * j + 1) := by
  unfold laneCnt
  rw [show 2 * w = w + w by ring, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => by congr 1; ring
  · refine Finset.sum_congr rfl fun r _ => by congr 1; ring

private theorem laneMom_double (v w j : ℕ) :
    laneMom v (2 * w) j = laneMom v w (2 * j) + laneMom v w (2 * j + 1) + w * laneCnt v w (2 * j + 1) := by
  unfold laneMom laneCnt
  rw [show 2 * w = w + w by ring, Finset.sum_range_add, Finset.mul_sum]
  have h1 : ∑ r ∈ range w, r * bitVal v ((w + w) * j + r) = ∑ r ∈ range w, r * bitVal v (w * (2 * j) + r) :=
    Finset.sum_congr rfl fun r _ => by congr 2; ring
  have h2 : ∑ r ∈ range w, (w + r) * bitVal v ((w + w) * j + (w + r)) =
      ∑ r ∈ range w, r * bitVal v (w * (2 * j + 1) + r) + ∑ r ∈ range w, w * bitVal v (w * (2 * j + 1) + r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have heq : (w + w) * j + (w + r) = w * (2 * j + 1) + r := by ring
    rw [heq]; ring
  rw [h1, h2]; ring

private theorem val_eq_packLanes_one (v N : ℕ) (hv : v < 2 ^ N) :
    v = packLanes 1 N (laneCnt v 1) := by
  have hf : ∀ j < N, laneCnt v 1 j < 2 ^ 1 := fun j _ => by
    have := laneCnt_le v 1 j; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [packLanes_testBit 1 N i (laneCnt v 1) (by decide) hf]
  simp only [Nat.div_one, Nat.mod_one]
  split_ifs with hi
  · unfold laneCnt bitVal
    simp only [Finset.sum_range_one, one_mul, add_zero]
    cases v.testBit i <;> decide
  · have hge : N ≤ i := Nat.le_of_not_lt hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge))

private theorem swarStep_packLanes (v w m k : ℕ) (hw : 0 < w) (hk : 2 ^ k = w)
    (hc : ∀ j < m * 2, laneCnt v w j < 2 ^ w)
    (hm : ∀ j < m * 2, laneMom v w j < 2 ^ w) :
    let pv := packLanes w (m * 2) (laneCnt v w)
    let pw := packLanes w (m * 2) (laneMom v w)
    let sm := repMask (2 * w * m) (2 * w) w
    Nat.add (Nat.land pv sm) (Nat.land (Nat.shiftRight pv w) sm) = packLanes (2 * w) m (laneCnt v (2 * w)) ∧
    Nat.add (Nat.add (Nat.land pw sm) (Nat.land (Nat.shiftRight pw w) sm))
      (Nat.shiftLeft (Nat.land (Nat.shiftRight pv w) sm) k) = packLanes (2 * w) m (laneMom v (2 * w)) := by
  dsimp only
  have h0v := packLanes_extractSub w 2 m 0 (laneCnt v w) hw (by decide) (by decide) hc
  have h1v := packLanes_extractSub w 2 m 1 (laneCnt v w) hw (by decide) (by decide) hc
  have h0w := packLanes_extractSub w 2 m 0 (laneMom v w) hw (by decide) (by decide) hm
  have h1w := packLanes_extractSub w 2 m 1 (laneMom v w) hw (by decide) (by decide) hm
  have hnm0 : Nat.mul 0 w = 0 := Nat.zero_mul w
  have hnm1 : Nat.mul 1 w = w := Nat.one_mul w
  have hsr0 : ∀ x, Nat.shiftRight x 0 = x := fun _ => rfl
  rw [hnm0, hsr0] at h0v h0w
  rw [hnm1] at h1v h1w
  simp only [Nat.add_zero] at h0v h0w
  rw [h0v, h1v, h0w, h1w, packLanes_shiftLeft (2 * w) m k, packLanes_add, packLanes_add, packLanes_add]
  constructor
  · exact packLanes_congr_f (2 * w) m _ _ fun j _ => (laneCnt_double v w j).symm
  · exact packLanes_congr_f (2 * w) m _ _ fun j _ => by rw [laneMom_double v w j, hk]

-- Concrete SWAR folding functions for W64K = 65536 bits!
def swarFold2 (v : ℕ) : ℕ × ℕ :=
  let v1L := Nat.land v M1
  let v1H := Nat.land (Nat.shiftRight v 1) M1
  (Nat.add v1L v1H, v1H)

def swarFold4 (v : ℕ) : ℕ × ℕ :=
  let (v1, w1) := swarFold2 v
  let v2L := Nat.land v1 M2
  let v2H := Nat.land (Nat.shiftRight v1 2) M2
  (Nat.add v2L v2H, Nat.add (Nat.add (Nat.land w1 M2) (Nat.land (Nat.shiftRight w1 2) M2)) (Nat.shiftLeft v2H 1))

def swarFold8 (v : ℕ) : ℕ × ℕ :=
  let (v2, w2) := swarFold4 v
  let v4L := Nat.land v2 M4
  let v4H := Nat.land (Nat.shiftRight v2 4) M4
  (Nat.add v4L v4H, Nat.add (Nat.add (Nat.land w2 M4) (Nat.land (Nat.shiftRight w2 4) M4)) (Nat.shiftLeft v4H 2))

def swarFold16 (v : ℕ) : ℕ × ℕ :=
  let (v4, w4) := swarFold8 v
  let v8L := Nat.land v4 M8
  let v8H := Nat.land (Nat.shiftRight v4 8) M8
  (Nat.add v8L v8H, Nat.add (Nat.add (Nat.land w4 M8) (Nat.land (Nat.shiftRight w4 8) M8)) (Nat.shiftLeft v8H 3))

def swarFold32 (v : ℕ) : ℕ × ℕ :=
  let (v8, w8) := swarFold16 v
  let v16L := Nat.land v8 M16
  let v16H := Nat.land (Nat.shiftRight v8 16) M16
  (Nat.add v16L v16H, Nat.add (Nat.add (Nat.land w8 M16) (Nat.land (Nat.shiftRight w8 16) M16)) (Nat.shiftLeft v16H 4))

def swarFold64 (v : ℕ) : ℕ × ℕ :=
  let (v16, w16) := swarFold32 v
  let v32L := Nat.land v16 M32
  let v32H := Nat.land (Nat.shiftRight v16 32) M32
  (Nat.add v32L v32H, Nat.add (Nat.add (Nat.land w16 M32) (Nat.land (Nat.shiftRight w16 32) M32)) (Nat.shiftLeft v32H 5))

private theorem M1_eq : M1 = repMask (2 * 1 * 32768) (2 * 1) 1 := by
  unfold M1; rw [show (65536 : ℕ) = 2 * 1 * 32768 by decide, show (2 : ℕ) = 2 * 1 by decide]
private theorem M2_eq : M2 = repMask (4 * 16384) 4 2 := by
  unfold M2; rw [show (65536 : ℕ) = 4 * 16384 by decide]
private theorem M4_eq : M4 = repMask (8 * 8192) 8 4 := by
  unfold M4; rw [show (65536 : ℕ) = 8 * 8192 by decide]
private theorem M8_eq : M8 = repMask (16 * 4096) 16 8 := by
  unfold M8; rw [show (65536 : ℕ) = 16 * 4096 by decide]
private theorem M16_eq : M16 = repMask (32 * 2048) 32 16 := by
  unfold M16; rw [show (65536 : ℕ) = 32 * 2048 by decide]
private theorem M32_eq : M32 = repMask (64 * 1024) 64 32 := by
  unfold M32; rw [show (65536 : ℕ) = 64 * 1024 by decide]

private theorem M32_1_eq : M32_1 = repMask (32 * 2048) 32 1 := by
  unfold M32_1; rw [show (65536 : ℕ) = 32 * 2048 by decide]
private theorem M32_2_eq : M32_2 = repMask (32 * 2048) 32 2 := by
  unfold M32_2; rw [show (65536 : ℕ) = 32 * 2048 by decide]
private theorem M32_4_eq : M32_4 = repMask (32 * 2048) 32 4 := by
  unfold M32_4; rw [show (65536 : ℕ) = 32 * 2048 by decide]
private theorem M32_8_eq : M32_8 = repMask (32 * 2048) 32 8 := by
  unfold M32_8; rw [show (65536 : ℕ) = 32 * 2048 by decide]
private theorem M32_16_eq : M16 = repMask (32 * 2048) 32 16 := by
  unfold M16; rw [show (65536 : ℕ) = 32 * 2048 by decide]

private theorem swarFold2_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold2 v = (packLanes 2 32768 (laneCnt v 2), packLanes 2 32768 (laneMom v 2)) := by
  have h0 : v = packLanes 1 (32768 * 2) (laneCnt v 1) := val_eq_packLanes_one v (32768 * 2) hv
  have hc1 : ∀ j < 32768 * 2, laneCnt v 1 j < 2 ^ 1 := fun j _ => by have := laneCnt_le v 1 j; omega
  have h0v := packLanes_extractSub 1 2 32768 0 (laneCnt v 1) (by decide) (by decide) (by decide) hc1
  have h1v := packLanes_extractSub 1 2 32768 1 (laneCnt v 1) (by decide) (by decide) (by decide) hc1
  have hnm0 : Nat.mul 0 1 = 0 := rfl
  have hnm1 : Nat.mul 1 1 = 1 := rfl
  have hsr0 : ∀ x, Nat.shiftRight x 0 = x := fun _ => rfl
  rw [hnm0, hsr0] at h0v
  rw [hnm1] at h1v
  simp only [Nat.add_zero] at h0v
  dsimp only [swarFold2]
  rw [M1_eq]
  conv_lhs => rw [h0]
  rw [h0v, h1v, packLanes_add, Prod.mk.injEq]
  constructor
  · exact packLanes_congr_f 2 32768 _ _ fun j _ => (laneCnt_double v 1 j).symm
  · refine packLanes_congr_f 2 32768 _ _ fun j _ => ?_
    rw [laneMom_double v 1 j]
    have hm0 : ∀ k, laneMom v 1 k = 0 := fun k => by unfold laneMom; simp
    simp [hm0]

private theorem swarFold4_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold4 v = (packLanes 4 16384 (laneCnt v 4), packLanes 4 16384 (laneMom v 4)) := by
  have h := swarStep_packLanes v 2 16384 1 (by decide) (by decide)
    (fun j _ => by have := laneCnt_le v 2 j; omega)
    (fun j _ => by have := laneMom_le v 2 j; omega)
  dsimp only at h
  rw [show 2 * 2 = 4 from rfl] at h
  dsimp only [swarFold4]
  rw [swarFold2_eq v hv]
  dsimp only
  rw [M2_eq,
    packLanes_congr_n 2 32768 (16384 * 2) _ (by decide),
    packLanes_congr_n 2 32768 (16384 * 2) _ (by decide)]
  generalize packLanes 2 (16384 * 2) (laneCnt v 2) = pv at h ⊢
  generalize packLanes 2 (16384 * 2) (laneMom v 2) = pw at h ⊢
  generalize repMask (4 * 16384) 4 2 = sm at h ⊢
  rw [Prod.mk.injEq]
  exact ⟨h.1, h.2⟩

private theorem swarFold8_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold8 v = (packLanes 8 8192 (laneCnt v 8), packLanes 8 8192 (laneMom v 8)) := by
  have h := swarStep_packLanes v 4 8192 2 (by decide) (by decide)
    (fun j _ => by have := laneCnt_le v 4 j; omega)
    (fun j _ => by have := laneMom_le v 4 j; omega)
  dsimp only at h
  rw [show 2 * 4 = 8 from rfl] at h
  dsimp only [swarFold8]
  rw [swarFold4_eq v hv]
  dsimp only
  rw [M4_eq,
    packLanes_congr_n 4 16384 (8192 * 2) _ (by decide),
    packLanes_congr_n 4 16384 (8192 * 2) _ (by decide)]
  generalize packLanes 4 (8192 * 2) (laneCnt v 4) = pv at h ⊢
  generalize packLanes 4 (8192 * 2) (laneMom v 4) = pw at h ⊢
  generalize repMask (8 * 8192) 8 4 = sm at h ⊢
  rw [Prod.mk.injEq]
  exact ⟨h.1, h.2⟩

private theorem swarFold16_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold16 v = (packLanes 16 4096 (laneCnt v 16), packLanes 16 4096 (laneMom v 16)) := by
  have h := swarStep_packLanes v 8 4096 3 (by decide) (by decide)
    (fun j _ => by have := laneCnt_le v 8 j; omega)
    (fun j _ => by have := laneMom_le v 8 j; omega)
  dsimp only at h
  rw [show 2 * 8 = 16 from rfl] at h
  dsimp only [swarFold16]
  rw [swarFold8_eq v hv]
  dsimp only
  rw [M8_eq,
    packLanes_congr_n 8 8192 (4096 * 2) _ (by decide),
    packLanes_congr_n 8 8192 (4096 * 2) _ (by decide)]
  generalize packLanes 8 (4096 * 2) (laneCnt v 8) = pv at h ⊢
  generalize packLanes 8 (4096 * 2) (laneMom v 8) = pw at h ⊢
  generalize repMask (16 * 4096) 16 8 = sm at h ⊢
  rw [Prod.mk.injEq]
  exact ⟨h.1, h.2⟩

private theorem swarFold32_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold32 v = (packLanes 32 2048 (laneCnt v 32), packLanes 32 2048 (laneMom v 32)) := by
  have h := swarStep_packLanes v 16 2048 4 (by decide) (by decide)
    (fun j _ => by have := laneCnt_le v 16 j; omega)
    (fun j _ => by have := laneMom_le v 16 j; omega)
  dsimp only at h
  rw [show 2 * 16 = 32 from rfl] at h
  dsimp only [swarFold32]
  rw [swarFold16_eq v hv]
  dsimp only
  rw [M16_eq,
    packLanes_congr_n 16 4096 (2048 * 2) _ (by decide),
    packLanes_congr_n 16 4096 (2048 * 2) _ (by decide)]
  generalize packLanes 16 (2048 * 2) (laneCnt v 16) = pv at h ⊢
  generalize packLanes 16 (2048 * 2) (laneMom v 16) = pw at h ⊢
  generalize repMask (32 * 2048) 32 16 = sm at h ⊢
  rw [Prod.mk.injEq]
  exact ⟨h.1, h.2⟩

private theorem swarFold64_eq (v : ℕ) (hv : v < 2 ^ W64K) :
    swarFold64 v = (packLanes 64 1024 (laneCnt v 64), packLanes 64 1024 (laneMom v 64)) := by
  have h := swarStep_packLanes v 32 1024 5 (by decide) (by decide)
    (fun j _ => by have := laneCnt_le v 32 j; omega)
    (fun j _ => by have := laneMom_le v 32 j; omega)
  dsimp only at h
  rw [show 2 * 32 = 64 from rfl] at h
  dsimp only [swarFold64]
  rw [swarFold32_eq v hv]
  dsimp only
  rw [M32_eq,
    packLanes_congr_n 32 2048 (1024 * 2) _ (by decide),
    packLanes_congr_n 32 2048 (1024 * 2) _ (by decide)]
  generalize packLanes 32 (1024 * 2) (laneCnt v 32) = pv at h ⊢
  generalize packLanes 32 (1024 * 2) (laneMom v 32) = pw at h ⊢
  generalize repMask (64 * 1024) 64 32 = sm at h ⊢
  rw [Prod.mk.injEq]
  exact ⟨h.1, h.2⟩

-- ============================================================
-- 9b. Mod-210 Wheel Sieve (48 bit-planes, MaskList, ZERO foldl overhead!)
-- ============================================================

def R210 : List ℕ :=
  [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139,
   143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]

theorem R210_nodup : R210.Nodup := by decide +kernel
theorem R210_len : R210.length = 48 := by decide +kernel

theorem R210_spec : ∀ r < 210, (r ∈ R210 ↔ Nat.Coprime r 210) := by
  have hall : (List.range 210).all (fun r => decide (r ∈ R210 ↔ Nat.gcd r 210 = 1)) = true := by
    decide +kernel
  intro r hr
  have h := (List.all_eq_true.mp hall) r (List.mem_range.mpr hr)
  rw [decide_eq_true_eq] at h
  exact h

theorem R210_lt : ∀ r ∈ R210, r < 210 := by
  have h : R210.all (fun r => decide (r < 210)) = true := by decide +kernel
  intro r hr
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp h) r hr)

def inv2 (p : ℕ) : ℕ := Nat.div (Nat.add p 1) 2
def inv3 (p : ℕ) : ℕ := if Nat.beq (Nat.mod p 3) 1 then Nat.div (Nat.add (Nat.mul 2 p) 1) 3 else Nat.div (Nat.add p 1) 3
def inv5 (p : ℕ) : ℕ :=
  let r := Nat.mod p 5
  if Nat.beq r 1 then Nat.div (Nat.add (Nat.mul 4 p) 1) 5
  else if Nat.beq r 2 then Nat.div (Nat.add (Nat.mul 2 p) 1) 5
  else if Nat.beq r 3 then Nat.div (Nat.add (Nat.mul 3 p) 1) 5
  else Nat.div (Nat.add p 1) 5
def inv7 (p : ℕ) : ℕ :=
  let r := Nat.mod p 7
  if Nat.beq r 1 then Nat.div (Nat.add (Nat.mul 6 p) 1) 7
  else if Nat.beq r 2 then Nat.div (Nat.add (Nat.mul 3 p) 1) 7
  else if Nat.beq r 3 then Nat.div (Nat.add (Nat.mul 2 p) 1) 7
  else if Nat.beq r 4 then Nat.div (Nat.add (Nat.mul 5 p) 1) 7
  else if Nat.beq r 5 then Nat.div (Nat.add (Nat.mul 4 p) 1) 7
  else Nat.div (Nat.add p 1) 7
def inv210 (p : ℕ) : ℕ := Nat.mod (Nat.mul (Nat.mod (Nat.mul (Nat.mul (inv2 p) (inv3 p)) (inv5 p)) p) (inv7 p)) p

private theorem inv210_spec (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) :
    HMod.hMod (210 * inv210 p) p = 1 := by
  have hndvd : ∀ q : ℕ, 2 ≤ q → q ≤ 7 → HMod.hMod p q ≠ 0 := by
    intro q hq2 hq7 h0
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have h2 : HMod.hMod (2 * inv2 p) p = 1 := by
    have hr := hndvd 2 (by decide) (by decide)
    have hdiv : 2 * inv2 p = p + 1 := by change 2 * ((p + 1) / 2) = p + 1; omega
    rw [hdiv, show p + 1 = 1 + p * 1 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : HMod.hMod (3 * inv3 p) p = 1 := by
    have hr := hndvd 3 (by decide) (by decide)
    have hlt : HMod.hMod p 3 < 3 := Nat.mod_lt p (by decide)
    unfold inv3
    by_cases h1 : HMod.hMod p 3 = 1
    · have hb : Nat.beq (Nat.mod p 3) 1 = true := Nat.beq_eq.mpr h1
      rw [if_pos hb]
      have hdiv : 3 * Nat.div (Nat.add (Nat.mul 2 p) 1) 3 = 1 + p * 2 := by
        change 3 * ((2 * p + 1) / 3) = 1 + p * 2; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb : ¬ Nat.beq (Nat.mod p 3) 1 = true := fun hc => h1 (Nat.beq_eq.mp hc)
      rw [if_neg hb]
      have hdiv : 3 * Nat.div (Nat.add p 1) 3 = 1 + p * 1 := by
        change 3 * ((p + 1) / 3) = 1 + p * 1; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h5 : HMod.hMod (5 * inv5 p) p = 1 := by
    have hr := hndvd 5 (by decide) (by decide)
    have hlt : HMod.hMod p 5 < 5 := Nat.mod_lt p (by decide)
    unfold inv5
    dsimp only
    have hcases : HMod.hMod p 5 = 1 ∨ HMod.hMod p 5 = 2 ∨ HMod.hMod p 5 = 3 ∨ HMod.hMod p 5 = 4 := by omega
    rcases hcases with h | h | h | h
    · have hb : Nat.beq (Nat.mod p 5) 1 = true := Nat.beq_eq.mpr h
      rw [if_pos hb]
      have hdiv : 5 * Nat.div (Nat.add (Nat.mul 4 p) 1) 5 = 1 + p * 4 := by
        change 5 * ((4 * p + 1) / 5) = 1 + p * 4; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 5) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 1 at this; omega
      have hb2 : Nat.beq (Nat.mod p 5) 2 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_pos hb2]
      have hdiv : 5 * Nat.div (Nat.add (Nat.mul 2 p) 1) 5 = 1 + p * 2 := by
        change 5 * ((2 * p + 1) / 5) = 1 + p * 2; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 5) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 5) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 2 at this; omega
      have hb3 : Nat.beq (Nat.mod p 5) 3 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_neg hb2, if_pos hb3]
      have hdiv : 5 * Nat.div (Nat.add (Nat.mul 3 p) 1) 5 = 1 + p * 3 := by
        change 5 * ((3 * p + 1) / 5) = 1 + p * 3; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 5) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 5) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 2 at this; omega
      have hb3 : ¬ Nat.beq (Nat.mod p 5) 3 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 5 = 3 at this; omega
      rw [if_neg hb1, if_neg hb2, if_neg hb3]
      have hdiv : 5 * Nat.div (Nat.add p 1) 5 = 1 + p * 1 := by
        change 5 * ((p + 1) / 5) = 1 + p * 1; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h7 : HMod.hMod (7 * inv7 p) p = 1 := by
    have hr := hndvd 7 (by decide) (by decide)
    have hlt : HMod.hMod p 7 < 7 := Nat.mod_lt p (by decide)
    unfold inv7
    dsimp only
    have hcases : HMod.hMod p 7 = 1 ∨ HMod.hMod p 7 = 2 ∨ HMod.hMod p 7 = 3 ∨
        HMod.hMod p 7 = 4 ∨ HMod.hMod p 7 = 5 ∨ HMod.hMod p 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h
    · have hb : Nat.beq (Nat.mod p 7) 1 = true := Nat.beq_eq.mpr h
      rw [if_pos hb]
      have hdiv : 7 * Nat.div (Nat.add (Nat.mul 6 p) 1) 7 = 1 + p * 6 := by
        change 7 * ((6 * p + 1) / 7) = 1 + p * 6; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 7) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 1 at this; omega
      have hb2 : Nat.beq (Nat.mod p 7) 2 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_pos hb2]
      have hdiv : 7 * Nat.div (Nat.add (Nat.mul 3 p) 1) 7 = 1 + p * 3 := by
        change 7 * ((3 * p + 1) / 7) = 1 + p * 3; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 7) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 7) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 2 at this; omega
      have hb3 : Nat.beq (Nat.mod p 7) 3 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_neg hb2, if_pos hb3]
      have hdiv : 7 * Nat.div (Nat.add (Nat.mul 2 p) 1) 7 = 1 + p * 2 := by
        change 7 * ((2 * p + 1) / 7) = 1 + p * 2; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 7) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 7) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 2 at this; omega
      have hb3 : ¬ Nat.beq (Nat.mod p 7) 3 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 3 at this; omega
      have hb4 : Nat.beq (Nat.mod p 7) 4 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_neg hb2, if_neg hb3, if_pos hb4]
      have hdiv : 7 * Nat.div (Nat.add (Nat.mul 5 p) 1) 7 = 1 + p * 5 := by
        change 7 * ((5 * p + 1) / 7) = 1 + p * 5; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 7) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 7) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 2 at this; omega
      have hb3 : ¬ Nat.beq (Nat.mod p 7) 3 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 3 at this; omega
      have hb4 : ¬ Nat.beq (Nat.mod p 7) 4 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 4 at this; omega
      have hb5 : Nat.beq (Nat.mod p 7) 5 = true := Nat.beq_eq.mpr h
      rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4, if_pos hb5]
      have hdiv : 7 * Nat.div (Nat.add (Nat.mul 4 p) 1) 7 = 1 + p * 4 := by
        change 7 * ((4 * p + 1) / 7) = 1 + p * 4; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hb1 : ¬ Nat.beq (Nat.mod p 7) 1 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 1 at this; omega
      have hb2 : ¬ Nat.beq (Nat.mod p 7) 2 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 2 at this; omega
      have hb3 : ¬ Nat.beq (Nat.mod p 7) 3 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 3 at this; omega
      have hb4 : ¬ Nat.beq (Nat.mod p 7) 4 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 4 at this; omega
      have hb5 : ¬ Nat.beq (Nat.mod p 7) 5 = true := fun hc => by have := Nat.beq_eq.mp hc; change HMod.hMod p 7 = 5 at this; omega
      rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4, if_neg hb5]
      have hdiv : 7 * Nat.div (Nat.add p 1) 7 = 1 + p * 1 := by
        change 7 * ((p + 1) / 7) = 1 + p * 1; omega
      rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  unfold inv210
  change HMod.hMod (210 * HMod.hMod (HMod.hMod (inv2 p * inv3 p * inv5 p) p * inv7 p) p) p = 1
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmul : HMod.hMod (210 * (HMod.hMod (inv2 p * inv3 p * inv5 p) p * inv7 p)) p =
      HMod.hMod (210 * (inv2 p * inv3 p * inv5 p * inv7 p)) p := by
    rw [Nat.mul_mod 210, Nat.mul_mod (HMod.hMod (inv2 p * inv3 p * inv5 p) p), Nat.mod_mod,
      ← Nat.mul_mod (inv2 p * inv3 p * inv5 p), ← Nat.mul_mod 210]
  rw [hmul]
  have hrearr : 210 * (inv2 p * inv3 p * inv5 p * inv7 p) =
      (2 * inv2 p) * (3 * inv3 p) * (5 * inv5 p) * (7 * inv7 p) := by ring
  rw [hrearr]
  rw [Nat.mul_mod, Nat.mul_mod ((2 * inv2 p) * (3 * inv3 p)), Nat.mul_mod (2 * inv2 p), h2, h3, h5, h7]
  simp [Nat.mod_eq_of_lt (by omega : 1 < p)]

private theorem mod210_dvd_iff (d startK r i : ℕ) (hd : d.Prime) (h11 : 11 ≤ d) :
    d ∣ (HMod.hMod (HMod.hMod startK d + r * inv210 d) d + i) ↔ d ∣ (210 * (startK + i) + r) := by
  have hinv := inv210_spec d hd h11
  have hcop : Nat.Coprime 210 d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd 210 d ∣ 210 * inv210 d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left 210 d) _
    have hgd : Nat.gcd 210 d ∣ d := Nat.gcd_dvd_right 210 d
    have hdiv := Nat.div_add_mod (210 * inv210 d) d
    rw [hinv] at hdiv
    have h1 : Nat.gcd 210 d ∣ 1 := by
      have heq : 1 = 210 * inv210 d - d * ((210 * inv210 d) / d) := by omega
      rw [heq]; exact Nat.dvd_sub hg (dvd_mul_of_dvd_left hgd _)
    exact Nat.dvd_one.mp h1
  have hmod1 : d ∣ (HMod.hMod (HMod.hMod startK d + r * inv210 d) d + i) ↔
      d ∣ (startK + r * inv210 d + i) := by
    have h1 : HMod.hMod (HMod.hMod startK d + r * inv210 d) d = HMod.hMod (startK + r * inv210 d) d := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have hdiv := Nat.div_add_mod (startK + r * inv210 d) d
    constructor
    · intro h
      have heq : startK + r * inv210 d + i = d * ((startK + r * inv210 d) / d) +
          (HMod.hMod (startK + r * inv210 d) d + i) := by omega
      rw [heq]; exact dvd_add (dvd_mul_right _ _) h
    · intro h
      have heq : HMod.hMod (startK + r * inv210 d) d + i =
          (startK + r * inv210 d + i) - d * ((startK + r * inv210 d) / d) := by omega
      rw [heq]; exact Nat.dvd_sub h (dvd_mul_right _ _)
  rw [hmod1]
  have hmul210 : d ∣ (startK + r * inv210 d + i) ↔ d ∣ (210 * (startK + r * inv210 d + i)) := by
    constructor
    · exact fun h => dvd_mul_of_dvd_right h 210
    · exact fun h => hcop.symm.dvd_of_dvd_mul_left h
  rw [hmul210]
  have hdiv210 := Nat.div_add_mod (210 * inv210 d) d
  rw [hinv] at hdiv210
  have heq : 210 * (startK + r * inv210 d + i) = (210 * (startK + i) + r) + d * (r * ((210 * inv210 d) / d)) := by
    have : 210 * (r * inv210 d) = r * (210 * inv210 d) := by ring
    nlinarith
  rw [heq]
  constructor
  · intro h
    have : 210 * (startK + i) + r = (210 * (startK + i) + r + d * (r * ((210 * inv210 d) / d))) -
        d * (r * ((210 * inv210 d) / d)) := by omega
    rw [this]; exact Nat.dvd_sub h (dvd_mul_right _ _)
  · intro h
    exact dvd_add h (dvd_mul_right _ _)

private def sievePrimes11Lit_0 : List ℕ :=
  [
   11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
   571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683,
   691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971,
   977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
   1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
   1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
   1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693,
   1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861,
   1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003,
   2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
   2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311
  ]

private def sievePrimes11Lit_1 : List ℕ :=
  [
   2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
   2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657,
   2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777,
   2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939,
   2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119,
   3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
   3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
   3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767,
   3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923,
   3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093,
   4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259,
   4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447,
   4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621,
   4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
   4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967,
   4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113
  ]

private def sievePrimes11Lit_2 : List ℕ :=
  [
   5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309,
   5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
   5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653,
   5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821,
   5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
   6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
   6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329,
   6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529,
   6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701,
   6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
   6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027,
   7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229,
   7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
   7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589,
   7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757,
   7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949,
   7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161
  ]

private def sievePrimes11Lit_3 : List ℕ :=
  [
   8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317,
   8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537,
   8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699,
   8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861,
   8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043,
   9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227,
   9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413,
   9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587,
   9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767,
   9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929,
   9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139,
   10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303,
   10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499,
   10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691,
   10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889,
   10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087,
   11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279
  ]

private def sievePrimes11Lit_4 : List ℕ :=
  [
   11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483,
   11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699,
   11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887,
   11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049,
   12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251,
   12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433,
   12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589,
   12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781,
   12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967,
   12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151,
   13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337,
   13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553,
   13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723,
   13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907,
   13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143,
   14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369,
   14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549
  ]

private def sievePrimes11Lit_5 : List ℕ :=
  [
   14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731,
   14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887,
   14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101,
   15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277,
   15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443,
   15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643,
   15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803,
   15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007,
   16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217,
   16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427,
   16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631, 16633,
   16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843,
   16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029,
   17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231,
   17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419,
   17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599,
   17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827
  ]

private def sievePrimes11Lit_6 : List ℕ :=
  [
   17837, 17839, 17851, 17863, 17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989,
   18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181, 18191,
   18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367,
   18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541,
   18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793,
   18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051,
   19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259,
   19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441,
   19447, 19457, 19463, 19469, 19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603,
   19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819, 19841,
   19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021,
   20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183,
   20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393,
   20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611,
   20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809,
   20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017,
   21019, 21023, 21031, 21059, 21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193
  ]

private def sievePrimes11Lit_7 : List ℕ :=
  [
   21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401, 21407,
   21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589,
   21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787,
   21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997,
   22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153,
   22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369,
   22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573,
   22613, 22619, 22621, 22637, 22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769,
   22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973, 22993,
   23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159,
   23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357,
   23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593,
   23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767,
   23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957,
   23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109,
   24113, 24121, 24133, 24137, 24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359,
   24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547, 24551
  ]

private def sievePrimes11Lit_8 : List ℕ :=
  [
   24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809,
   24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031,
   25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237,
   25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439,
   25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579, 25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639,
   25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847,
   25849, 25867, 25873, 25889, 25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029,
   26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203, 26209, 26227, 26237, 26249,
   26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431,
   26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513, 26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681,
   26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839,
   26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031,
   27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143, 27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259,
   27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457, 27479, 27481, 27487,
   27509, 27527, 27529, 27539, 27541, 27551, 27581, 27583, 27611, 27617, 27631, 27647, 27653, 27673, 27689, 27691, 27697, 27701, 27733, 27737,
   27739, 27743, 27749, 27751, 27763, 27767, 27773, 27779, 27791, 27793, 27799, 27803, 27809, 27817, 27823, 27827, 27847, 27851, 27883, 27893,
   27901, 27917, 27919, 27941, 27943, 27947, 27953, 27961, 27967, 27983, 27997, 28001, 28019, 28027, 28031, 28051, 28057, 28069, 28081, 28087
  ]

private def sievePrimes11Lit_9 : List ℕ :=
  [
   28097, 28099, 28109, 28111, 28123, 28151, 28163, 28181, 28183, 28201, 28211, 28219, 28229, 28277, 28279, 28283, 28289, 28297, 28307, 28309,
   28319, 28349, 28351, 28387, 28393, 28403, 28409, 28411, 28429, 28433, 28439, 28447, 28463, 28477, 28493, 28499, 28513, 28517, 28537, 28541,
   28547, 28549, 28559, 28571, 28573, 28579, 28591, 28597, 28603, 28607, 28619, 28621, 28627, 28631, 28643, 28649, 28657, 28661, 28663, 28669,
   28687, 28697, 28703, 28711, 28723, 28729, 28751, 28753, 28759, 28771, 28789, 28793, 28807, 28813, 28817, 28837, 28843, 28859, 28867, 28871,
   28879, 28901, 28909, 28921, 28927, 28933, 28949, 28961, 28979, 29009, 29017, 29021, 29023, 29027, 29033, 29059, 29063, 29077, 29101, 29123,
   29129, 29131, 29137, 29147, 29153, 29167, 29173, 29179, 29191, 29201, 29207, 29209, 29221, 29231, 29243, 29251, 29269, 29287, 29297, 29303,
   29311, 29327, 29333, 29339, 29347, 29363, 29383, 29387, 29389, 29399, 29401, 29411, 29423, 29429, 29437, 29443, 29453, 29473, 29483, 29501,
   29527, 29531, 29537, 29567, 29569, 29573, 29581, 29587, 29599, 29611, 29629, 29633, 29641, 29663, 29669, 29671, 29683, 29717, 29723, 29741,
   29753, 29759, 29761, 29789, 29803, 29819, 29833, 29837, 29851, 29863, 29867, 29873, 29879, 29881, 29917, 29921, 29927, 29947, 29959, 29983,
   29989, 30011, 30013, 30029, 30047, 30059, 30071, 30089, 30091, 30097, 30103, 30109, 30113, 30119, 30133, 30137, 30139, 30161, 30169, 30181,
   30187, 30197, 30203, 30211, 30223, 30241, 30253, 30259, 30269, 30271, 30293, 30307, 30313, 30319, 30323, 30341, 30347, 30367, 30389, 30391,
   30403, 30427, 30431, 30449, 30467, 30469, 30491, 30493, 30497, 30509, 30517, 30529, 30539, 30553, 30557, 30559, 30577, 30593, 30631, 30637,
   30643, 30649, 30661, 30671, 30677, 30689, 30697, 30703, 30707, 30713, 30727, 30757, 30763, 30773, 30781, 30803, 30809, 30817, 30829, 30839,
   30841, 30851, 30853, 30859, 30869, 30871, 30881, 30893, 30911, 30931, 30937, 30941, 30949, 30971, 30977, 30983, 31013, 31019, 31033, 31039,
   31051, 31063, 31069, 31079, 31081, 31091, 31121, 31123, 31139, 31147, 31151, 31153, 31159, 31177, 31181, 31183, 31189, 31193, 31219, 31223,
   31231, 31237, 31247, 31249, 31253, 31259, 31267, 31271, 31277, 31307, 31319, 31321, 31327, 31333, 31337, 31357, 31379, 31387, 31391, 31393,
   31397, 31469, 31477, 31481, 31489, 31511, 31513, 31517, 31531, 31541, 31543, 31547, 31567, 31573, 31583, 31601, 31607, 31627, 31643, 31649
  ]

private def sievePrimes11Lit_10 : List ℕ :=
  [
   31657, 31663, 31667, 31687
  ]

def sievePrimes11Lit : List ℕ := sievePrimes11Lit_0 ++ sievePrimes11Lit_1 ++ sievePrimes11Lit_2 ++ sievePrimes11Lit_3 ++ sievePrimes11Lit_4 ++ sievePrimes11Lit_5 ++ sievePrimes11Lit_6 ++ sievePrimes11Lit_7 ++ sievePrimes11Lit_8 ++ sievePrimes11Lit_9 ++ sievePrimes11Lit_10

theorem sievePrimes11Lit_eq : sievePrimes11Lit = (oddPrimesUpTo 31696).drop 3 := by
  decide +kernel

theorem sievePrimes11Lit_props :
    (∀ d ∈ sievePrimes11Lit, 11 ≤ d ∧ d ≤ 31696 ∧ Nat.Prime d) ∧
    (∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 31696 → p ∈ sievePrimes11Lit) ∧
    sievePrimes11Lit.Pairwise (· < ·) := by
  have hop := oddPrimesUpTo_props 31696 (by decide) (by decide)
  have hdrop : oddPrimesUpTo 31696 = 3 :: 5 :: 7 :: sievePrimes11Lit := by
    rw [sievePrimes11Lit_eq]
    have hpre : (oddPrimesUpTo 31696).take 3 = [3, 5, 7] := by decide +kernel
    have hsplit := (List.take_append_drop 3 (oddPrimesUpTo 31696)).symm
    rw [hpre] at hsplit
    simpa only [List.cons_append, List.nil_append] using hsplit
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ oddPrimesUpTo 31696 := by rw [hdrop]; simp [hd]
    have hpw := hop.2.2
    rw [hdrop, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hpw
    have hgt7 : 7 < d := hpw.2.2.1 d hd
    have hp := (hop.1 d hmem).2.2.2
    have hge11 : 11 ≤ d := by
      have hne8 : d ≠ 8 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne9 : d ≠ 9 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have hne10 : d ≠ 10 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    exact ⟨hge11, (hop.1 d hmem).2.2.1, hp⟩
  · intro p hp h11 hle
    have hmem := hop.2.1 p hp (by omega) hle
    rw [hdrop] at hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | rfl | rfl | hin
    · omega
    · omega
    · omega
    · exact hin
  · have hpw := hop.2.2
    rw [hdrop, List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hpw
    exact hpw.2.2.2

inductive MaskList where
  | nil : MaskList
  | cons (d baseOff inv mask : ℕ) (tl : MaskList) : MaskList

def buildML (w startK lim : ℕ) : List ℕ → MaskList
  | [] => .nil
  | d :: tl =>
    if Nat.ble (Nat.mul d d) lim then
      .cons d (Nat.mod startK d) (inv210 d) (prepMaskFast w d) (buildML w startK lim tl)
    else .nil

def sieveML (r : ℕ) : MaskList → ℕ → ℕ
  | .nil, acc => acc
  | .cons d bOff inv m tl, acc =>
    sieveML r tl (Nat.land acc (Nat.shiftRight m (Nat.mod (Nat.add bOff (Nat.mul r inv)) d)))

private theorem sieveML_le (r : ℕ) (ml : MaskList) (acc : ℕ) : sieveML r ml acc ≤ acc := by
  induction ml generalizing acc with
  | nil => exact le_rfl
  | cons d bOff inv m tl ih =>
    exact le_trans (ih _) Nat.and_le_left

private theorem sieveML_testBit (w startK lim r i : ℕ) (ps : List ℕ) (acc : ℕ)
    (hi : i < w) (hps : ∀ d ∈ ps, 11 ≤ d ∧ Nat.Prime d) :
    (sieveML r (buildML w startK lim ps) acc).testBit i = true ↔
      acc.testBit i = true ∧ ∀ d ∈ ps.takeWhile (fun d => Nat.ble (Nat.mul d d) lim),
        ¬ d ∣ (210 * (startK + i) + r) := by
  induction ps generalizing acc with
  | nil => simp [buildML, sieveML]
  | cons d tl ih =>
    have hd := hps d (by simp)
    have htl : ∀ x ∈ tl, 11 ≤ x ∧ Nat.Prime x := fun x hx => hps x (by simp [hx])
    dsimp only [buildML]
    by_cases hle : Nat.ble (Nat.mul d d) lim = true
    · rw [if_pos hle]
      simp only [sieveML, List.takeWhile_cons, hle, ↓reduceIte, List.mem_cons, forall_eq_or_imp]
      rw [ih _ htl, show (Nat.land acc _).testBit i = (acc.testBit i && _ ) from Nat.testBit_and _ _ _,
        Bool.and_eq_true, prepMaskFast_eq]
      have hoff : HMod.hMod (HMod.hMod startK d + r * inv210 d) d < d := Nat.mod_lt _ (by omega)
      change (acc.testBit i = true ∧ ((prepMask w d) >>> HMod.hMod (HMod.hMod startK d + r * inv210 d) d).testBit i = true) ∧ _ ↔ _
      rw [prepMask_shift_testBit w d _ i (by omega) hoff hi, decide_eq_true_eq,
        mod210_dvd_iff d startK r i hd.2 hd.1]
      tauto
    · have hfalse : Nat.ble (Nat.mul d d) lim = false := Bool.eq_false_iff.mpr hle
      rw [if_neg hle, List.takeWhile_cons, hfalse]
      simp [sieveML]

theorem sieveML_iff (sIdx r i : ℕ) (hs : sIdx < 73) (hr : r ∈ R210) (hi : i < W64K)
    (hbig : 160 ≤ sIdx * W64K + i) :
    let ml := buildML W64K (sIdx * W64K) ((sIdx + 1) * SEG_LEN_210) sievePrimes11Lit
    (sieveML r ml fm64K).testBit i = true ↔ Nat.Prime (210 * (sIdx * W64K + i) + r) := by
  dsimp only
  have hsp := sievePrimes11Lit_props
  have hps : ∀ d ∈ sievePrimes11Lit, 11 ≤ d ∧ Nat.Prime d := fun d hd => ⟨(hsp.1 d hd).1, (hsp.1 d hd).2.2⟩
  rw [sieveML_testBit W64K (sIdx * W64K) ((sIdx + 1) * SEG_LEN_210) r i sievePrimes11Lit fm64K hi hps]
  have hfm : fm64K.testBit i = true := halfMaskDef_testBit W64K i hi
  simp only [hfm, true_and]
  set n := 210 * (sIdx * W64K + i) + r
  set lim := (sIdx + 1) * SEG_LEN_210
  have hrlt : r < 210 := R210_lt r hr
  have hrcop : Nat.Coprime r 210 := (R210_spec r hrlt).mp hr
  have hncop : Nat.Coprime n 210 := by
    have : Nat.gcd n 210 = Nat.gcd r 210 := by
      dsimp only [n]
      rw [Nat.add_comm, Nat.mul_comm 210, Nat.gcd_comm, Nat.gcd_add_mul_right_right, Nat.gcd_comm]
    exact this.trans hrcop
  have hn_ge : 33600 ≤ n := by
    have hmul : 210 * 160 ≤ 210 * (sIdx * W64K + i) := Nat.mul_le_mul_left 210 hbig
    dsimp only [n]; omega
  have hn_lt : n < lim := by dsimp only [n, lim, SEG_LEN_210, W64K] at hi ⊢; nlinarith
  constructor
  · intro hndvd
    by_contra hnp
    have hn1 : n ≠ 1 := by omega
    have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1
    have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmin_sq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmin_sq_le : n.minFac * n.minFac ≤ lim := le_trans hmin_sq hn_lt.le
    have hmin_ge11 : 11 ≤ n.minFac := by
      have hnd : ∀ q, 2 ≤ q → q ∣ 210 → ¬ q ∣ n.minFac := fun q hq2 hq210 hqm => by
        have hqn : q ∣ n := dvd_trans hqm hmin_dvd
        have hq1 : q ∣ Nat.gcd n 210 := Nat.dvd_gcd hqn hq210
        rw [hncop] at hq1
        have h1 := Nat.dvd_one.mp hq1
        omega
      have h2 := hnd 2 (by decide) (by decide)
      have h3 := hnd 3 (by decide) (by decide)
      have h5 := hnd 5 (by decide) (by decide)
      have h7 := hnd 7 (by decide) (by decide)
      have hge2 := hmin_p.two_le
      have hne2 : n.minFac ≠ 2 := fun h => h2 (h ▸ dvd_refl _)
      have hne3 : n.minFac ≠ 3 := fun h => h3 (h ▸ dvd_refl _)
      have hne4 : n.minFac ≠ 4 := fun h => h2 (h ▸ ⟨2, rfl⟩)
      have hne5 : n.minFac ≠ 5 := fun h => h5 (h ▸ dvd_refl _)
      have hne6 : n.minFac ≠ 6 := fun h => h2 (h ▸ ⟨3, rfl⟩)
      have hne7 : n.minFac ≠ 7 := fun h => h7 (h ▸ dvd_refl _)
      have hne8 : n.minFac ≠ 8 := fun h => h2 (h ▸ ⟨4, rfl⟩)
      have hne9 : n.minFac ≠ 9 := fun h => h3 (h ▸ ⟨3, rfl⟩)
      have hne10 : n.minFac ≠ 10 := fun h => h2 (h ▸ ⟨5, rfl⟩)
      omega
    have hmin_le : n.minFac ≤ 31696 := by
      by_contra hgt
      push_neg at hgt
      have hsq : 31697 * 31697 ≤ n.minFac * n.minFac := Nat.mul_le_mul hgt hgt
      have hlim_le : lim ≤ 73 * SEG_LEN_210 := Nat.mul_le_mul_right SEG_LEN_210 hs
      dsimp only [SEG_LEN_210] at hlim_le
      omega
    have hmem_lit : n.minFac ∈ sievePrimes11Lit := hsp.2.1 n.minFac hmin_p hmin_ge11 hmin_le
    have hmem_tw : n.minFac ∈ sievePrimes11Lit.takeWhile (fun d => Nat.ble (Nat.mul d d) lim) := by
      have htw_eq : (fun d => Nat.ble (Nat.mul d d) lim) = (fun d => decide (d * d ≤ lim)) := by
        funext d; exact Bool.eq_iff_iff.mpr (by rw [Nat.ble_eq, decide_eq_true_eq]; rfl)
      rw [htw_eq]
      exact mem_takeWhile_of_pairwise hsp.2.2 lim hmem_lit hmin_sq_le
    exact hndvd n.minFac hmem_tw hmin_dvd
  · intro hp d hd hdiv
    have hsub : d ∈ sievePrimes11Lit := List.takeWhile_subset _ hd
    have hd_le : d ≤ 31696 := (hsp.1 d hsub).2.1
    have hd_ge : 11 ≤ d := (hsp.1 d hsub).1
    rcases hp.eq_one_or_self_of_dvd d hdiv with h1 | hself <;> omega

theorem sum_filter_prime_Ico_210 (base h : ℕ) (f : ℕ → ℝ) (v : ℕ → ℕ)
    (hbase : 1 ≤ base)
    (hv : ∀ r ∈ R210, ∀ i < h, (v r).testBit i = true ↔ Nat.Prime (210 * (base + i) + r)) :
    ∑ p ∈ (Finset.Ico (210 * base) (210 * (base + h))).filter Nat.Prime, f p =
      ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * f (210 * (base + i) + r) := by
  have hrhs : ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * f (210 * (base + i) + r) =
      ∑ x ∈ (R210.toFinset ×ˢ range h).filter (fun x => (v x.1).testBit x.2 = true),
        f (210 * (base + x.2) + x.1) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    unfold bitVal
    cases (v r).testBit i <;> simp
  rw [hrhs]
  symm
  refine Finset.sum_nbij' (fun x => 210 * (base + x.2) + x.1) (fun p => (HMod.hMod p 210, p / 210 - base)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product, List.mem_toFinset, mem_range, mem_Ico] at hx ⊢
    have hrlt : x.1 < 210 := R210_lt x.1 hx.1.1
    exact ⟨⟨by omega, by omega⟩, (hv x.1 hx.1.1 x.2 hx.1.2).mp hx.2⟩
  · intro p hp
    simp only [mem_filter, mem_Ico, mem_product, List.mem_toFinset, mem_range] at hp ⊢
    have hp_ge : 210 ≤ p := by omega
    have hcop : Nat.Coprime p 210 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hgd : Nat.gcd p 210 ∣ p := Nat.gcd_dvd_left p 210
      have hg2 : Nat.gcd p 210 ∣ 210 := Nat.gcd_dvd_right p 210
      rcases hp.2.eq_one_or_self_of_dvd _ hgd with h1 | hself
      · exact h1
      · have hle := Nat.le_of_dvd (by decide) (hself ▸ hg2)
        have h210 : ¬ Nat.Prime 210 := fun h => by
          rcases h.eq_one_or_self_of_dvd 2 ⟨105, rfl⟩ with h1 | h1 <;> omega
        have hne210 : p ≠ 210 := fun h => h210 (h ▸ hp.2)
        omega
    have hrmod_lt : HMod.hMod p 210 < 210 := Nat.mod_lt p (by decide)
    have hrmod_cop : Nat.Coprime (HMod.hMod p 210) 210 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hrec : Nat.gcd 210 p = Nat.gcd (HMod.hMod p 210) 210 := Nat.gcd_rec 210 p
      rw [← hrec, Nat.gcd_comm]
      exact hcop.gcd_eq_one
    have hrmem : HMod.hMod p 210 ∈ R210 := (R210_spec _ hrmod_lt).mpr hrmod_cop
    have hdm := Nat.div_add_mod p 210
    have hq_ge : base ≤ p / 210 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    have hq_lt : p / 210 < base + h := Nat.div_lt_of_lt_mul (by omega)
    refine ⟨⟨hrmem, by omega⟩, (hv _ hrmem (p / 210 - base) (by omega)).mpr ?_⟩
    have heq : 210 * (base + (p / 210 - base)) + HMod.hMod p 210 = p := by omega
    rw [heq]; exact hp.2
  · intro x hx
    simp only [mem_filter, mem_product, List.mem_toFinset, mem_range] at hx
    have hrlt : x.1 < 210 := R210_lt x.1 hx.1.1
    ext
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    · rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hrlt]; omega
  · intro p hp
    simp only [mem_filter, mem_Ico] at hp
    have hdm := Nat.div_add_mod p 210
    have hq_ge : base ≤ p / 210 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    omega
  · intro x _; rfl

-- ============================================================
-- 9c. State, Step Soundness, Whole-Segment Folding & Packed Tree Walk
-- ============================================================

structure St where
  a : ℕ
  sb : ℕ
  s_lo : ℕ
  s_hi : ℕ
  l_lo : ℕ
  l_hi : ℕ
  ll_lo : ℕ
  ll_hi : ℕ
  deriving DecidableEq

def Valid (q : St) : Prop :=
  A0_210 ≤ q.a ∧ 210 ∣ q.a ∧
  1 ≤ q.sb ∧ q.a ≤ q.sb * q.sb ∧
  SCALE ≤ q.l_lo ∧ q.l_lo ≤ q.l_hi ∧
  (q.s_lo : ℝ) / (SCALE : ℝ) ≤ primeRecipSum q.a ∧
  primeRecipSum q.a ≤ (q.s_hi : ℝ) / (SCALE : ℝ) ∧
  (q.l_lo : ℝ) / (SCALE : ℝ) ≤ Real.log (q.a : ℝ) ∧
  Real.log (q.a : ℝ) ≤ (q.l_hi : ℝ) / (SCALE : ℝ) ∧
  (q.ll_lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((q.l_lo : ℝ) / (SCALE : ℝ)) ∧
  Real.log ((q.l_hi : ℝ) / (SCALE : ℝ)) ≤ (q.ll_hi : ℝ) / (SCALE : ℝ)

def Cover (a : ℕ) : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ (6 : ℕ) < x → x ≤ (a : ℝ) → x ≤ (10 : ℝ) ^ (9 : ℕ) →
    Real.log (Real.log x) + M_const - 2964e-9 / Real.log x ≤ primeRecipSum ⌈x⌉₊ ∧
    primeRecipSum ⌈x⌉₊ ≤ Real.log (Real.log x) + M_const + (2 : ℝ) / (√x * Real.log x)

def initSt210 : St :=
  { a := 33600, sb := 184, s_lo := 2606008334556041, s_hi := 2606008334559637, l_lo := 10422281345951168, l_hi := 10422281345951563, ll_lo := 2343945951512297, ll_hi := 2343945951512430 }

theorem initSt210_valid : Valid initSt210 ∧ Cover initSt210.a := by
  have hs := primeRecipSum_33600_bounds
  have hl := log33k_bounds
  have hll := ll33k_bounds
  refine ⟨⟨le_rfl, ⟨160, by decide⟩, by decide, by decide, by decide, by decide,
    hs.1, hs.2, hl.1, hl.2, hll.1, hll.2⟩, ?_⟩
  intro x hx1 hx2 _
  have hA : (initSt210.a : ℝ) = 33600 := by norm_num [initSt210]
  linarith [show (10 : ℝ) ^ (6 : ℕ) = 1000000 by norm_num]

def stepCell210 (q : St) (h c poff : ℕ) : St :=
  let a := q.a
  let d := Nat.mul 210 h
  let b := Nat.add a d
  let a1 := Nat.add a 1
  let b1 := Nat.sub b 1
  let m := Nat.add a (Nat.mul 105 h)
  let num := Nat.sub (Nat.mul c b) poff
  let numS := Nat.mul num SCALE
  let inc_lo := Nat.div numS (Nat.mul m m)
  let a1b1 := Nat.mul a1 b1
  let inc_hi := Nat.div (Nat.sub (Nat.add numS a1b1) 1) a1b1
  let s := Nat.add a b
  let nl_lo := Nat.add q.l_lo (Nat.div (Nat.mul (Nat.mul 2 SCALE) d) s)
  let ab2 := Nat.mul (Nat.mul 2 a) b
  let nl_hi := Nat.add q.l_hi (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul SCALE d) s) ab2) 1) ab2)
  let dl_lo := Nat.sub nl_lo q.l_lo
  let sl_lo := Nat.add nl_lo q.l_lo
  let dl_hi := Nat.sub nl_hi q.l_hi
  let sl_hi := Nat.add nl_hi q.l_hi
  let nll_lo := Nat.add q.ll_lo (Nat.div (Nat.mul (Nat.mul 2 SCALE) dl_lo) sl_lo)
  let l2 := Nat.mul (Nat.mul 2 q.l_hi) nl_hi
  let nll_hi := Nat.add q.ll_hi (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.mul SCALE dl_hi) sl_hi) l2) 1) l2)
  let nsb := if Nat.ble b (Nat.mul q.sb q.sb) then q.sb else Nat.add q.sb 1
  { a := b, sb := nsb, s_lo := Nat.add q.s_lo inc_lo, s_hi := Nat.add q.s_hi inc_hi,
    l_lo := nl_lo, l_hi := nl_hi, ll_lo := nll_lo, ll_hi := nll_hi }

def checkGood (q nst : St) : Bool :=
  if Nat.ble nst.a 1000000 || Nat.ble 1000000000 q.a then
    Nat.ble nst.a (Nat.mul nst.sb nst.sb) && Nat.ble nst.s_lo nst.s_hi && Nat.ble nst.l_lo nst.l_hi && Nat.ble nst.ll_lo nst.ll_hi
  else
    let sub_lo := Nat.div 2964000000000000000000000 nst.l_hi
    let add_hi := Nat.div 2000000000000000000000000000000 (Nat.mul nst.sb nst.l_hi)
    Nat.ble nst.a (Nat.mul nst.sb nst.sb) && Nat.ble (Nat.add nst.ll_hi M_hi_val) (Nat.add q.s_lo sub_lo) && Nat.ble nst.s_hi (Nat.add (Nat.add q.ll_lo M_lo_val) add_hi)

theorem step210_sound (q : St) (h : ℕ) (v : ℕ → ℕ) (hh : 1 ≤ h)
    (hq : Valid q) (hcov : Cover q.a)
    (hv : ∀ r ∈ R210, ∀ i < h, (v r).testBit i = true ↔ Nat.Prime (210 * (q.a / 210 + i) + r))
    (hgood : checkGood q (stepCell210 q h
      (∑ r ∈ R210.toFinset, ∑ i ∈ range h, bitVal (v r) i)
      (∑ r ∈ R210.toFinset, (r * (∑ i ∈ range h, bitVal (v r) i) + 210 * (∑ i ∈ range h, i * bitVal (v r) i)))) = true) :
    let nst := stepCell210 q h
      (∑ r ∈ R210.toFinset, ∑ i ∈ range h, bitVal (v r) i)
      (∑ r ∈ R210.toFinset, (r * (∑ i ∈ range h, bitVal (v r) i) + 210 * (∑ i ∈ range h, i * bitVal (v r) i)))
    Valid nst ∧ Cover nst.a := by
  rcases hq with ⟨haA0, ha210, hsb1, hsb_sq, hl1, hl_le, hs_lo, hs_hi, hl_lo, hl_hi, hll_lo, hll_hi⟩
  set c := ∑ r ∈ R210.toFinset, ∑ i ∈ range h, bitVal (v r) i
  set poff := ∑ r ∈ R210.toFinset, (r * (∑ i ∈ range h, bitVal (v r) i) + 210 * (∑ i ∈ range h, i * bitVal (v r) i))
  set nst := stepCell210 q h c poff
  set a := q.a
  set b := a + 210 * h
  set a1 := a + 1
  set b1 := b - 1
  set m := a + 105 * h
  have hSpos : (0 : ℝ) < (SCALE : ℝ) := by positivity
  have ha_pos : 0 < a := by dsimp [a, A0_210] at haA0 ⊢; omega
  have hb_pos : 0 < b := by omega
  have hbase_eq : 210 * (a / 210) = a := by
    obtain ⟨k, hk⟩ := ha210; omega
  have hbase1 : 1 ≤ a / 210 := by dsimp [a, A0_210] at haA0 ⊢; omega
  have hsum_ico : ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * (1 / ((a + 210 * i + r : ℕ) : ℝ)) := by
    have h1 := sum_filter_prime_Ico_210 (a / 210) h (fun p => (1 : ℝ) / (p : ℝ)) v hbase1 hv
    have heq2 : 210 * (a / 210 + h) = b := by dsimp [b]; omega
    rw [hbase_eq, heq2] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    have heq3 : 210 * (a / 210 + i) + r = a + 210 * i + r := by omega
    rw [heq3]
  have hprime_split : primeRecipSum b = primeRecipSum a + ∑ p ∈ (Finset.Ico a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    unfold primeRecipSum
    have hr1 : Finset.range b = Finset.Ico 0 b := (Nat.Ico_zero_eq_range b).symm
    have hr2 : Finset.range a = Finset.Ico 0 a := (Nat.Ico_zero_eq_range a).symm
    rw [hr1, hr2, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    symm
    exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
  have hpoff_eq : poff = ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (210 * i + r) * bitVal (v r) i := by
    dsimp only [poff]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpoff_le : poff ≤ c * b := by
    rw [hpoff_eq]
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hrlt : r < 210 := R210_lt r (List.mem_toFinset.mp hr)
    have hi' : i < h := mem_range.mp hi
    have hle : 210 * i + r ≤ b := by dsimp [b]; omega
    rw [Nat.mul_comm (210 * i + r)]
    exact Nat.mul_le_mul_left _ hle
  have hnum_cast : ((c * b - poff : ℕ) : ℝ) =
      ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * ((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hpoff_le, hpoff_eq]
    dsimp only [c]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hinc_lo_real : ((c * b - poff : ℕ) : ℝ) / ((m : ℝ) ^ 2) ≤
      ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * (1 / ((a + 210 * i + r : ℕ) : ℝ)) := by
    rw [hnum_cast, Finset.sum_div]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hbv : (0 : ℝ) ≤ (bitVal (v r) i : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by dsimp [m]; omega : 0 < m)
    have hp_pos : (0 : ℝ) < ((a + 210 * i + r : ℕ) : ℝ) := by positivity
    have hpt : ((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / ((m : ℝ) ^ 2) ≤ 1 / ((a + 210 * i + r : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hp_pos]
      have h2m : (a : ℝ) + (b : ℝ) = 2 * (m : ℝ) := by
        have : a + b = 2 * m := by dsimp [b, m]; omega
        exact_mod_cast this
      push_cast
      have hsq := sq_nonneg ((m : ℝ) - ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ)))
      have hid : ((b : ℝ) - (210 * (i : ℝ) + (r : ℝ))) * ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ)) +
          ((m : ℝ) - ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ))) ^ 2 = (m : ℝ) ^ 2 := by
        have hb_eq : (b : ℝ) = 2 * (m : ℝ) - (a : ℝ) := by linarith
        rw [hb_eq]; ring
      linarith
    calc (bitVal (v r) i : ℝ) * ((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / (m : ℝ) ^ 2
        = (bitVal (v r) i : ℝ) * (((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / (m : ℝ) ^ 2) := by ring
      _ ≤ (bitVal (v r) i : ℝ) * (1 / ((a + 210 * i + r : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hpt hbv
  have hinc_hi_real : ∑ r ∈ R210.toFinset, ∑ i ∈ range h, (bitVal (v r) i : ℝ) * (1 / ((a + 210 * i + r : ℕ) : ℝ)) ≤
      ((c * b - poff : ℕ) : ℝ) / ((a1 : ℝ) * (b1 : ℝ)) := by
    rw [hnum_cast, Finset.sum_div]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hrlt : r < 210 := R210_lt r (List.mem_toFinset.mp hr)
    have hr1 : 1 ≤ r := by
      have hcop := (R210_spec r hrlt).mp (List.mem_toFinset.mp hr)
      by_contra h0; push Not at h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hcop; exact absurd hcop (by decide)
    have hi' : i < h := mem_range.mp hi
    have hbv : (0 : ℝ) ≤ (bitVal (v r) i : ℝ) := by positivity
    have ha1_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast (by dsimp [a1]; omega : 0 < a1)
    have hb1_pos : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast (by dsimp [b1, b]; omega : 0 < b1)
    have hp_pos : (0 : ℝ) < ((a + 210 * i + r : ℕ) : ℝ) := by positivity
    have hpt : 1 / ((a + 210 * i + r : ℕ) : ℝ) ≤ ((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / ((a1 : ℝ) * (b1 : ℝ)) := by
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      have hge1 : (a1 : ℝ) ≤ ((a + 210 * i + r : ℕ) : ℝ) := by
        exact_mod_cast (show a1 ≤ a + 210 * i + r by dsimp [a1]; omega)
      have hle1 : ((a + 210 * i + r : ℕ) : ℝ) ≤ (b1 : ℝ) := by
        exact_mod_cast (show a + 210 * i + r ≤ b1 by dsimp [b1, b]; omega)
      have hab : (a1 : ℝ) + (b1 : ℝ) = (a : ℝ) + (b : ℝ) := by
        have : a1 + b1 = a + b := by dsimp [a1, b1, b]; omega
        exact_mod_cast this
      push_cast at hge1 hle1 ⊢
      have hprod_nn : (0 : ℝ) ≤ (((a : ℝ) + 210 * (i : ℝ) + (r : ℝ)) - (a1 : ℝ)) *
          ((b1 : ℝ) - ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ))) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : ((b : ℝ) - (210 * (i : ℝ) + (r : ℝ))) * ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ)) -
          (a1 : ℝ) * (b1 : ℝ) =
          (((a : ℝ) + 210 * (i : ℝ) + (r : ℝ)) - (a1 : ℝ)) *
          ((b1 : ℝ) - ((a : ℝ) + 210 * (i : ℝ) + (r : ℝ))) := by
        have hb_eq : (b : ℝ) = (a1 : ℝ) + (b1 : ℝ) - (a : ℝ) := by linarith
        rw [hb_eq]; ring
      linarith
    calc (bitVal (v r) i : ℝ) * (1 / ((a + 210 * i + r : ℕ) : ℝ))
        ≤ (bitVal (v r) i : ℝ) * (((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / ((a1 : ℝ) * (b1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpt hbv
      _ = (bitVal (v r) i : ℝ) * ((b : ℝ) - ((210 * i + r : ℕ) : ℝ)) / ((a1 : ℝ) * (b1 : ℝ)) := by ring
  have hnst_a : nst.a = b := rfl
  have hnst_s_lo : nst.s_lo = q.s_lo + (c * b - poff) * SCALE / (m * m) := rfl
  have hnst_s_hi : nst.s_hi = q.s_hi + ((c * b - poff) * SCALE + a1 * b1 - 1) / (a1 * b1) := rfl
  have hnst_l_lo : nst.l_lo = q.l_lo + 2 * SCALE * (210 * h) / (a + b) := rfl
  have hnst_l_hi : nst.l_hi = q.l_hi + (SCALE * (210 * h) * (a + b) + 2 * a * b - 1) / (2 * a * b) := rfl
  have hnst_ll_lo : nst.ll_lo = q.ll_lo + 2 * SCALE * (nst.l_lo - q.l_lo) / (nst.l_lo + q.l_lo) := rfl
  have hnst_ll_hi : nst.ll_hi = q.ll_hi + (SCALE * (nst.l_hi - q.l_hi) * (nst.l_hi + q.l_hi) + 2 * q.l_hi * nst.l_hi - 1) / (2 * q.l_hi * nst.l_hi) := rfl
  have hns_lo : (nst.s_lo : ℝ) / (SCALE : ℝ) ≤ primeRecipSum b := by
    rw [hnst_s_lo, hprime_split, hsum_ico, Nat.cast_add, add_div]
    have hfl : (((c * b - poff) * SCALE / (m * m) : ℕ) : ℝ) / (SCALE : ℝ) ≤
        ((c * b - poff : ℕ) : ℝ) / (m : ℝ) ^ 2 := by
      rw [div_le_iff₀ hSpos]
      have h1 := div_floor_le ((c * b - poff) * SCALE) (m * m) (Nat.mul_pos (by dsimp [m]; omega) (by dsimp [m]; omega))
      calc (((c * b - poff) * SCALE / (m * m) : ℕ) : ℝ)
          ≤ (((c * b - poff) * SCALE : ℕ) : ℝ) / ((m * m : ℕ) : ℝ) := h1
        _ = ((c * b - poff : ℕ) : ℝ) / (m : ℝ) ^ 2 * (SCALE : ℝ) := by push_cast; ring
    linarith
  have hns_hi : primeRecipSum b ≤ (nst.s_hi : ℝ) / (SCALE : ℝ) := by
    rw [hnst_s_hi, hprime_split, hsum_ico, Nat.cast_add, add_div]
    have hce : ((c * b - poff : ℕ) : ℝ) / ((a1 : ℝ) * (b1 : ℝ)) ≤
        ((((c * b - poff) * SCALE + a1 * b1 - 1) / (a1 * b1) : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      have ha1b1 : 0 < a1 * b1 := Nat.mul_pos (by dsimp [a1]; omega) (by dsimp [b1, b]; omega)
      have h1 := le_div_ceil ((c * b - poff) * SCALE) (a1 * b1) ha1b1
      calc ((c * b - poff : ℕ) : ℝ) / ((a1 : ℝ) * (b1 : ℝ)) * (SCALE : ℝ)
          = (((c * b - poff) * SCALE : ℕ) : ℝ) / ((a1 * b1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((((c * b - poff) * SCALE + a1 * b1 - 1) / (a1 * b1) : ℕ) : ℝ) := h1
    linarith
  have hnl_lo : (nst.l_lo : ℝ) / (SCALE : ℝ) ≤ Real.log (b : ℝ) := by
    rw [hnst_l_lo, Nat.cast_add, add_div]
    have hstep := log_step_lower (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast ha_pos)
      (by exact_mod_cast (show a ≤ b by omega))
    have hfl : ((2 * SCALE * (210 * h) / (a + b) : ℕ) : ℝ) / (SCALE : ℝ) ≤
        2 * ((b : ℝ) - (a : ℝ)) / ((a : ℝ) + (b : ℝ)) := by
      rw [div_le_iff₀ hSpos]
      have h1 := div_floor_le (2 * SCALE * (210 * h)) (a + b) (by omega)
      have hba : (b : ℝ) - (a : ℝ) = ((210 * h : ℕ) : ℝ) := by dsimp [b]; push_cast; ring
      calc ((2 * SCALE * (210 * h) / (a + b) : ℕ) : ℝ)
          ≤ ((2 * SCALE * (210 * h) : ℕ) : ℝ) / ((a + b : ℕ) : ℝ) := h1
        _ = 2 * ((b : ℝ) - (a : ℝ)) / ((a : ℝ) + (b : ℝ)) * (SCALE : ℝ) := by rw [hba]; push_cast; ring
    linarith
  have hnl_hi : Real.log (b : ℝ) ≤ (nst.l_hi : ℝ) / (SCALE : ℝ) := by
    rw [hnst_l_hi]
    conv_rhs => rw [Nat.cast_add, add_div]
    have hstep := log_step_upper (a := (a : ℝ)) (b := (b : ℝ)) (by exact_mod_cast ha_pos)
      (by exact_mod_cast (show a ≤ b by omega))
    have hce : ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ)) ≤
        (((SCALE * (210 * h) * (a + b) + 2 * a * b - 1) / (2 * a * b) : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      have h1 := le_div_ceil (SCALE * (210 * h) * (a + b)) (2 * a * b) (by positivity)
      have hba : (b : ℝ) - (a : ℝ) = ((210 * h : ℕ) : ℝ) := by dsimp [b]; push_cast; ring
      calc ((b : ℝ) - (a : ℝ)) * ((a : ℝ) + (b : ℝ)) / (2 * (a : ℝ) * (b : ℝ)) * (SCALE : ℝ)
          = ((SCALE * (210 * h) * (a + b) : ℕ) : ℝ) / ((2 * a * b : ℕ) : ℝ) := by rw [hba]; push_cast; ring
        _ ≤ (((SCALE * (210 * h) * (a + b) + 2 * a * b - 1) / (2 * a * b) : ℕ) : ℝ) := h1
    linarith
  have hnl_le : nst.l_lo ≤ nst.l_hi := by
    have hr : (nst.l_lo : ℝ) / (SCALE : ℝ) ≤ (nst.l_hi : ℝ) / (SCALE : ℝ) := le_trans hnl_lo hnl_hi
    have : (nst.l_lo : ℝ) ≤ (nst.l_hi : ℝ) := (div_le_div_iff_of_pos_right hSpos).mp hr
    exact_mod_cast this
  have hnl_ge_q : q.l_lo ≤ nst.l_lo := by rw [hnst_l_lo]; exact Nat.le_add_right _ _
  have hnl_hi_ge_q : q.l_hi ≤ nst.l_hi := by rw [hnst_l_hi]; exact Nat.le_add_right _ _
  have hnll_lo : (nst.ll_lo : ℝ) / (SCALE : ℝ) ≤ Real.log ((nst.l_lo : ℝ) / (SCALE : ℝ)) := by
    rw [hnst_ll_lo, Nat.cast_add, add_div]
    set nl_lo := nst.l_lo
    have hq_pos : (0 : ℝ) < (q.l_lo : ℝ) / (SCALE : ℝ) := by
      have : (0 : ℝ) < (q.l_lo : ℝ) := by exact_mod_cast (by dsimp [SCALE] at hl1; omega : 0 < q.l_lo)
      positivity
    have hstep := log_step_lower hq_pos
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnl_ge_q) hSpos.le)
    have hfl : ((2 * SCALE * (nl_lo - q.l_lo) / (nl_lo + q.l_lo) : ℕ) : ℝ) / (SCALE : ℝ) ≤
        2 * ((nl_lo : ℝ) / (SCALE : ℝ) - (q.l_lo : ℝ) / (SCALE : ℝ)) /
          ((q.l_lo : ℝ) / (SCALE : ℝ) + (nl_lo : ℝ) / (SCALE : ℝ)) := by
      rw [div_le_iff₀ hSpos]
      have h1 := div_floor_le (2 * SCALE * (nl_lo - q.l_lo)) (nl_lo + q.l_lo) (by dsimp [SCALE] at hl1; omega)
      have hsub : ((nl_lo - q.l_lo : ℕ) : ℝ) = (nl_lo : ℝ) - (q.l_lo : ℝ) := Nat.cast_sub hnl_ge_q
      have hsum_ne : (q.l_lo : ℝ) + (nl_lo : ℝ) ≠ 0 := by
        have : (0 : ℝ) < (q.l_lo : ℝ) := by exact_mod_cast (by dsimp [SCALE] at hl1; omega : 0 < q.l_lo)
        positivity
      calc ((2 * SCALE * (nl_lo - q.l_lo) / (nl_lo + q.l_lo) : ℕ) : ℝ)
          ≤ ((2 * SCALE * (nl_lo - q.l_lo) : ℕ) : ℝ) / ((nl_lo + q.l_lo : ℕ) : ℝ) := h1
        _ = 2 * ((nl_lo : ℝ) / (SCALE : ℝ) - (q.l_lo : ℝ) / (SCALE : ℝ)) /
            ((q.l_lo : ℝ) / (SCALE : ℝ) + (nl_lo : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ) := by
          push_cast; rw [hsub]; field_simp [hSpos.ne', hsum_ne]; ring
    linarith
  have hnll_hi : Real.log ((nst.l_hi : ℝ) / (SCALE : ℝ)) ≤ (nst.ll_hi : ℝ) / (SCALE : ℝ) := by
    rw [hnst_ll_hi, Nat.cast_add, add_div]
    set nl_hi := nst.l_hi
    have hq_pos : (0 : ℝ) < (q.l_hi : ℝ) / (SCALE : ℝ) := by
      have : (0 : ℝ) < (q.l_hi : ℝ) := by exact_mod_cast (by dsimp [SCALE] at hl1; omega : 0 < q.l_hi)
      positivity
    have hstep := log_step_upper hq_pos
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnl_hi_ge_q) hSpos.le)
    have hce : ((nl_hi : ℝ) / (SCALE : ℝ) - (q.l_hi : ℝ) / (SCALE : ℝ)) *
          ((q.l_hi : ℝ) / (SCALE : ℝ) + (nl_hi : ℝ) / (SCALE : ℝ)) /
          (2 * ((q.l_hi : ℝ) / (SCALE : ℝ)) * ((nl_hi : ℝ) / (SCALE : ℝ))) ≤
        (((SCALE * (nl_hi - q.l_hi) * (nl_hi + q.l_hi) + 2 * q.l_hi * nl_hi - 1) / (2 * q.l_hi * nl_hi) : ℕ) : ℝ) / (SCALE : ℝ) := by
      rw [le_div_iff₀ hSpos]
      have hden_pos : 0 < 2 * q.l_hi * nl_hi :=
        Nat.mul_pos (Nat.mul_pos (by decide) (by dsimp [SCALE] at hl1; omega)) (by dsimp [SCALE] at hl1; omega)
      have h1 := le_div_ceil (SCALE * (nl_hi - q.l_hi) * (nl_hi + q.l_hi)) (2 * q.l_hi * nl_hi) hden_pos
      have hsub : ((nl_hi - q.l_hi : ℕ) : ℝ) = (nl_hi : ℝ) - (q.l_hi : ℝ) := Nat.cast_sub hnl_hi_ge_q
      have hqne : (q.l_hi : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [SCALE] at hl1; omega : q.l_hi ≠ 0)
      have hnlne : (nl_hi : ℝ) ≠ 0 := by exact_mod_cast (by dsimp [SCALE] at hl1; omega : nl_hi ≠ 0)
      calc ((nl_hi : ℝ) / (SCALE : ℝ) - (q.l_hi : ℝ) / (SCALE : ℝ)) *
            ((q.l_hi : ℝ) / (SCALE : ℝ) + (nl_hi : ℝ) / (SCALE : ℝ)) /
            (2 * ((q.l_hi : ℝ) / (SCALE : ℝ)) * ((nl_hi : ℝ) / (SCALE : ℝ))) * (SCALE : ℝ)
          = ((SCALE * (nl_hi - q.l_hi) * (nl_hi + q.l_hi) : ℕ) : ℝ) / ((2 * q.l_hi * nl_hi : ℕ) : ℝ) := by
            push_cast; rw [hsub]; field_simp [hSpos.ne', hqne, hnlne]; ring
        _ ≤ (((SCALE * (nl_hi - q.l_hi) * (nl_hi + q.l_hi) + 2 * q.l_hi * nl_hi - 1) / (2 * q.l_hi * nl_hi) : ℕ) : ℝ) := h1
    linarith
  have hnsb1 : 1 ≤ nst.sb := by
    have hnst_sb : nst.sb = if Nat.ble b (q.sb * q.sb) then q.sb else q.sb + 1 := rfl
    rw [hnst_sb]; split_ifs <;> omega
  have hnsb_sq : nst.a ≤ nst.sb * nst.sb := by
    unfold checkGood at hgood
    split_ifs at hgood
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hgood; exact hgood.1.1.1
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hgood; exact hgood.1.1
  have hvalid : Valid nst := by
    refine ⟨by rw [hnst_a]; dsimp [b]; omega, ?_, hnsb1, hnsb_sq, le_trans hl1 hnl_ge_q, hnl_le, hns_lo, hns_hi, hnl_lo, hnl_hi, hnll_lo, hnll_hi⟩
    obtain ⟨k, hk⟩ := ha210
    exact ⟨k + h, by rw [hnst_a]; dsimp [b, a] at *; omega⟩
  refine ⟨hvalid, ?_⟩
  intro x hx1 hx2 hx9
  by_cases hxa : x ≤ (a : ℝ)
  · exact hcov x hx1 hxa hx9
  · push Not at hxa
    have hna : nst.a = b := rfl
    rw [hna] at hx2
    have hb_gt : 1000000 < b := by
      have : (1000000 : ℝ) < (b : ℝ) := by
        have h106 : (10 : ℝ) ^ (6 : ℕ) = 1000000 := by norm_num
        linarith
      exact_mod_cast this
    have ha_lt : a < 1000000000 := by
      have : (a : ℝ) < 1000000000 := by
        have h109 : (10 : ℝ) ^ (9 : ℕ) = 1000000000 := by norm_num
        linarith
      exact_mod_cast this
    have hgood' : nst.ll_hi + M_hi_val ≤ q.s_lo + 2964000000000000000000000 / nst.l_hi ∧
        nst.s_hi ≤ q.ll_lo + M_lo_val + 2000000000000000000000000000000 / (nst.sb * nst.l_hi) := by
      unfold checkGood at hgood
      have hcond : (Nat.ble nst.a 1000000 || Nat.ble 1000000000 q.a) = false := by
        rw [hnst_a, Bool.or_eq_false_iff]
        constructor
        · rw [Bool.eq_false_iff]; intro hc; rw [Nat.ble_eq] at hc; omega
        · rw [Bool.eq_false_iff]; intro hc; rw [Nat.ble_eq] at hc; dsimp [a] at ha_lt; omega
      rw [hcond] at hgood
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hgood
      exact ⟨hgood.1.2, hgood.2⟩
    have ha_le_ceil : a ≤ ⌈x⌉₊ := by
      have : (a : ℝ) ≤ (⌈x⌉₊ : ℝ) := le_trans hxa.le (Nat.le_ceil x)
      exact_mod_cast this
    have hceil_le_b : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hx2
    have hS_mono1 : primeRecipSum a ≤ primeRecipSum ⌈x⌉₊ := by
      unfold primeRecipSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      simp only [mem_filter, mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hS_mono2 : primeRecipSum ⌈x⌉₊ ≤ primeRecipSum b := by
      unfold primeRecipSum
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro p hp
      simp only [mem_filter, mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hx_pos : (0 : ℝ) < x := lt_trans (by positivity) hx1
    have hlog_a_ge1 : (1 : ℝ) ≤ Real.log (a : ℝ) :=
      le_trans ((one_le_div hSpos).mpr (by exact_mod_cast hl1)) hl_lo
    have hlog_a_le_x : Real.log (a : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast ha_pos) hxa.le
    have hlog_x_le_b : Real.log x ≤ Real.log (b : ℝ) := Real.log_le_log hx_pos hx2
    have hlog_x_pos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one (le_trans hlog_a_ge1 hlog_a_le_x)
    have hll_mono1 : Real.log ((q.l_lo : ℝ) / (SCALE : ℝ)) ≤ Real.log (Real.log x) := by
      have hpos : (0 : ℝ) < (q.l_lo : ℝ) / (SCALE : ℝ) :=
        lt_of_lt_of_le zero_lt_one ((one_le_div hSpos).mpr (by exact_mod_cast hl1))
      exact Real.log_le_log hpos (le_trans hl_lo hlog_a_le_x)
    have hll_mono2 : Real.log (Real.log x) ≤ Real.log ((nst.l_hi : ℝ) / (SCALE : ℝ)) :=
      Real.log_le_log hlog_x_pos (le_trans hlog_x_le_b hnl_hi)
    have hM := M_bounds
    have hnl_hi_pos : 0 < nst.l_hi := by dsimp [SCALE] at hl1; omega
    constructor
    · have hsub_le : ((2964000000000000000000000 / nst.l_hi : ℕ) : ℝ) / (SCALE : ℝ) ≤
          2964e-9 / Real.log x := by
        have hfl := div_floor_le 2964000000000000000000000 nst.l_hi hnl_hi_pos
        have h1 : ((2964000000000000000000000 / nst.l_hi : ℕ) : ℝ) / (SCALE : ℝ) ≤
            2964e-9 / ((nst.l_hi : ℝ) / (SCALE : ℝ)) := by
          rw [div_le_iff₀ hSpos]
          calc ((2964000000000000000000000 / nst.l_hi : ℕ) : ℝ)
              ≤ (2964000000000000000000000 : ℝ) / (nst.l_hi : ℝ) := hfl
            _ = 2964e-9 / ((nst.l_hi : ℝ) / (SCALE : ℝ)) * (SCALE : ℝ) := by
                dsimp [SCALE]; push_cast; field_simp; ring
        have h2 : 2964e-9 / ((nst.l_hi : ℝ) / (SCALE : ℝ)) ≤ 2964e-9 / Real.log x :=
          div_le_div_of_nonneg_left (by norm_num) hlog_x_pos (le_trans hlog_x_le_b hnl_hi)
        exact le_trans h1 h2
      have hnat_r : ((nst.ll_hi : ℝ) + (M_hi_val : ℝ)) / (SCALE : ℝ) ≤
          ((q.s_lo : ℝ) + ((2964000000000000000000000 / nst.l_hi : ℕ) : ℝ)) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgood'.1) hSpos.le
      simp only [add_div] at hnat_r
      linarith only [hll_mono2, hnll_hi, hM.2, hsub_le, hnat_r, hs_lo, hS_mono1]
    · have hsqrt_le : √x ≤ (nst.sb : ℝ) := by
        have h1 : √x ≤ √(b : ℝ) := Real.sqrt_le_sqrt hx2
        have h2 : (b : ℝ) ≤ (nst.sb : ℝ) ^ 2 := by
          have hcast : (b : ℝ) ≤ (nst.sb : ℝ) * (nst.sb : ℝ) := by exact_mod_cast hnsb_sq
          linarith only [hcast, sq (nst.sb : ℝ)]
        have h3 : √(b : ℝ) ≤ (nst.sb : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; exact h2
        exact le_trans h1 h3
      have hadd_le : ((2000000000000000000000000000000 / (nst.sb * nst.l_hi) : ℕ) : ℝ) / (SCALE : ℝ) ≤
          (2 : ℝ) / (√x * Real.log x) := by
        have hden_pos : 0 < nst.sb * nst.l_hi := Nat.mul_pos (by omega) hnl_hi_pos
        have hfl := div_floor_le 2000000000000000000000000000000 (nst.sb * nst.l_hi) hden_pos
        have h1 : ((2000000000000000000000000000000 / (nst.sb * nst.l_hi) : ℕ) : ℝ) / (SCALE : ℝ) ≤
            (2 : ℝ) / ((nst.sb : ℝ) * ((nst.l_hi : ℝ) / (SCALE : ℝ))) := by
          rw [div_le_iff₀ hSpos]
          calc ((2000000000000000000000000000000 / (nst.sb * nst.l_hi) : ℕ) : ℝ)
              ≤ (2000000000000000000000000000000 : ℝ) / ((nst.sb * nst.l_hi : ℕ) : ℝ) := hfl
            _ = (2 : ℝ) / ((nst.sb : ℝ) * ((nst.l_hi : ℝ) / (SCALE : ℝ))) * (SCALE : ℝ) := by
                have hne1 : (nst.sb : ℝ) ≠ 0 := by exact_mod_cast (by omega : nst.sb ≠ 0)
                have hne2 : (nst.l_hi : ℝ) ≠ 0 := by exact_mod_cast hnl_hi_pos.ne'
                dsimp [SCALE]; push_cast; field_simp [hne1, hne2]; ring
        have hprod_le : √x * Real.log x ≤ (nst.sb : ℝ) * ((nst.l_hi : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul hsqrt_le (le_trans hlog_x_le_b hnl_hi) hlog_x_pos.le (by positivity)
        have h2 : (2 : ℝ) / ((nst.sb : ℝ) * ((nst.l_hi : ℝ) / (SCALE : ℝ))) ≤
            (2 : ℝ) / (√x * Real.log x) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos (Real.sqrt_pos.mpr hx_pos) hlog_x_pos) hprod_le
        exact le_trans h1 h2
      have hnat_r : (nst.s_hi : ℝ) / (SCALE : ℝ) ≤
          ((q.ll_lo : ℝ) + (M_lo_val : ℝ) +
            ((2000000000000000000000000000000 / (nst.sb * nst.l_hi) : ℕ) : ℝ)) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgood'.2) hSpos.le
      simp only [add_div] at hnat_r
      linarith only [hS_mono2, hns_hi, hnat_r, hll_lo, hll_mono1, hM.1, hadd_le]

-- Whole-segment fold & walk for d = 6 (64-bit lanes, 1024 leaves)
def foldPlanes64 (ml : MaskList) : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], cP, rP, wP => (cP, Nat.add rP (Nat.mul 210 wP))
  | r :: rs, cP, rP, wP =>
    let v := sieveML r ml fm64K
    let vw := swarFold64 v
    foldPlanes64 ml rs (Nat.add cP vw.1) (Nat.add rP (Nat.mul r vw.1)) (Nat.add wP vw.2)

def walkPacked64 : ℕ → ℕ → ℕ → St → Option St
  | 0, cPack, pPack, st =>
    let nst := stepCell210 st 64 cPack pPack
    if checkGood st nst then some nst else none
  | d + 1, cPack, pPack, st =>
    let hm := getHM (Nat.add d 7)
    let half := Nat.shiftLeft 1 (Nat.add d 6)
    match walkPacked64 d (Nat.land cPack hm) (Nat.land pPack hm) st with
    | none => none
    | some st1 => walkPacked64 d (Nat.shiftRight cPack half) (Nat.shiftRight pPack half) st1

def runSeg64 (sIdx : ℕ) (st : St) : Option St :=
  let startK := Nat.mul sIdx W64K
  let endLim := Nat.mul (Nat.add sIdx 1) SEG_LEN_210
  let ml := buildML W64K startK endLim sievePrimes11Lit
  let cp := foldPlanes64 ml R210 0 0 0
  walkPacked64 10 cp.1 cp.2 st

-- Whole-segment fold & walk for d in {0, 1, 2, 3, 4, 5} (32-bit lanes, nSub = 2^(5-d) streams!)
def swarToD (d v : ℕ) : ℕ × ℕ :=
  match d with
  | 0 => (v, 0)
  | 1 => swarFold2 v
  | 2 => swarFold4 v
  | 3 => swarFold8 v
  | 4 => swarFold16 v
  | _ => swarFold32 v

def maskSubD (d : ℕ) : ℕ :=
  match d with
  | 0 => M32_1 | 1 => M32_2 | 2 => M32_4 | 3 => M32_8 | _ => M16

def extractStreamsGo (vd wd sm w : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | s + 1, acc =>
    let sh := Nat.mul s w
    let vs := Nat.land (Nat.shiftRight vd sh) sm
    let ws := Nat.land (Nat.shiftRight wd sh) sm
    extractStreamsGo vd wd sm w s ((vs, ws) :: acc)

def extractStreamsD (d v : ℕ) : List (ℕ × ℕ) :=
  let vw := swarToD d v
  if Nat.ble 5 d then [vw]
  else
    let w := Nat.shiftLeft 1 d
    let q := Nat.shiftLeft 1 (Nat.sub 5 d)
    extractStreamsGo vw.1 vw.2 (maskSubD d) w q []

def addStreamList (r : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | (vs, ws) :: xs, [] => (vs, Nat.mul r vs, ws) :: addStreamList r xs []
  | (vs, ws) :: xs, (cP, rP, wP) :: ys =>
    (Nat.add cP vs, Nat.add rP (Nat.mul r vs), Nat.add wP ws) :: addStreamList r xs ys

def foldPlanesDGo (d : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [], acc => acc
  | (r, v) :: tl, acc => foldPlanesDGo d tl (addStreamList r (extractStreamsD d v) acc)

def foldPlanesD (d : ℕ) (vs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (foldPlanesDGo d vs []).map (fun t => (t.1, Nat.add t.2.1 (Nat.mul 210 t.2.2)))

def stepStreams (h : ℕ) : List (ℕ × ℕ) → St → Option St
  | [], st => some st
  | (c, p) :: tl, st =>
    let nst := stepCell210 st h c p
    if checkGood st nst then stepStreams h tl nst else none

def splitStreamsL (hm : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (c, p) :: tl => (Nat.land c hm, Nat.land p hm) :: splitStreamsL hm tl

def splitStreamsR (half : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (c, p) :: tl => (Nat.shiftRight c half, Nat.shiftRight p half) :: splitStreamsR half tl

def walkStreams32 (h : ℕ) : ℕ → List (ℕ × ℕ) → St → Option St
  | 0, ss, st => stepStreams h ss st
  | d + 1, ss, st =>
    let hm := getHM (Nat.add d 6)
    let half := Nat.shiftLeft 1 (Nat.add d 5)
    match walkStreams32 h d (splitStreamsL hm ss) st with
    | none => none
    | some st1 => walkStreams32 h d (splitStreamsR half ss) st1

def sliceStreams32 (off depth : ℕ) (ss : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let sh := Nat.mul 32 off
  let hm := getHM (Nat.add depth 6)
  ss.map (fun cp => (Nat.land (Nat.shiftRight cp.1 sh) hm, Nat.land (Nat.shiftRight cp.2 sh) hm))

def runSegSub (d sIdx : ℕ) (st : St) : Option St :=
  let startK := Nat.mul sIdx W64K
  let endLim := Nat.mul (Nat.add sIdx 1) SEG_LEN_210
  let ml := buildML W64K startK endLim sievePrimes11Lit
  let vs := R210.map (fun r => (r, sieveML r ml fm64K))
  let ss := foldPlanesD d vs
  walkStreams32 (Nat.shiftLeft 1 d) 11 ss st

def runSeg0 (st : St) : Option St :=
  let ml := buildML W64K 0 SEG_LEN_210 sievePrimes11Lit
  let vs := R210.map (fun r => (r, sieveML r ml fm64K))
  let ss0 := foldPlanesD 0 vs
  let ss1 := foldPlanesD 1 vs
  let ss2 := foldPlanesD 2 vs
  match walkStreams32 1 0 (sliceStreams32 5 0 ss0) st with
  | none => none
  | some s1 => match walkStreams32 1 1 (sliceStreams32 6 1 ss0) s1 with
  | none => none
  | some s2 => match walkStreams32 1 3 (sliceStreams32 8 3 ss0) s2 with
  | none => none
  | some s3 => match walkStreams32 1 4 (sliceStreams32 16 4 ss0) s3 with
  | none => none
  | some s4 => match walkStreams32 1 5 (sliceStreams32 32 5 ss0) s4 with
  | none => none
  | some s5 => match walkStreams32 1 6 (sliceStreams32 64 6 ss0) s5 with
  | none => none
  | some s6 => match walkStreams32 1 7 (sliceStreams32 128 7 ss0) s6 with
  | none => none
  | some s7 => match walkStreams32 2 8 (sliceStreams32 256 8 ss1) s7 with
  | none => none
  | some s8 => match walkStreams32 2 9 (sliceStreams32 512 9 ss1) s8 with
  | none => none
  | some s9 => walkStreams32 4 10 (sliceStreams32 1024 10 ss2) s9

-- Soundness proofs for foldPlanes64, walkPacked64, runSeg64, foldPlanesD, walkStreams32, runSegSub, runSeg0!

private theorem getHM_eq_halfMaskDef (d : ℕ) (hd1 : 1 ≤ d) (hd22 : d ≤ 22) :
    getHM d = halfMaskDef (2 ^ (d - 1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [getHM_testBit_iff d i hd1 hd22, halfMaskDef_testBit_iff]

private theorem sieveML_lt_W64K (r : ℕ) (ml : MaskList) : sieveML r ml fm64K < 2 ^ W64K := by
  have hle := sieveML_le r ml fm64K
  have hfm : fm64K < 2 ^ W64K := by
    unfold fm64K halfMaskDef
    rw [shiftLeft_one_eq]
    exact Nat.sub_lt (by positivity) (by decide)
  exact lt_of_le_of_lt hle hfm

private theorem foldPlanes64_eq (ml : MaskList) :
    foldPlanes64 ml R210 0 0 0 =
      (packLanes 64 1024 (fun j => ∑ r ∈ R210.toFinset, laneCnt (sieveML r ml fm64K) 64 j),
       packLanes 64 1024 (fun j => ∑ r ∈ R210.toFinset,
         (r * laneCnt (sieveML r ml fm64K) 64 j + 210 * laneMom (sieveML r ml fm64K) 64 j))) := by
  have hgen : ∀ (rs : List ℕ) (cF rF wF : ℕ → ℕ),
      foldPlanes64 ml rs (packLanes 64 1024 cF) (packLanes 64 1024 rF) (packLanes 64 1024 wF) =
        (packLanes 64 1024 (fun j => cF j + (rs.map (fun r => laneCnt (sieveML r ml fm64K) 64 j)).sum),
         packLanes 64 1024 (fun j => (rF j + (rs.map (fun r => r * laneCnt (sieveML r ml fm64K) 64 j)).sum) +
           210 * (wF j + (rs.map (fun r => laneMom (sieveML r ml fm64K) 64 j)).sum))) := by
    intro rs
    induction rs with
    | nil =>
      intro cF rF wF
      dsimp only [foldPlanes64]
      rw [packLanes_mul_const, packLanes_add]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    | cons r rs ih =>
      intro cF rF wF
      dsimp only [foldPlanes64]
      rw [swarFold64_eq (sieveML r ml fm64K) (sieveML_lt_W64K r ml),
        packLanes_mul_const, packLanes_add, packLanes_add, packLanes_add, ih]
      simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
      constructor
      · exact packLanes_congr_f 64 1024 _ _ fun j _ => by ring
      · exact packLanes_congr_f 64 1024 _ _ fun j _ => by ring
  have h0 : packLanes 64 1024 (fun _ => 0) = 0 := packLanes_zero 64 1024
  have hres := hgen R210 (fun _ => 0) (fun _ => 0) (fun _ => 0)
  rw [h0] at hres
  rw [hres, Prod.mk.injEq]
  constructor
  · exact packLanes_congr_f 64 1024 _ _ fun j _ => by
      rw [Nat.zero_add, ← List.sum_toFinset _ R210_nodup]
  · exact packLanes_congr_f 64 1024 _ _ fun j _ => by
      rw [Nat.zero_add, Nat.zero_add, ← List.sum_toFinset _ R210_nodup, ← List.sum_toFinset _ R210_nodup,
        Finset.mul_sum, ← Finset.sum_add_distrib]

private theorem walkPacked64_sound (d : ℕ) :
    ∀ (baseJ : ℕ) (v : ℕ → ℕ) (st st' : St),
      d ≤ 10 →
      Valid st → Cover st.a → st.a = 210 * (64 * baseJ) →
      (∀ r ∈ R210, ∀ j < 2 ^ d, ∀ i < 64,
        (v r).testBit (64 * (baseJ + j) + i) = true ↔ Nat.Prime (210 * (64 * (baseJ + j) + i) + r)) →
      walkPacked64 d
        (packLanes 64 (2 ^ d) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + j)))
        (packLanes 64 (2 ^ d) (fun j => ∑ r ∈ R210.toFinset,
          (r * laneCnt (v r) 64 (baseJ + j) + 210 * laneMom (v r) 64 (baseJ + j))))
        st = some st' →
      Valid st' ∧ Cover st'.a ∧ st'.a = st.a + 210 * (64 * 2 ^ d) := by
  induction d with
  | zero =>
    intro baseJ v st st' _ hval hcov hsa hv hw
    dsimp only [walkPacked64] at hw
    have hpc : packLanes 64 (2 ^ 0) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + j)) =
        ∑ r ∈ R210.toFinset, ∑ i ∈ range 64, bitVal ((v r) >>> (64 * baseJ)) i := by
      rw [pow_zero, packLanes_one]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
      simp [bitVal, Nat.testBit_shiftRight]
    have hpp : packLanes 64 (2 ^ 0) (fun j => ∑ r ∈ R210.toFinset,
        (r * laneCnt (v r) 64 (baseJ + j) + 210 * laneMom (v r) 64 (baseJ + j))) =
        ∑ r ∈ R210.toFinset, (r * (∑ i ∈ range 64, bitVal ((v r) >>> (64 * baseJ)) i) +
          210 * (∑ i ∈ range 64, i * bitVal ((v r) >>> (64 * baseJ)) i)) := by
      rw [pow_zero, packLanes_one]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hc : laneCnt (v r) 64 (baseJ + 0) = ∑ i ∈ range 64, bitVal ((v r) >>> (64 * baseJ)) i :=
        Finset.sum_congr rfl fun i _ => by simp [bitVal, Nat.testBit_shiftRight]
      have hm : laneMom (v r) 64 (baseJ + 0) = ∑ i ∈ range 64, i * bitVal ((v r) >>> (64 * baseJ)) i :=
        Finset.sum_congr rfl fun i _ => by simp [bitVal, Nat.testBit_shiftRight]
      rw [hc, hm]
    rw [hpc, hpp] at hw
    split_ifs at hw with hgood
    · rw [Option.some.injEq] at hw; subst hw
      have hvs : ∀ r ∈ R210, ∀ i < 64, ((v r) >>> (64 * baseJ)).testBit i = true ↔
          Nat.Prime (210 * (st.a / 210 + i) + r) := by
        intro r hr i hi
        rw [Nat.testBit_shiftRight]
        have hdiv : st.a / 210 = 64 * baseJ := by rw [hsa]; omega
        rw [hdiv]
        simpa only [Nat.add_zero] using hv r hr 0 (by decide) i hi
      have hs := step210_sound st 64 (fun r => (v r) >>> (64 * baseJ)) (by decide) hval hcov hvs hgood
      exact ⟨hs.1, hs.2, by change st.a + 210 * 64 = st.a + 210 * (64 * 2 ^ 0); ring⟩
  | succ d ih =>
    intro baseJ v st st' hd10 hval hcov hsa hv hw
    dsimp only [walkPacked64] at hw
    have hcf_lt : ∀ j < 2 * 2 ^ d, (∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + j)) < 2 ^ 64 := by
      intro j _
      have h1 : ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + j) ≤ ∑ _r ∈ R210.toFinset, 64 :=
        Finset.sum_le_sum fun r _ => laneCnt_le (v r) 64 _
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1
      omega
    have hpf_lt : ∀ j < 2 * 2 ^ d, (∑ r ∈ R210.toFinset,
        (r * laneCnt (v r) 64 (baseJ + j) + 210 * laneMom (v r) 64 (baseJ + j))) < 2 ^ 64 := by
      intro j _
      have h1 : ∑ r ∈ R210.toFinset, (r * laneCnt (v r) 64 (baseJ + j) + 210 * laneMom (v r) 64 (baseJ + j)) ≤
          ∑ _r ∈ R210.toFinset, (210 * 64 + 210 * 2016) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrlt : r < 210 := R210_lt r (List.mem_toFinset.mp hr)
        have hc := laneCnt_le (v r) 64 (baseJ + j)
        have hm := laneMom_le (v r) 64 (baseJ + j)
        nlinarith
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1
      omega
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
    have hhm : getHM (Nat.add d 7) = halfMaskDef (64 * 2 ^ d) := by
      rw [getHM_eq_halfMaskDef (d + 7) (by omega) (by omega)]
      congr 1; rw [show d + 7 - 1 = 6 + d by omega, pow_add]; norm_num
    have hsh : Nat.shiftLeft 1 (Nat.add d 6) = 64 * 2 ^ d := by
      change 1 <<< (d + 6) = 64 * 2 ^ d
      rw [shiftLeft_one_eq, pow_add]; norm_num; ring
    rw [hpow, hhm, hsh, packLanes_splitL 64 (2 ^ d) _ (by decide) hcf_lt,
      packLanes_splitL 64 (2 ^ d) _ (by decide) hpf_lt,
      packLanes_splitR 64 (2 ^ d) _ (by decide) hcf_lt,
      packLanes_splitR 64 (2 ^ d) _ (by decide) hpf_lt] at hw
    cases h1 : walkPacked64 d
        (packLanes 64 (2 ^ d) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + j)))
        (packLanes 64 (2 ^ d) (fun j => ∑ r ∈ R210.toFinset,
          (r * laneCnt (v r) 64 (baseJ + j) + 210 * laneMom (v r) 64 (baseJ + j)))) st with
    | none => rw [h1] at hw; simp at hw
    | some st1 =>
      rw [h1] at hw
      have hv1 : ∀ r ∈ R210, ∀ j < 2 ^ d, ∀ i < 64,
          (v r).testBit (64 * (baseJ + j) + i) = true ↔ Nat.Prime (210 * (64 * (baseJ + j) + i) + r) :=
        fun r hr j hj i hi => hv r hr j (by rw [pow_succ]; omega) i hi
      have hr1 := ih baseJ v st st1 (by omega) hval hcov hsa hv1 h1
      have hsa1 : st1.a = 210 * (64 * (baseJ + 2 ^ d)) := by rw [hr1.2.2, hsa]; ring
      have hv2 : ∀ r ∈ R210, ∀ j < 2 ^ d, ∀ i < 64,
          (v r).testBit (64 * (baseJ + 2 ^ d + j) + i) = true ↔ Nat.Prime (210 * (64 * (baseJ + 2 ^ d + j) + i) + r) :=
        fun r hr j hj i hi => by
          have := hv r hr (2 ^ d + j) (by rw [pow_succ]; omega) i hi
          rwa [← Nat.add_assoc] at this
      have hrew1 : (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + (2 ^ d + j))) =
          (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (baseJ + 2 ^ d + j)) := by
        funext j; simp only [Nat.add_assoc]
      have hrew2 : (fun j => ∑ r ∈ R210.toFinset,
            (r * laneCnt (v r) 64 (baseJ + (2 ^ d + j)) + 210 * laneMom (v r) 64 (baseJ + (2 ^ d + j)))) =
          (fun j => ∑ r ∈ R210.toFinset,
            (r * laneCnt (v r) 64 (baseJ + 2 ^ d + j) + 210 * laneMom (v r) 64 (baseJ + 2 ^ d + j))) := by
        funext j; simp only [Nat.add_assoc]
      rw [hrew1, hrew2] at hw
      have hr2 := ih (baseJ + 2 ^ d) v st1 st' (by omega) hr1.1 hr1.2.1 hsa1 hv2 hw
      refine ⟨hr2.1, hr2.2.1, ?_⟩
      rw [hr2.2.2, hr1.2.2, pow_succ]; ring

theorem runSeg64_sound (sIdx : ℕ) (st st' : St) (hs1 : 1 ≤ sIdx) (hs73 : sIdx < 73)
    (hval : Valid st) (hcov : Cover st.a) (ha : st.a = sIdx * SEG_LEN_210)
    (hrun : runSeg64 sIdx st = some st') :
    Valid st' ∧ Cover st'.a ∧ st'.a = (sIdx + 1) * SEG_LEN_210 := by
  dsimp only [runSeg64] at hrun
  set ml := buildML W64K (Nat.mul sIdx W64K) (Nat.mul (Nat.add sIdx 1) SEG_LEN_210) sievePrimes11Lit
  rw [foldPlanes64_eq ml] at hrun
  dsimp only at hrun
  let v : ℕ → ℕ := fun r => (sieveML r ml fm64K) <<< (sIdx * W64K)
  have hml_eq : ml = buildML W64K (sIdx * W64K) ((sIdx + 1) * SEG_LEN_210) sievePrimes11Lit := rfl
  have hv_bit : ∀ r ∈ R210, ∀ j < 2 ^ 10, ∀ i < 64,
      (v r).testBit (64 * (1024 * sIdx + j) + i) = true ↔ Nat.Prime (210 * (64 * (1024 * sIdx + j) + i) + r) := by
    intro r hr j hj i hi
    have hidx : 64 * (1024 * sIdx + j) + i = sIdx * W64K + (64 * j + i) := by dsimp [W64K]; ring
    rw [hidx]
    dsimp only [v]
    rw [Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (64 * j + i) by omega),
      Bool.true_and, Nat.add_sub_cancel_left, hml_eq]
    exact sieveML_iff sIdx r (64 * j + i) hs73 hr (by dsimp [W64K]; omega) (by dsimp [W64K]; nlinarith)
  have hlane_v : ∀ r j, j < 1024 → laneCnt (sieveML r ml fm64K) 64 j = laneCnt (v r) 64 (1024 * sIdx + j) ∧
      laneMom (sieveML r ml fm64K) 64 j = laneMom (v r) 64 (1024 * sIdx + j) := by
    intro r j _
    constructor
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [bitVal, v]
      have hidx : 64 * (1024 * sIdx + j) + i = sIdx * W64K + (64 * j + i) := by dsimp [W64K]; ring
      rw [hidx, Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (64 * j + i) by omega),
        Bool.true_and, Nat.add_sub_cancel_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine congrArg (i * ·) ?_
      dsimp only [bitVal, v]
      have hidx : 64 * (1024 * sIdx + j) + i = sIdx * W64K + (64 * j + i) := by dsimp [W64K]; ring
      rw [hidx, Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (64 * j + i) by omega),
        Bool.true_and, Nat.add_sub_cancel_left]
  have hp1 : packLanes 64 1024 (fun j => ∑ r ∈ R210.toFinset, laneCnt (sieveML r ml fm64K) 64 j) =
      packLanes 64 (2 ^ 10) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) 64 (1024 * sIdx + j)) := by
    rw [packLanes_congr_n 64 1024 (2 ^ 10) _ (by decide)]
    exact packLanes_congr_f 64 (2 ^ 10) _ _ fun j hj =>
      Finset.sum_congr rfl fun r _ => (hlane_v r j (by omega)).1
  have hp2 : packLanes 64 1024 (fun j => ∑ r ∈ R210.toFinset,
        (r * laneCnt (sieveML r ml fm64K) 64 j + 210 * laneMom (sieveML r ml fm64K) 64 j)) =
      packLanes 64 (2 ^ 10) (fun j => ∑ r ∈ R210.toFinset,
        (r * laneCnt (v r) 64 (1024 * sIdx + j) + 210 * laneMom (v r) 64 (1024 * sIdx + j))) := by
    rw [packLanes_congr_n 64 1024 (2 ^ 10) _ (by decide)]
    exact packLanes_congr_f 64 (2 ^ 10) _ _ fun j hj =>
      Finset.sum_congr rfl fun r _ => by rw [(hlane_v r j (by omega)).1, (hlane_v r j (by omega)).2]
  rw [hp1, hp2] at hrun
  have hres := walkPacked64_sound 10 (1024 * sIdx) v st st' le_rfl hval hcov
    (by rw [ha]; dsimp [SEG_LEN_210]; ring) hv_bit hrun
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.2, ha]; dsimp [SEG_LEN_210]; ring

-- Now unified soundness for d in {0, 1, 2, 3, 4, 5} (32-bit streams)!

private theorem extractStreamsD_eq (d v : ℕ) (hd5 : d ≤ 5) (hv : v < 2 ^ W64K) :
    extractStreamsD d v =
      (List.range (2 ^ (5 - d))).map (fun s =>
        (packLanes 32 2048 (fun j => laneCnt v (2 ^ d) (2 ^ (5 - d) * j + s)),
         packLanes 32 2048 (fun j => laneMom v (2 ^ d) (2 ^ (5 - d) * j + s)))) := by
  have hgo : ∀ (vd wd sm w q : ℕ) (f g : ℕ → ℕ),
      (∀ s < q, Nat.land (Nat.shiftRight vd (Nat.mul s w)) sm = f s ∧
        Nat.land (Nat.shiftRight wd (Nat.mul s w)) sm = g s) →
      ∀ (k : ℕ), k ≤ q →
        extractStreamsGo vd wd sm w k [] = (List.range k).map (fun s => (f s, g s)) := by
    intro vd wd sm w q f g hfg k
    have hgen : ∀ (k : ℕ) (acc : List (ℕ × ℕ)), k ≤ q →
        extractStreamsGo vd wd sm w k acc = (List.range k).map (fun s => (f s, g s)) ++ acc := by
      intro k
      induction k with
      | zero => intro acc _; simp [extractStreamsGo]
      | succ k ih =>
        intro acc hk
        dsimp only [extractStreamsGo]
        have hfk := hfg k (by omega)
        rw [hfk.1, hfk.2, ih _ (by omega), List.range_succ, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    intro hk; simpa using hgen k [] hk
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- d = 0: w = 1, q = 32
    rw [show 2 ^ (5 - 0) = 32 from rfl, show 2 ^ 0 = 1 from rfl]
    dsimp only [extractStreamsD, swarToD, maskSubD]
    have hcond : Nat.ble 5 0 = false := by decide
    rw [if_neg (by rw [hcond]; decide)]
    have hv0 : v = packLanes 1 (2048 * 32) (laneCnt v 1) := val_eq_packLanes_one v (2048 * 32) hv
    have hw0 : (0 : ℕ) = packLanes 1 (2048 * 32) (laneMom v 1) := by
      have hm0 : laneMom v 1 = fun _ => 0 := by funext k; unfold laneMom; simp
      rw [hm0, packLanes_zero]
    refine hgo v 0 M32_1 1 32 _ _ (fun s hs => ?_) 32 le_rfl
    rw [M32_1_eq]
    have h1 := packLanes_extractSub 1 32 2048 s (laneCnt v 1) (by decide) (by decide) hs
        (fun j _ => by have := laneCnt_le v 1 j; omega)
    have h2 := packLanes_extractSub 1 32 2048 s (laneMom v 1) (by decide) (by decide) hs
        (fun j _ => by have := laneMom_le v 1 j; omega)
    rw [show 32 * 1 = 32 from rfl] at h1 h2
    rw [← hv0] at h1
    rw [← hw0] at h2
    exact ⟨h1, h2⟩
  · -- d = 1: w = 2, q = 16
    rw [show 2 ^ (5 - 1) = 16 from rfl, show 2 ^ 1 = 2 from rfl]
    dsimp only [extractStreamsD, swarToD, maskSubD]
    have hcond : Nat.ble 5 1 = false := by decide
    rw [if_neg (by rw [hcond]; decide), swarFold2_eq v hv]
    refine hgo _ _ M32_2 2 16 _ _ (fun s hs => ?_) 16 le_rfl
    rw [M32_2_eq, packLanes_congr_n 2 32768 (2048 * 16) _ (by decide),
      packLanes_congr_n 2 32768 (2048 * 16) _ (by decide)]
    have h1 := packLanes_extractSub 2 16 2048 s (laneCnt v 2) (by decide) (by decide) hs
        (fun j _ => by have := laneCnt_le v 2 j; omega)
    have h2 := packLanes_extractSub 2 16 2048 s (laneMom v 2) (by decide) (by decide) hs
        (fun j _ => by have := laneMom_le v 2 j; omega)
    rw [show 16 * 2 = 32 from rfl] at h1 h2
    generalize packLanes 2 (2048 * 16) (laneCnt v 2) = pv at h1 ⊢
    generalize packLanes 2 (2048 * 16) (laneMom v 2) = pw at h2 ⊢
    generalize repMask (32 * 2048) 32 2 = sm at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · -- d = 2: w = 4, q = 8
    rw [show 2 ^ (5 - 2) = 8 from rfl, show 2 ^ 2 = 4 from rfl]
    dsimp only [extractStreamsD, swarToD, maskSubD]
    have hcond : Nat.ble 5 2 = false := by decide
    rw [if_neg (by rw [hcond]; decide), swarFold4_eq v hv]
    refine hgo _ _ M32_4 4 8 _ _ (fun s hs => ?_) 8 le_rfl
    rw [M32_4_eq, packLanes_congr_n 4 16384 (2048 * 8) _ (by decide),
      packLanes_congr_n 4 16384 (2048 * 8) _ (by decide)]
    have h1 := packLanes_extractSub 4 8 2048 s (laneCnt v 4) (by decide) (by decide) hs
        (fun j _ => by have := laneCnt_le v 4 j; omega)
    have h2 := packLanes_extractSub 4 8 2048 s (laneMom v 4) (by decide) (by decide) hs
        (fun j _ => by have := laneMom_le v 4 j; omega)
    rw [show 8 * 4 = 32 from rfl] at h1 h2
    generalize packLanes 4 (2048 * 8) (laneCnt v 4) = pv at h1 ⊢
    generalize packLanes 4 (2048 * 8) (laneMom v 4) = pw at h2 ⊢
    generalize repMask (32 * 2048) 32 4 = sm at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · -- d = 3: w = 8, q = 4
    rw [show 2 ^ (5 - 3) = 4 from rfl, show 2 ^ 3 = 8 from rfl]
    dsimp only [extractStreamsD, swarToD, maskSubD]
    have hcond : Nat.ble 5 3 = false := by decide
    rw [if_neg (by rw [hcond]; decide), swarFold8_eq v hv]
    refine hgo _ _ M32_8 8 4 _ _ (fun s hs => ?_) 4 le_rfl
    rw [M32_8_eq, packLanes_congr_n 8 8192 (2048 * 4) _ (by decide),
      packLanes_congr_n 8 8192 (2048 * 4) _ (by decide)]
    have h1 := packLanes_extractSub 8 4 2048 s (laneCnt v 8) (by decide) (by decide) hs
        (fun j _ => by have := laneCnt_le v 8 j; omega)
    have h2 := packLanes_extractSub 8 4 2048 s (laneMom v 8) (by decide) (by decide) hs
        (fun j _ => by have := laneMom_le v 8 j; omega)
    rw [show 4 * 8 = 32 from rfl] at h1 h2
    generalize packLanes 8 (2048 * 4) (laneCnt v 8) = pv at h1 ⊢
    generalize packLanes 8 (2048 * 4) (laneMom v 8) = pw at h2 ⊢
    generalize repMask (32 * 2048) 32 8 = sm at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · -- d = 4: w = 16, q = 2
    rw [show 2 ^ (5 - 4) = 2 from rfl, show 2 ^ 4 = 16 from rfl]
    dsimp only [extractStreamsD, swarToD, maskSubD]
    have hcond : Nat.ble 5 4 = false := by decide
    rw [if_neg (by rw [hcond]; decide), swarFold16_eq v hv]
    refine hgo _ _ M16 16 2 _ _ (fun s hs => ?_) 2 le_rfl
    rw [M32_16_eq, packLanes_congr_n 16 4096 (2048 * 2) _ (by decide),
      packLanes_congr_n 16 4096 (2048 * 2) _ (by decide)]
    have h1 := packLanes_extractSub 16 2 2048 s (laneCnt v 16) (by decide) (by decide) hs
        (fun j _ => by have := laneCnt_le v 16 j; omega)
    have h2 := packLanes_extractSub 16 2 2048 s (laneMom v 16) (by decide) (by decide) hs
        (fun j _ => by have := laneMom_le v 16 j; omega)
    rw [show 2 * 16 = 32 from rfl] at h1 h2
    generalize packLanes 16 (2048 * 2) (laneCnt v 16) = pv at h1 ⊢
    generalize packLanes 16 (2048 * 2) (laneMom v 16) = pw at h2 ⊢
    generalize repMask (32 * 2048) 32 16 = sm at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · -- d = 5: w = 32, q = 1
    rw [show 2 ^ (5 - 5) = 1 from rfl, show 2 ^ 5 = 32 from rfl]
    dsimp only [extractStreamsD, swarToD]
    have hcond : Nat.ble 5 5 = true := by decide
    rw [if_pos hcond, swarFold32_eq v hv]
    simp only [List.range_one, List.map_singleton]
    rw [List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨packLanes_congr_f 32 2048 _ _ fun j _ => by simp,
      packLanes_congr_f 32 2048 _ _ fun j _ => by simp⟩, rfl⟩

private theorem foldPlanesD_eq (d : ℕ) (hd5 : d ≤ 5) (ml : MaskList) :
    foldPlanesD d (R210.map (fun r => (r, sieveML r ml fm64K))) =
      (List.range (2 ^ (5 - d))).map (fun s =>
        (packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset, laneCnt (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s)),
         packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset,
           (r * laneCnt (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s) +
            210 * laneMom (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s))))) := by
  set q := 2 ^ (5 - d)
  set h := 2 ^ d
  have hadd_map : ∀ (r : ℕ) (xs : List ℕ) (f1 f2 : ℕ → ℕ → ℕ) (g1 g2 g3 : ℕ → ℕ → ℕ),
      addStreamList r (xs.map (fun s => (packLanes 32 2048 (f1 s), packLanes 32 2048 (f2 s))))
        (xs.map (fun s => (packLanes 32 2048 (g1 s), packLanes 32 2048 (g2 s), packLanes 32 2048 (g3 s)))) =
      xs.map (fun s => (packLanes 32 2048 (fun j => g1 s j + f1 s j),
        packLanes 32 2048 (fun j => g2 s j + r * f1 s j),
        packLanes 32 2048 (fun j => g3 s j + f2 s j))) := by
    intro r xs f1 f2 g1 g2 g3
    induction xs with
    | nil => simp [addStreamList]
    | cons s tl ih =>
      simp only [List.map_cons, addStreamList, packLanes_mul_const, packLanes_add, ih]
  have hadd_nil : ∀ (r : ℕ) (xs : List ℕ) (f1 f2 : ℕ → ℕ → ℕ),
      addStreamList r (xs.map (fun s => (packLanes 32 2048 (f1 s), packLanes 32 2048 (f2 s)))) [] =
      xs.map (fun s => (packLanes 32 2048 (f1 s), packLanes 32 2048 (fun j => r * f1 s j), packLanes 32 2048 (f2 s))) := by
    intro r xs f1 f2
    induction xs with
    | nil => simp [addStreamList]
    | cons s tl ih =>
      simp only [List.map_cons, addStreamList, packLanes_mul_const, ih]
  have hgen : ∀ (rs : List ℕ) (g1 g2 g3 : ℕ → ℕ → ℕ),
      foldPlanesDGo d (rs.map (fun r => (r, sieveML r ml fm64K)))
        ((List.range q).map (fun s => (packLanes 32 2048 (g1 s), packLanes 32 2048 (g2 s), packLanes 32 2048 (g3 s)))) =
      (List.range q).map (fun s =>
        (packLanes 32 2048 (fun j => g1 s j + (rs.map (fun r => laneCnt (sieveML r ml fm64K) h (q * j + s))).sum),
         packLanes 32 2048 (fun j => g2 s j + (rs.map (fun r => r * laneCnt (sieveML r ml fm64K) h (q * j + s))).sum),
         packLanes 32 2048 (fun j => g3 s j + (rs.map (fun r => laneMom (sieveML r ml fm64K) h (q * j + s))).sum))) := by
    intro rs
    induction rs with
    | nil =>
      intro g1 g2 g3
      simp [foldPlanesDGo]
    | cons r tl ih =>
      intro g1 g2 g3
      simp only [List.map_cons, foldPlanesDGo]
      rw [extractStreamsD_eq d (sieveML r ml fm64K) hd5 (sieveML_lt_W64K r ml), hadd_map, ih]
      refine List.map_congr_left fun s _ => ?_
      simp only [List.map_cons, List.sum_cons, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · exact packLanes_congr_f 32 2048 _ _ fun j _ => by ring
      · exact packLanes_congr_f 32 2048 _ _ fun j _ => by ring
      · exact packLanes_congr_f 32 2048 _ _ fun j _ => by ring
  have hR_ne : R210 = 1 :: R210.tail := rfl
  dsimp only [foldPlanesD]
  conv_lhs => rw [hR_ne, List.map_cons, foldPlanesDGo]
  rw [extractStreamsD_eq d (sieveML 1 ml fm64K) hd5 (sieveML_lt_W64K 1 ml), hadd_nil, hgen]
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  dsimp only [Function.comp_def]
  rw [packLanes_mul_const, packLanes_add, Prod.mk.injEq]
  constructor
  · exact packLanes_congr_f 32 2048 _ _ fun j _ => by
      conv_rhs => rw [List.sum_toFinset _ R210_nodup, hR_ne]
      simp [List.map_cons, List.sum_cons, h, q]
  · exact packLanes_congr_f 32 2048 _ _ fun j _ => by
      conv_rhs =>
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, List.sum_toFinset _ R210_nodup, List.sum_toFinset _ R210_nodup, hR_ne]
      simp [List.map_cons, List.sum_cons, h, q]

private theorem walkStreams32_sound (d depth : ℕ) (hd5 : d ≤ 5) (hdep11 : depth ≤ 11) :
    ∀ (baseJ : ℕ) (v : ℕ → ℕ) (st st' : St),
      Valid st → Cover st.a → st.a = 210 * (32 * baseJ) →
      (∀ r ∈ R210, ∀ j < 2 ^ depth, ∀ i < 32,
        (v r).testBit (32 * (baseJ + j) + i) = true ↔ Nat.Prime (210 * (32 * (baseJ + j) + i) + r)) →
      walkStreams32 (2 ^ d) depth
        ((List.range (2 ^ (5 - d))).map (fun s =>
          (packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (baseJ + j) + s)),
           packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset,
             (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (baseJ + j) + s) +
              210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * (baseJ + j) + s))))))
        st = some st' →
      Valid st' ∧ Cover st'.a ∧ st'.a = st.a + 210 * (32 * 2 ^ depth) := by
  set h := 2 ^ d
  set q := 2 ^ (5 - d)
  have hqh : q * h = 32 := by
    dsimp only [q, h]; rw [← pow_add, show 5 - d + d = 5 by omega]; decide
  have hh1 : 1 ≤ h := Nat.one_le_pow _ _ (by decide)
  have hh32 : h ≤ 32 := by
    dsimp only [h]; exact le_trans (Nat.pow_le_pow_right (by decide) hd5) (by decide)
  induction depth with
  | zero =>
    intro baseJ v st st' hval hcov hsa hv hw
    dsimp only [walkStreams32] at hw
    -- Step through s = 0..q-1
    have hstep_list : ∀ (n : ℕ) (s : St), n ≤ q →
        Valid s → Cover s.a → s.a = 210 * (32 * baseJ) →
        stepStreams h
          ((List.range n).map (fun idx =>
            (packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + idx)),
             packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset,
               (r * laneCnt (v r) h (q * (baseJ + j) + idx) + 210 * laneMom (v r) h (q * (baseJ + j) + idx)))))) s = some st' →
        Valid st' ∧ Cover st'.a ∧ st'.a = s.a + 210 * (n * h) := by
      intro n
      have hgen : ∀ (k : ℕ) (off : ℕ) (s s' : St), off + k ≤ q →
          Valid s → Cover s.a → s.a = 210 * (32 * baseJ + off * h) →
          stepStreams h
            ((List.range k).map (fun idx =>
              (packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + (off + idx))),
               packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset,
                 (r * laneCnt (v r) h (q * (baseJ + j) + (off + idx)) + 210 * laneMom (v r) h (q * (baseJ + j) + (off + idx))))))) s = some s' →
          Valid s' ∧ Cover s'.a ∧ s'.a = s.a + 210 * (k * h) := by
        intro k
        induction k with
        | zero =>
          intro off s s' _ hvs hcs hsa' hst
          simp only [List.range_zero, List.map_nil, stepStreams, Option.some.injEq] at hst
          subst hst; simp [hvs, hcs]
        | succ k ihk =>
          intro off s s' hok hvs hcs hsa' hst
          rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hst
          dsimp only [stepStreams, Function.comp_def] at hst
          have hshift_eq : h * (q * baseJ + off) = 32 * baseJ + off * h := by
            have : h * q = 32 := by rw [Nat.mul_comm, hqh]
            nlinarith
          have hpc : packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + (off + 0))) =
              ∑ r ∈ R210.toFinset, ∑ i ∈ range h, bitVal ((v r) >>> (32 * baseJ + off * h)) i := by
            rw [packLanes_one]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
            simp only [Nat.add_zero, bitVal, Nat.testBit_shiftRight, hshift_eq]
          have hpp : packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset,
              (r * laneCnt (v r) h (q * (baseJ + j) + (off + 0)) + 210 * laneMom (v r) h (q * (baseJ + j) + (off + 0)))) =
              ∑ r ∈ R210.toFinset, (r * (∑ i ∈ range h, bitVal ((v r) >>> (32 * baseJ + off * h)) i) +
                210 * (∑ i ∈ range h, i * bitVal ((v r) >>> (32 * baseJ + off * h)) i)) := by
            rw [packLanes_one]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hc : laneCnt (v r) h (q * (baseJ + 0) + (off + 0)) = ∑ i ∈ range h, bitVal ((v r) >>> (32 * baseJ + off * h)) i :=
              Finset.sum_congr rfl fun i _ => by simp only [Nat.add_zero, bitVal, Nat.testBit_shiftRight, hshift_eq]
            have hm : laneMom (v r) h (q * (baseJ + 0) + (off + 0)) = ∑ i ∈ range h, i * bitVal ((v r) >>> (32 * baseJ + off * h)) i :=
              Finset.sum_congr rfl fun i _ => by simp only [Nat.add_zero, bitVal, Nat.testBit_shiftRight, hshift_eq]
            rw [hc, hm]
          rw [hpc, hpp] at hst
          split_ifs at hst with hgood
          · have hv_step : ∀ r ∈ R210, ∀ i < h,
                ((v r) >>> (32 * baseJ + off * h)).testBit i = true ↔ Nat.Prime (210 * (s.a / 210 + i) + r) := by
              intro r hr i hi
              rw [Nat.testBit_shiftRight]
              have hdiv : s.a / 210 = 32 * baseJ + off * h := by rw [hsa']; omega
              rw [hdiv]
              have hlt32 : off * h + i < 32 := by nlinarith
              have := hv r hr 0 (by decide) (off * h + i) hlt32
              simpa only [Nat.add_zero, Nat.add_assoc] using this
            have hst1 := step210_sound s h (fun r => (v r) >>> (32 * baseJ + off * h)) hh1 hvs hcs hv_step hgood
            set s1 := stepCell210 s h
              (∑ r ∈ R210.toFinset, ∑ i ∈ range h, bitVal ((v r) >>> (32 * baseJ + off * h)) i)
              (∑ r ∈ R210.toFinset, (r * (∑ i ∈ range h, bitVal ((v r) >>> (32 * baseJ + off * h)) i) +
                210 * (∑ i ∈ range h, i * bitVal ((v r) >>> (32 * baseJ + off * h)) i)))
            have hs1a : s1.a = 210 * (32 * baseJ + (off + 1) * h) := by
              change s.a + 210 * h = 210 * (32 * baseJ + (off + 1) * h); rw [hsa']; ring
            have hmap_rew : List.map (fun x =>
                (packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + (off + (x + 1)))),
                 packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset,
                   (r * laneCnt (v r) h (q * (baseJ + j) + (off + (x + 1))) +
                    210 * laneMom (v r) h (q * (baseJ + j) + (off + (x + 1))))))) (List.range k) =
                List.map (fun idx =>
                (packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + (off + 1 + idx))),
                 packLanes 32 1 (fun j => ∑ r ∈ R210.toFinset,
                   (r * laneCnt (v r) h (q * (baseJ + j) + (off + 1 + idx)) +
                    210 * laneMom (v r) h (q * (baseJ + j) + (off + 1 + idx)))))) (List.range k) := by
              refine List.map_congr_left fun x _ => ?_
              have : off + (x + 1) = off + 1 + x := by omega
              rw [this]
            rw [hmap_rew] at hst
            have hr2 := ihk (off + 1) s1 s' (by omega) hst1.1 hst1.2 hs1a hst
            refine ⟨hr2.1, hr2.2.1, ?_⟩
            rw [hr2.2.2, hs1a, hsa']; ring
      intro s hnq hvs hcs hsa' hst
      have hres := hgen n 0 s st' (by omega) hvs hcs (by simpa using hsa') (by simpa using hst)
      exact hres
    have hres := hstep_list q st le_rfl hval hcov hsa (by simpa using hw)
    refine ⟨hres.1, hres.2.1, ?_⟩
    rw [hres.2.2, hqh]; ring
  | succ depth ih =>
    intro baseJ v st st' hval hcov hsa hv hw
    dsimp only [walkStreams32] at hw
    have hsplitL_map : ∀ (hm : ℕ) (xs : List ℕ) (f g : ℕ → ℕ),
        splitStreamsL hm (xs.map (fun s => (f s, g s))) = xs.map (fun s => (Nat.land (f s) hm, Nat.land (g s) hm)) := by
      intro hm xs f g; induction xs with | nil => rfl | cons s tl ihx => simp [splitStreamsL, ihx]
    have hsplitR_map : ∀ (sh : ℕ) (xs : List ℕ) (f g : ℕ → ℕ),
        splitStreamsR sh (xs.map (fun s => (f s, g s))) = xs.map (fun s => (Nat.shiftRight (f s) sh, Nat.shiftRight (g s) sh)) := by
      intro sh xs f g; induction xs with | nil => rfl | cons s tl ihx => simp [splitStreamsR, ihx]
    have hhm : getHM (Nat.add depth 6) = halfMaskDef (32 * 2 ^ depth) := by
      rw [getHM_eq_halfMaskDef (depth + 6) (by omega) (by omega)]
      congr 1; rw [show depth + 6 - 1 = 5 + depth by omega, pow_add]; norm_num
    have hsh : Nat.shiftLeft 1 (Nat.add depth 5) = 32 * 2 ^ depth := by
      change 1 <<< (depth + 5) = 32 * 2 ^ depth
      rw [shiftLeft_one_eq, pow_add]; norm_num; ring
    have hpow : 2 ^ (depth + 1) = 2 * 2 ^ depth := by rw [pow_succ, Nat.mul_comm]
    have hcf_lt : ∀ s j, j < 2 * 2 ^ depth →
        (∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s)) < 2 ^ 32 := by
      intro s j _
      have h1 : ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s) ≤ ∑ _r ∈ R210.toFinset, 32 :=
        Finset.sum_le_sum fun r _ => le_trans (laneCnt_le (v r) h _) hh32
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1
      omega
    have hpf_lt : ∀ s j, j < 2 * 2 ^ depth →
        (∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s))) < 2 ^ 32 := by
      intro s j _
      have h1 : ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s)) ≤
          ∑ _r ∈ R210.toFinset, (210 * 32 + 210 * 496) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrlt : r < 210 := R210_lt r (List.mem_toFinset.mp hr)
        have hc := le_trans (laneCnt_le (v r) h (q * (baseJ + j) + s)) hh32
        have hm := laneMom_le (v r) h (q * (baseJ + j) + s)
        have hm2 : h * (h - 1) ≤ 32 * 31 := Nat.mul_le_mul hh32 (by omega)
        nlinarith
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1
      omega
    rw [hsplitL_map, hsplitR_map, hhm, hsh] at hw
    have hL_eq : (List.range q).map (fun s =>
        (Nat.land (packLanes 32 (2 ^ (depth + 1)) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s))) (halfMaskDef (32 * 2 ^ depth)),
         Nat.land (packLanes 32 (2 ^ (depth + 1)) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s)))) (halfMaskDef (32 * 2 ^ depth)))) =
        (List.range q).map (fun s =>
        (packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s)),
         packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s))))) := by
      refine List.map_congr_left fun s _ => ?_
      rw [hpow, packLanes_splitL 32 (2 ^ depth) _ (by decide) (hcf_lt s),
        packLanes_splitL 32 (2 ^ depth) _ (by decide) (hpf_lt s)]
    have hR_eq : (List.range q).map (fun s =>
        (Nat.shiftRight (packLanes 32 (2 ^ (depth + 1)) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s))) (32 * 2 ^ depth),
         Nat.shiftRight (packLanes 32 (2 ^ (depth + 1)) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s)))) (32 * 2 ^ depth))) =
        (List.range q).map (fun s =>
        (packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + 2 ^ depth + j) + s)),
         packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + 2 ^ depth + j) + s) + 210 * laneMom (v r) h (q * (baseJ + 2 ^ depth + j) + s))))) := by
      refine List.map_congr_left fun s _ => ?_
      rw [hpow, packLanes_splitR 32 (2 ^ depth) _ (by decide) (hcf_lt s),
        packLanes_splitR 32 (2 ^ depth) _ (by decide) (hpf_lt s)]
      simp only [Nat.add_assoc]
    rw [hL_eq, hR_eq] at hw
    cases h1 : walkStreams32 h depth
        ((List.range q).map (fun s =>
          (packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) h (q * (baseJ + j) + s)),
           packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) h (q * (baseJ + j) + s) + 210 * laneMom (v r) h (q * (baseJ + j) + s)))))) st with
    | none => rw [h1] at hw; simp at hw
    | some st1 =>
      rw [h1] at hw
      have hv1 : ∀ r ∈ R210, ∀ j < 2 ^ depth, ∀ i < 32,
          (v r).testBit (32 * (baseJ + j) + i) = true ↔ Nat.Prime (210 * (32 * (baseJ + j) + i) + r) :=
        fun r hr j hj i hi => hv r hr j (by rw [pow_succ]; omega) i hi
      have hr1 := ih (by omega) baseJ v st st1 hval hcov hsa hv1 h1
      have hsa1 : st1.a = 210 * (32 * (baseJ + 2 ^ depth)) := by rw [hr1.2.2, hsa]; ring
      have hv2 : ∀ r ∈ R210, ∀ j < 2 ^ depth, ∀ i < 32,
          (v r).testBit (32 * (baseJ + 2 ^ depth + j) + i) = true ↔ Nat.Prime (210 * (32 * (baseJ + 2 ^ depth + j) + i) + r) :=
        fun r hr j hj i hi => by
          have := hv r hr (2 ^ depth + j) (by rw [pow_succ]; omega) i hi
          rwa [← Nat.add_assoc] at this
      have hr2 := ih (by omega) (baseJ + 2 ^ depth) v st1 st' hr1.1 hr1.2.1 hsa1 hv2 hw
      refine ⟨hr2.1, hr2.2.1, ?_⟩
      rw [hr2.2.2, hr1.2.2, pow_succ]; ring

theorem runSegSub_sound (d sIdx : ℕ) (st st' : St) (hd5 : d ≤ 5) (hs1 : 1 ≤ sIdx) (hs73 : sIdx < 73)
    (hval : Valid st) (hcov : Cover st.a) (ha : st.a = sIdx * SEG_LEN_210)
    (hrun : runSegSub d sIdx st = some st') :
    Valid st' ∧ Cover st'.a ∧ st'.a = (sIdx + 1) * SEG_LEN_210 := by
  dsimp only [runSegSub] at hrun
  set ml := buildML W64K (Nat.mul sIdx W64K) (Nat.mul (Nat.add sIdx 1) SEG_LEN_210) sievePrimes11Lit
  have hml_eq : ml = buildML W64K (sIdx * W64K) ((sIdx + 1) * SEG_LEN_210) sievePrimes11Lit := rfl
  rw [foldPlanesD_eq d hd5 ml] at hrun
  have hsh_d : Nat.shiftLeft 1 d = 2 ^ d := shiftLeft_one_eq d
  rw [hsh_d] at hrun
  let v : ℕ → ℕ := fun r => (sieveML r ml fm64K) <<< (sIdx * W64K)
  have hqh : 2 ^ (5 - d) * 2 ^ d = 32 := by rw [← pow_add, show 5 - d + d = 5 by omega]; decide
  have hv_bit : ∀ r ∈ R210, ∀ j < 2 ^ 11, ∀ i < 32,
      (v r).testBit (32 * (2048 * sIdx + j) + i) = true ↔ Nat.Prime (210 * (32 * (2048 * sIdx + j) + i) + r) := by
    intro r hr j hj i hi
    have hidx : 32 * (2048 * sIdx + j) + i = sIdx * W64K + (32 * j + i) := by dsimp [W64K]; ring
    rw [hidx]
    dsimp only [v]
    rw [Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (32 * j + i) by omega),
      Bool.true_and, Nat.add_sub_cancel_left, hml_eq]
    exact sieveML_iff sIdx r (32 * j + i) hs73 hr (by dsimp [W64K]; omega) (by dsimp [W64K]; nlinarith)
  have hlane_v : ∀ r s j, s < 2 ^ (5 - d) → j < 2048 →
      laneCnt (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s) =
        laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (2048 * sIdx + j) + s) ∧
      laneMom (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s) =
        laneMom (v r) (2 ^ d) (2 ^ (5 - d) * (2048 * sIdx + j) + s) := by
    intro r s j _ _
    have hidx_eq : ∀ i, 2 ^ d * (2 ^ (5 - d) * (2048 * sIdx + j) + s) + i =
        sIdx * W64K + (2 ^ d * (2 ^ (5 - d) * j + s) + i) := by
      intro i
      have hmul : 2 ^ d * 2 ^ (5 - d) = 32 := by rw [Nat.mul_comm, hqh]
      have : 2 ^ d * (2 ^ (5 - d) * (2048 * sIdx)) = sIdx * W64K := by
        rw [← Nat.mul_assoc, hmul]; dsimp [W64K]; ring
      nlinarith
    constructor
    · refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [bitVal, v]
      rw [hidx_eq i, Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (2 ^ d * (2 ^ (5 - d) * j + s) + i) by omega),
        Bool.true_and, Nat.add_sub_cancel_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; dsimp only [bitVal, v]
      rw [hidx_eq i, Nat.testBit_shiftLeft, decide_eq_true (show sIdx * W64K ≤ sIdx * W64K + (2 ^ d * (2 ^ (5 - d) * j + s) + i) by omega),
        Bool.true_and, Nat.add_sub_cancel_left]
  have hmap_eq : (List.range (2 ^ (5 - d))).map (fun s =>
      (packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset, laneCnt (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s)),
       packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset,
         (r * laneCnt (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s) +
          210 * laneMom (sieveML r ml fm64K) (2 ^ d) (2 ^ (5 - d) * j + s))))) =
      (List.range (2 ^ (5 - d))).map (fun s =>
      (packLanes 32 (2 ^ 11) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (2048 * sIdx + j) + s)),
       packLanes 32 (2 ^ 11) (fun j => ∑ r ∈ R210.toFinset,
         (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (2048 * sIdx + j) + s) +
          210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * (2048 * sIdx + j) + s))))) := by
    refine List.map_congr_left fun s hs => ?_
    have hs' := List.mem_range.mp hs
    rw [Prod.mk.injEq]
    constructor
    · rw [packLanes_congr_n 32 2048 (2 ^ 11) _ (by decide)]
      exact packLanes_congr_f 32 (2 ^ 11) _ _ fun j hj =>
        Finset.sum_congr rfl fun r _ => (hlane_v r s j hs' (by omega)).1
    · rw [packLanes_congr_n 32 2048 (2 ^ 11) _ (by decide)]
      exact packLanes_congr_f 32 (2 ^ 11) _ _ fun j hj =>
        Finset.sum_congr rfl fun r _ => by rw [(hlane_v r s j hs' (by omega)).1, (hlane_v r s j hs' (by omega)).2]
  rw [hmap_eq] at hrun
  have hres := walkStreams32_sound d 11 hd5 le_rfl (2048 * sIdx) v st st' hval hcov
    (by rw [ha]; dsimp [SEG_LEN_210]; ring) hv_bit hrun
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [hres.2.2, ha]; dsimp [SEG_LEN_210]; ring

theorem runSeg0_sound (st st' : St)
    (hval : Valid st) (hcov : Cover st.a) (ha : st.a = A0_210)
    (hrun : runSeg0 st = some st') :
    Valid st' ∧ Cover st'.a ∧ st'.a = SEG_LEN_210 := by
  dsimp only [runSeg0] at hrun
  set ml := buildML W64K 0 SEG_LEN_210 sievePrimes11Lit
  let v : ℕ → ℕ := fun r => sieveML r ml fm64K
  have hslice_sound : ∀ (d off depth : ℕ) (s s' : St),
      d ≤ 5 → 5 ≤ off → depth ≤ 10 → off + 2 ^ depth ≤ 2048 →
      Valid s → Cover s.a → s.a = 210 * (32 * off) →
      walkStreams32 (2 ^ d) depth (sliceStreams32 off depth (foldPlanesD d (R210.map (fun r => (r, v r))))) s = some s' →
      Valid s' ∧ Cover s'.a ∧ s'.a = 210 * (32 * (off + 2 ^ depth)) := by
    intro d off depth s s' hd5 hoff5 hdep10 hsum_le hvs hcs hsa hw
    rw [foldPlanesD_eq d hd5 ml] at hw
    dsimp only [sliceStreams32] at hw
    rw [List.map_map] at hw
    have hh32 : 2 ^ d ≤ 32 := le_trans (Nat.pow_le_pow_right (by decide) hd5) (by decide)
    have hhm : getHM (Nat.add depth 6) = halfMaskDef (32 * 2 ^ depth) := by
      rw [getHM_eq_halfMaskDef (depth + 6) (by omega) (by omega)]
      congr 1; rw [show depth + 6 - 1 = 5 + depth by omega, pow_add]; norm_num
    have hcf_lt : ∀ idx j, j < 2048 → (∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx)) < 2 ^ 32 := by
      intro idx j _
      have h1 : ∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx) ≤ ∑ _r ∈ R210.toFinset, 32 :=
        Finset.sum_le_sum fun r _ => le_trans (laneCnt_le (v r) (2 ^ d) _) hh32
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1; omega
    have hpf_lt : ∀ idx j, j < 2048 →
        (∑ r ∈ R210.toFinset, (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx) + 210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * j + idx))) < 2 ^ 32 := by
      intro idx j _
      have h1 : ∑ r ∈ R210.toFinset, (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx) + 210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * j + idx)) ≤
          ∑ _r ∈ R210.toFinset, (210 * 32 + 210 * 496) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrlt : r < 210 := R210_lt r (List.mem_toFinset.mp hr)
        have hc := le_trans (laneCnt_le (v r) (2 ^ d) (2 ^ (5 - d) * j + idx)) hh32
        have hm := laneMom_le (v r) (2 ^ d) (2 ^ (5 - d) * j + idx)
        have hm2 : 2 ^ d * (2 ^ d - 1) ≤ 32 * 31 := Nat.mul_le_mul hh32 (by omega)
        nlinarith
      have hcard : R210.toFinset.card = 48 := by rw [List.toFinset_card_of_nodup R210_nodup, R210_len]
      simp only [Finset.sum_const, hcard, smul_eq_mul] at h1; omega
    have hmap_eq : (List.range (2 ^ (5 - d))).map (fun idx =>
        (Nat.land (Nat.shiftRight (packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx))) (Nat.mul 32 off)) (getHM (Nat.add depth 6)),
         Nat.land (Nat.shiftRight (packLanes 32 2048 (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * j + idx) + 210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * j + idx)))) (Nat.mul 32 off)) (getHM (Nat.add depth 6)))) =
        (List.range (2 ^ (5 - d))).map (fun idx =>
        (packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (off + j) + idx)),
         packLanes 32 (2 ^ depth) (fun j => ∑ r ∈ R210.toFinset, (r * laneCnt (v r) (2 ^ d) (2 ^ (5 - d) * (off + j) + idx) + 210 * laneMom (v r) (2 ^ d) (2 ^ (5 - d) * (off + j) + idx))))) := by
      refine List.map_congr_left fun idx _ => ?_
      rw [hhm, packLanes_slice 32 2048 off (2 ^ depth) _ (by decide) hsum_le (hcf_lt idx),
        packLanes_slice 32 2048 off (2 ^ depth) _ (by decide) hsum_le (hpf_lt idx)]
    dsimp only [Function.comp_def] at hw
    rw [hmap_eq] at hw
    have hv_bit : ∀ r ∈ R210, ∀ j < 2 ^ depth, ∀ i < 32,
        (v r).testBit (32 * (off + j) + i) = true ↔ Nat.Prime (210 * (32 * (off + j) + i) + r) := by
      intro r hr j hj i hi
      simpa only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using
        sieveML_iff 0 r (32 * (off + j) + i) (by decide) hr (by dsimp [W64K]; omega) (by omega)
    have hres := walkStreams32_sound d depth hd5 (by omega) off v s s' hvs hcs hsa hv_bit hw
    refine ⟨hres.1, hres.2.1, ?_⟩
    rw [hres.2.2, hsa]; ring
  -- Chain the 10 slices of seg 0!
  cases h1 : walkStreams32 1 0 (sliceStreams32 5 0 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) st with
  | none => rw [h1] at hrun; simp at hrun
  | some s1 =>
    rw [h1] at hrun; dsimp only at hrun
    have r1 := hslice_sound 0 5 0 st s1 (by decide) (by decide) (by decide) (by decide) hval hcov (by rw [ha]; decide) h1
    cases h2 : walkStreams32 1 1 (sliceStreams32 6 1 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s1 with
    | none => rw [h2] at hrun; simp at hrun
    | some s2 =>
      rw [h2] at hrun; dsimp only at hrun
      have r2 := hslice_sound 0 6 1 s1 s2 (by decide) (by decide) (by decide) (by decide) r1.1 r1.2.1 r1.2.2 h2
      cases h3 : walkStreams32 1 3 (sliceStreams32 8 3 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s2 with
      | none => rw [h3] at hrun; simp at hrun
      | some s3 =>
        rw [h3] at hrun; dsimp only at hrun
        have r3 := hslice_sound 0 8 3 s2 s3 (by decide) (by decide) (by decide) (by decide) r2.1 r2.2.1 r2.2.2 h3
        cases h4 : walkStreams32 1 4 (sliceStreams32 16 4 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s3 with
        | none => rw [h4] at hrun; simp at hrun
        | some s4 =>
          rw [h4] at hrun; dsimp only at hrun
          have r4 := hslice_sound 0 16 4 s3 s4 (by decide) (by decide) (by decide) (by decide) r3.1 r3.2.1 r3.2.2 h4
          cases h5 : walkStreams32 1 5 (sliceStreams32 32 5 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s4 with
          | none => rw [h5] at hrun; simp at hrun
          | some s5 =>
            rw [h5] at hrun; dsimp only at hrun
            have r5 := hslice_sound 0 32 5 s4 s5 (by decide) (by decide) (by decide) (by decide) r4.1 r4.2.1 r4.2.2 h5
            cases h6 : walkStreams32 1 6 (sliceStreams32 64 6 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s5 with
            | none => rw [h6] at hrun; simp at hrun
            | some s6 =>
              rw [h6] at hrun; dsimp only at hrun
              have r6 := hslice_sound 0 64 6 s5 s6 (by decide) (by decide) (by decide) (by decide) r5.1 r5.2.1 r5.2.2 h6
              cases h7 : walkStreams32 1 7 (sliceStreams32 128 7 (foldPlanesD 0 (R210.map (fun r => (r, v r))))) s6 with
              | none => rw [h7] at hrun; simp at hrun
              | some s7 =>
                rw [h7] at hrun; dsimp only at hrun
                have r7 := hslice_sound 0 128 7 s6 s7 (by decide) (by decide) (by decide) (by decide) r6.1 r6.2.1 r6.2.2 h7
                cases h8 : walkStreams32 2 8 (sliceStreams32 256 8 (foldPlanesD 1 (R210.map (fun r => (r, v r))))) s7 with
                | none => rw [h8] at hrun; simp at hrun
                | some s8 =>
                  rw [h8] at hrun; dsimp only at hrun
                  have r8 := hslice_sound 1 256 8 s7 s8 (by decide) (by decide) (by decide) (by decide) r7.1 r7.2.1 r7.2.2 h8
                  cases h9 : walkStreams32 2 9 (sliceStreams32 512 9 (foldPlanesD 1 (R210.map (fun r => (r, v r))))) s8 with
                  | none => rw [h9] at hrun; simp at hrun
                  | some s9 =>
                    rw [h9] at hrun; dsimp only at hrun
                    have r9 := hslice_sound 1 512 9 s8 s9 (by decide) (by decide) (by decide) (by decide) r8.1 r8.2.1 r8.2.2 h9
                    have r10 := hslice_sound 2 1024 10 s9 st' (by decide) (by decide) (by decide) (by decide) r9.1 r9.2.1 r9.2.2 hrun
                    exact ⟨r10.1, r10.2.1, by rw [r10.2.2]; decide⟩

-- ============================================================
-- 9d. Sequential PLift Chunk Certificates (constant O(1) Peak RAM!)
-- ============================================================
private def st_0 : St := initSt210
private def st_1 : St := { a := 13762560, sb := 3710, s_lo := 3061073453304463, s_hi := 3061073891530901, l_lo := 16437460789896236, l_hi := 16437465679232975, ll_lo := 2799562923251568, ll_hi := 2799563224522127 }
private def st_2 : St := { a := 27525120, sb := 5247, s_lo := 3102373257359363, s_hi := 3102373695623033, l_lo := 17130607970331560, l_hi := 17130612860033922, ll_lo := 2840866801974666, ll_hi := 2840867091247434 }
private def st_3 : St := { a := 41287680, sb := 6426, s_lo := 3125767781119426, s_hi := 3125768219403261, l_lo := 17536073078409995, l_hi := 17536077968193342, ll_lo := 2864260076798794, ll_hi := 2864260359492770 }
private def st_4 : St := { a := 55050240, sb := 7420, s_lo := 3142034295309265, s_hi := 3142034733606492, l_lo := 17823755150827457, l_hi := 17823760040709612, ll_lo := 2880532125302316, ll_hi := 2880532403509424 }
private def st_5 : St := { a := 68812800, sb := 8296, s_lo := 3154477258666593, s_hi := 3154477696974352, l_lo := 18046898702123611, l_hi := 18046903592055840, ll_lo := 2892973851657104, ll_hi := 2892974126482999 }
private def st_6 : St := { a := 82575360, sb := 9088, s_lo := 3164529264319318, s_hi := 3164529702636166, l_lo := 18229220258885197, l_hi := 18229225148912527, ll_lo := 2903025814056656, ll_hi := 2903026086181860 }
private def st_7 : St := { a := 96337920, sb := 9816, s_lo := 3172948066112085, s_hi := 3172948504436050, l_lo := 18383370938692093, l_hi := 18383375828778460, ll_lo := 2911446501344938, ll_hi := 2911446771228081 }
private def st_8 : St := { a := 110100480, sb := 10493, s_lo := 3180189861477668, s_hi := 3180190299810314, l_lo := 18516902331309555, l_hi := 18516907221412975, ll_lo := 2918683953189099, ll_hi := 2918684221163088 }
private def st_9 : St := { a := 123863040, sb := 11130, s_lo := 3186525132237878, s_hi := 3186525570579017, l_lo := 18634685366959829, l_hi := 18634690257077561, ll_lo := 2925024647489805, ll_hi := 2925024913803549 }
private def st_10 : St := { a := 137625600, sb := 11732, s_lo := 3192164822790493, s_hi := 3192165261137415, l_lo := 18740045882593340, l_hi := 18740050772783009, ll_lo := 2930662723868717, ll_hi := 2930662988712998 }
private def st_11 : St := { a := 151388160, sb := 12304, s_lo := 3197236500348399, s_hi := 3197236938700076, l_lo := 18835356062391308, l_hi := 18835360952597982, ll_lo := 2935735743941999, ll_hi := 2935736007470807 }
private def st_12 : St := { a := 165150720, sb := 12852, s_lo := 3201844991282636, s_hi := 3201845429638940, l_lo := 18922367439375621, l_hi := 18922372329596201, ll_lo := 2940344683406711, ll_hi := 2940344945746498 }
private def st_13 : St := { a := 178913280, sb := 13376, s_lo := 3206068592318924, s_hi := 3206069030679700, l_lo := 19002410147044520, l_hi := 19002415037276901, ll_lo := 2944565819643997, ll_hi := 2944566080899918 }
private def st_14 : St := { a := 192675840, sb := 13881, s_lo := 3209958873922249, s_hi := 3209959312287439, l_lo := 19076518119194210, l_hi := 19076523009436696, ll_lo := 2948458159531039, ll_hi := 2948458419791918 }
private def st_15 : St := { a := 206438400, sb := 14368, s_lo := 3213568379902631, s_hi := 3213568818270870, l_lo := 19145510990673594, l_hi := 19145515880937732, ll_lo := 2952068273802710, ll_hi := 2952068533143011 }
private def st_16 : St := { a := 220200960, sb := 14840, s_lo := 3216932904876205, s_hi := 3216933343247325, l_lo := 19210049511804776, l_hi := 19210054402087033, ll_lo := 2955433552848287, ll_hi := 2955433811333452 }
private def st_17 : St := { a := 233963520, sb := 15296, s_lo := 3220083083097910, s_hi := 3220083521473306, l_lo := 19270674133618061, l_hi := 19270679023907746, ll_lo := 2958584464067629, ll_hi := 2958584721756453 }
private def st_18 : St := { a := 247726080, sb := 15740, s_lo := 3223046356061565, s_hi := 3223046794441196, l_lo := 19327832547455050, l_hi := 19327837437751619, ll_lo := 2961546156655967, ll_hi := 2961546413598763 }
private def st_19 : St := { a := 261488640, sb := 16171, s_lo := 3225840563690070, s_hi := 3225841002072214, l_lo := 19381899768721171, l_hi := 19381904659029205, ll_lo := 2964339627608664, ll_hi := 2964339883848283 }
private def st_20 : St := { a := 275251200, sb := 16591, s_lo := 3228482704975677, s_hi := 3228483143360316, l_lo := 19433193063105007, l_hi := 19433197953423137, ll_lo := 2966982585307832, ll_hi := 2966982840884051 }
private def st_21 : St := { a := 289013760, sb := 17001, s_lo := 3230989986853917, s_hi := 3230990425240974, l_lo := 19481983227271111, l_hi := 19481988117598204, ll_lo := 2969490100080290, ll_hi := 2969490355028808 }
private def st_22 : St := { a := 302776320, sb := 17401, s_lo := 3233375159357281, s_hi := 3233375597746684, l_lo := 19528503242902975, l_hi := 19528508133238110, ll_lo := 2971875101748932, ll_hi := 2971875356101949 }
private def st_23 : St := { a := 316538880, sb := 17792, s_lo := 3235649176841734, s_hi := 3235649615233439, l_lo := 19572955005471040, l_hi := 19572959895813471, ll_lo := 2974148765376270, ll_hi := 2974149019162985 }
private def st_24 : St := { a := 330301440, sb := 18175, s_lo := 3237820224048638, s_hi := 3237820662442625, l_lo := 19615514619887288, l_hi := 19615519510236329, ll_lo := 2976320814018914, ll_hi := 2976321067265898 }
private def st_25 : St := { a := 344064000, sb := 18549, s_lo := 3239899254109601, s_hi := 3239899692505860, l_lo := 19656336614405160, l_hi := 19656341504760298, ll_lo := 2978399759009677, ll_hi := 2978400011741239 }
private def st_26 : St := { a := 357826560, sb := 18917, s_lo := 3241892319137365, s_hi := 3241892757535838, l_lo := 19695557327556187, l_hi := 19695562217917029, ll_lo := 2980393092605015, ll_hi := 2980393344843508 }
private def st_27 : St := { a := 371589120, sb := 19277, s_lo := 3243805821101636, s_hi := 3243806259502295, l_lo := 19733297655536972, l_hi := 19733302545903005, ll_lo := 2982307443884149, ll_hi := 2982307695650083 }
private def st_28 : St := { a := 385351680, sb := 19631, s_lo := 3245648926509921, s_hi := 3245649364914704, l_lo := 19769665299705582, l_hi := 19769670190076398, ll_lo := 2984148705991168, ll_hi := 2984148957305606 }
private def st_29 : St := { a := 399114240, sb := 19978, s_lo := 3247421471133731, s_hi := 3247421909540695, l_lo := 19804756619514984, l_hi := 19804761509890401, ll_lo := 2985922140815196, ll_hi := 2985922391693609 }
private def st_30 : St := { a := 412876800, sb := 20320, s_lo := 3249131885626552, s_hi := 3249132324035024, l_lo := 19838658171187050, l_hi := 19838663061572803, ll_lo := 2987632465725653, ll_hi := 2987632716183636 }
private def st_31 : St := { a := 426639360, sb := 20656, s_lo := 3250783700775829, s_hi := 3250784139186440, l_lo := 19871447994008316, l_hi := 19871452884398213, ll_lo := 2989283925941689, ll_hi := 2989284175995173 }
private def st_32 : St := { a := 440401920, sb := 20986, s_lo := 3252379378732896, s_hi := 3252379817145655, l_lo := 19903196692321217, l_hi := 19903201582715070, ll_lo := 2990880355289394, ll_hi := 2990880604952544 }
private def st_33 : St := { a := 454164480, sb := 21312, s_lo := 3253924715521530, s_hi := 3253925153936428, l_lo := 19933968350986372, l_hi := 19933973241383998, ll_lo := 2992425227507653, ll_hi := 2992425476793732 }
private def st_34 : St := { a := 467927040, sb := 21632, s_lo := 3255421852639875, s_hi := 3255422291056891, l_lo := 19963821314134502, l_hi := 19963826204535783, ll_lo := 2993921699816009, ll_hi := 2993921948737464 }
private def st_35 : St := { a := 481689600, sb := 21948, s_lo := 3256872721232538, s_hi := 3256873159651676, l_lo := 19992808851006270, l_hi := 19992813741411029, ll_lo := 2995372650099725, ll_hi := 2995372898668190 }
private def st_36 : St := { a := 495452160, sb := 22259, s_lo := 3258280781889849, s_hi := 3258281220311089, l_lo := 20020979727971491, l_hi := 20020984618379656, ll_lo := 2996780708801465, ll_hi := 2996780957027966 }
private def st_37 : St := { a := 509214720, sb := 22566, s_lo := 3259647172599079, s_hi := 3259647611022429, l_lo := 20048378702158179, l_hi := 20048383592569616, ll_lo := 2998148286397393, ll_hi := 2998148534292258 }
private def st_38 : St := { a := 522977280, sb := 22869, s_lo := 3260975798643929, s_hi := 3260976237071387, l_lo := 20075046949238179, l_hi := 20075051839654010, ll_lo := 2999477597169523, ll_hi := 2999477844744645 }
private def st_39 : St := { a := 536739840, sb := 23168, s_lo := 3262269491974125, s_hi := 3262269930403676, l_lo := 20101022435640069, l_hi := 20101027326059010, ll_lo := 3000770679862681, ll_hi := 3000770927125241 }
private def st_40 : St := { a := 550502400, sb := 23463, s_lo := 3263528101609781, s_hi := 3263528540041436, l_lo := 20126340243622999, l_hi := 20126345134044957, ll_lo := 3002029415689181, ll_hi := 3002029662647895 }
private def st_41 : St := { a := 564264960, sb := 23755, s_lo := 3264754360303898, s_hi := 3264754798737640, l_lo := 20151032856212026, l_hi := 20151037746636952, ll_lo := 3003255544096354, ll_hi := 3003255790759499 }
private def st_42 : St := { a := 578027520, sb := 24043, s_lo := 3265949228800529, s_hi := 3265949667236360, l_lo := 20175130407789782, l_hi := 20175135298217603, ll_lo := 3004450676609585, ll_hi := 3004450922985057 }
private def st_43 : St := { a := 591790080, sb := 24327, s_lo := 3267115533262569, s_hi := 3267115971700492, l_lo := 20198660905198675, l_hi := 20198665795629341, ll_lo := 3005616309030398, ll_hi := 3005616555125666 }
private def st_44 : St := { a := 605552640, sb := 24608, s_lo := 3268253530712463, s_hi := 3268253969152469, l_lo := 20221650423422111, l_hi := 20221655313855538, ll_lo := 3006753832217436, ll_hi := 3006754078039619 }
private def st_45 : St := { a := 619315200, sb := 24887, s_lo := 3269363505180844, s_hi := 3269363943622936, l_lo := 20244123279272925, l_hi := 20244128169709072, ll_lo := 3007864541643426, ll_hi := 3007864787199309 }
private def st_46 : St := { a := 633077760, sb := 25162, s_lo := 3270448751914274, s_hi := 3270449190357517, l_lo := 20266102185990349, l_hi := 20266107076430055, ll_lo := 3008949645891131, ll_hi := 3008949891186218 }
private def st_47 : St := { a := 646840320, sb := 25434, s_lo := 3271509260529300, s_hi := 3271509698973689, l_lo := 20287608391210017, l_hi := 20287613281653082, ll_lo := 3010010274224235, ll_hi := 3010010519264707 }
private def st_48 : St := { a := 660602880, sb := 25703, s_lo := 3272546750295959, s_hi := 3272547188741496, l_lo := 20308661800406597, l_hi := 20308666690852913, ll_lo := 3011047483355719, ll_hi := 3011047728147492 }
private def st_49 : St := { a := 674365440, sb := 25969, s_lo := 3273561415768518, s_hi := 3273561854216126, l_lo := 20329281087608129, l_hi := 20329285978057002, ll_lo := 3012062263508710, ll_hi := 3012062508058399 }
private def st_50 : St := { a := 688128000, sb := 26233, s_lo := 3274554515560946, s_hi := 3274554954009665, l_lo := 20349483794924474, l_hi := 20349488685376340, ll_lo := 3013055543861518, ll_hi := 3013055788173517 }
private def st_51 : St := { a := 701890560, sb := 26494, s_lo := 3275527527896517, s_hi := 3275527966347305, l_lo := 20369286422219480, l_hi := 20369291312673865, ll_lo := 3014028197442661, ll_hi := 3014028441523187 }
private def st_52 : St := { a := 715653120, sb := 26752, s_lo := 3276480080937632, s_hi := 3276480519390497, l_lo := 20388704508075410, l_hi := 20388709398532271, ll_lo := 3014981045552253, ll_hi := 3014981289406254 }
private def st_53 : St := { a := 729415680, sb := 27008, s_lo := 3277413832892011, s_hi := 3277414271345982, l_lo := 20407752703045063, l_hi := 20407757593504550, ll_lo := 3015914861753257, ll_hi := 3015915105384520 }
private def st_54 : St := { a := 743178240, sb := 27262, s_lo := 3278329438770112, s_hi := 3278329877225190, l_lo := 20426444836056195, l_hi := 20426449726518247, ll_lo := 3016830375485991, ll_hi := 3016830618899125 }
private def st_55 : St := { a := 756940800, sb := 27513, s_lo := 3279226809832866, s_hi := 3279227248290010, l_lo := 20444793974723262, l_hi := 20444798865187721, ll_lo := 3017728275349715, ll_hi := 3017728518550126 }
private def st_56 : St := { a := 770703360, sb := 27762, s_lo := 3280107389300828, s_hi := 3280107827762072, l_lo := 20462812480223861, l_hi := 20462817370692512, ll_lo := 3018609212084252, ll_hi := 3018609455078358 }
private def st_57 : St := { a := 784465920, sb := 28009, s_lo := 3280972067249983, s_hi := 3280972505713294, l_lo := 20480512057322146, l_hi := 20480516947793168, ll_lo := 3019473801287973, ll_hi := 3019474044077708 }
private def st_58 : St := { a := 798228480, sb := 28253, s_lo := 3281821563745601, s_hi := 3281822002210005, l_lo := 20497903800033080, l_hi := 20497908690506382, ll_lo := 3020322625888962, ll_hi := 3020322868477235 }
private def st_59 : St := { a := 811991040, sb := 28496, s_lo := 3282655200027175, s_hi := 3282655638492649, l_lo := 20514998233391485, l_hi := 20515003123866968, ll_lo := 3021156238410393, ll_hi := 3021156480801005 }
private def st_60 : St := { a := 825753600, sb := 28736, s_lo := 3283474070576131, s_hi := 3283474509042678, l_lo := 20531805351706973, l_hi := 20531810242184627, ll_lo := 3021975163041619, ll_hi := 3021975405238219 }
private def st_61 : St := { a := 839516160, sb := 28975, s_lo := 3284278890937081, s_hi := 3284279329404704, l_lo := 20548334653657310, l_hi := 20548339544137060, ll_lo := 3022779897535220, ll_hi := 3022780139541333 }
private def st_62 : St := { a := 853278720, sb := 29211, s_lo := 3285069801965663, s_hi := 3285070240435340, l_lo := 20564595174527973, l_hi := 20564600065010028, ll_lo := 3023570914948243, ll_hi := 3023571156768329 }
private def st_63 : St := { a := 867041280, sb := 29446, s_lo := 3285847325787155, s_hi := 3285847764257893, l_lo := 20580595515873569, l_hi := 20580600406357630, ll_lo := 3024348665245326, ll_hi := 3024348906881662 }
private def st_64 : St := { a := 880803840, sb := 29679, s_lo := 3286611934189782, s_hi := 3286612372661585, l_lo := 20596343872840874, l_hi := 20596348763326885, ll_lo := 3025113576769025, ll_hi := 3025113818224787 }
private def st_65 : St := { a := 894566400, sb := 29910, s_lo := 3287364319036203, s_hi := 3287364757510065, l_lo := 20611848059375755, l_hi := 20611852949864029, ll_lo := 3025866057599578, ll_hi := 3025866298878884 }
private def st_66 : St := { a := 908328960, sb := 30139, s_lo := 3288104484355813, s_hi := 3288104922833772, l_lo := 20627115531504477, l_hi := 20627120421996903, ll_lo := 3026606496808288, ll_hi := 3026606737916270 }
private def st_67 : St := { a := 922091520, sb := 30366, s_lo := 3288834080918728, s_hi := 3288834519398750, l_lo := 20642153408867919, l_hi := 20642158299362591, ll_lo := 3027335265618313, ll_hi := 3027335506555731 }
private def st_68 : St := { a := 935854080, sb := 30592, s_lo := 3289551296584111, s_hi := 3289551735065200, l_lo := 20656968494652290, l_hi := 20656973385148758, ll_lo := 3028052718470891, ll_hi := 3028052959239492 }
private def st_69 : St := { a := 949616640, sb := 30816, s_lo := 3290257519744630, s_hi := 3290257958226780, l_lo := 20671567294072685, l_hi := 20671572184570911, ll_lo := 3028759194020443, ll_hi := 3028759434622955 }
private def st_70 : St := { a := 963379200, sb := 31039, s_lo := 3290953622936352, s_hi := 3290954061419559, l_lo := 20685956031524058, l_hi := 20685960922024004, ll_lo := 3029455016055441, ll_hi := 3029455256494499 }
private def st_71 : St := { a := 977141760, sb := 31260, s_lo := 3291638880815950, s_hi := 3291639319300210, l_lo := 20700140666515277, l_hi := 20700145557016928, ll_lo := 3030140494352144, ll_hi := 3030140734630329 }
private def st_72 : St := { a := 990904320, sb := 31479, s_lo := 3292314457016786, s_hi := 3292314895502110, l_lo := 20714126908489279, l_hi := 20714131798992631, ll_lo := 3030815925468728, ll_hi := 3030816165588473 }
private def st_73 : St := { a := 1004666880, sb := 31697, s_lo := 3292980128743083, s_hi := 3292980567229467, l_lo := 20727920230620895, l_hi := 20727925121125912, ll_lo := 3031481593483823, ll_hi := 3031481833447550 }

private def chk_0 : PLift (runSeg0 st_0 = some st_1) := PLift.up (by decide +kernel)
private def chk_1 : PLift (runSegSub 2 1 st_1 = some st_2) := PLift.up (by decide +kernel)
private def chk_2 : PLift (runSegSub 2 2 st_2 = some st_3) := PLift.up (by decide +kernel)
private def chk_3 : PLift (runSegSub 3 3 st_3 = some st_4) := PLift.up (by decide +kernel)
private def chk_4 : PLift (runSegSub 3 4 st_4 = some st_5) := PLift.up (by decide +kernel)
private def chk_5 : PLift (runSegSub 4 5 st_5 = some st_6) := PLift.up (by decide +kernel)
private def chk_6 : PLift (runSegSub 4 6 st_6 = some st_7) := PLift.up (by decide +kernel)
private def chk_7 : PLift (runSegSub 3 7 st_7 = some st_8) := PLift.up (by decide +kernel)
private def chk_8 : PLift (runSegSub 3 8 st_8 = some st_9) := PLift.up (by decide +kernel)
private def chk_9 : PLift (runSegSub 5 9 st_9 = some st_10) := PLift.up (by decide +kernel)
private def chk_10 : PLift (runSegSub 4 10 st_10 = some st_11) := PLift.up (by decide +kernel)
private def chk_11 : PLift (runSegSub 4 11 st_11 = some st_12) := PLift.up (by decide +kernel)
private def chk_12 : PLift (runSegSub 4 12 st_12 = some st_13) := PLift.up (by decide +kernel)
private def chk_13 : PLift (runSegSub 4 13 st_13 = some st_14) := PLift.up (by decide +kernel)
private def chk_14 : PLift (runSegSub 5 14 st_14 = some st_15) := PLift.up (by decide +kernel)
private def chk_15 : PLift (runSegSub 5 15 st_15 = some st_16) := PLift.up (by decide +kernel)
private def chk_16 : PLift (runSegSub 4 16 st_16 = some st_17) := PLift.up (by decide +kernel)
private def chk_17 : PLift (runSegSub 4 17 st_17 = some st_18) := PLift.up (by decide +kernel)
private def chk_18 : PLift (runSegSub 5 18 st_18 = some st_19) := PLift.up (by decide +kernel)
private def chk_19 : PLift (runSegSub 5 19 st_19 = some st_20) := PLift.up (by decide +kernel)
private def chk_20 : PLift (runSegSub 5 20 st_20 = some st_21) := PLift.up (by decide +kernel)
private def chk_21 : PLift (runSegSub 5 21 st_21 = some st_22) := PLift.up (by decide +kernel)
private def chk_22 : PLift (runSegSub 5 22 st_22 = some st_23) := PLift.up (by decide +kernel)
private def chk_23 : PLift (runSegSub 5 23 st_23 = some st_24) := PLift.up (by decide +kernel)
private def chk_24 : PLift (runSegSub 5 24 st_24 = some st_25) := PLift.up (by decide +kernel)
private def chk_25 : PLift (runSegSub 5 25 st_25 = some st_26) := PLift.up (by decide +kernel)
private def chk_26 : PLift (runSegSub 5 26 st_26 = some st_27) := PLift.up (by decide +kernel)
private def chk_27 : PLift (runSegSub 4 27 st_27 = some st_28) := PLift.up (by decide +kernel)
private def chk_28 : PLift (runSegSub 5 28 st_28 = some st_29) := PLift.up (by decide +kernel)
private def chk_29 : PLift (runSeg64 29 st_29 = some st_30) := PLift.up (by decide +kernel)
private def chk_30 : PLift (runSegSub 5 30 st_30 = some st_31) := PLift.up (by decide +kernel)
private def chk_31 : PLift (runSegSub 5 31 st_31 = some st_32) := PLift.up (by decide +kernel)
private def chk_32 : PLift (runSegSub 5 32 st_32 = some st_33) := PLift.up (by decide +kernel)
private def chk_33 : PLift (runSegSub 5 33 st_33 = some st_34) := PLift.up (by decide +kernel)
private def chk_34 : PLift (runSegSub 5 34 st_34 = some st_35) := PLift.up (by decide +kernel)
private def chk_35 : PLift (runSegSub 5 35 st_35 = some st_36) := PLift.up (by decide +kernel)
private def chk_36 : PLift (runSegSub 5 36 st_36 = some st_37) := PLift.up (by decide +kernel)
private def chk_37 : PLift (runSegSub 4 37 st_37 = some st_38) := PLift.up (by decide +kernel)
private def chk_38 : PLift (runSegSub 5 38 st_38 = some st_39) := PLift.up (by decide +kernel)
private def chk_39 : PLift (runSegSub 5 39 st_39 = some st_40) := PLift.up (by decide +kernel)
private def chk_40 : PLift (runSegSub 5 40 st_40 = some st_41) := PLift.up (by decide +kernel)
private def chk_41 : PLift (runSegSub 5 41 st_41 = some st_42) := PLift.up (by decide +kernel)
private def chk_42 : PLift (runSegSub 5 42 st_42 = some st_43) := PLift.up (by decide +kernel)
private def chk_43 : PLift (runSegSub 5 43 st_43 = some st_44) := PLift.up (by decide +kernel)
private def chk_44 : PLift (runSegSub 5 44 st_44 = some st_45) := PLift.up (by decide +kernel)
private def chk_45 : PLift (runSeg64 45 st_45 = some st_46) := PLift.up (by decide +kernel)
private def chk_46 : PLift (runSeg64 46 st_46 = some st_47) := PLift.up (by decide +kernel)
private def chk_47 : PLift (runSeg64 47 st_47 = some st_48) := PLift.up (by decide +kernel)
private def chk_48 : PLift (runSegSub 5 48 st_48 = some st_49) := PLift.up (by decide +kernel)
private def chk_49 : PLift (runSeg64 49 st_49 = some st_50) := PLift.up (by decide +kernel)
private def chk_50 : PLift (runSegSub 5 50 st_50 = some st_51) := PLift.up (by decide +kernel)
private def chk_51 : PLift (runSegSub 5 51 st_51 = some st_52) := PLift.up (by decide +kernel)
private def chk_52 : PLift (runSeg64 52 st_52 = some st_53) := PLift.up (by decide +kernel)
private def chk_53 : PLift (runSeg64 53 st_53 = some st_54) := PLift.up (by decide +kernel)
private def chk_54 : PLift (runSegSub 5 54 st_54 = some st_55) := PLift.up (by decide +kernel)
private def chk_55 : PLift (runSegSub 4 55 st_55 = some st_56) := PLift.up (by decide +kernel)
private def chk_56 : PLift (runSegSub 5 56 st_56 = some st_57) := PLift.up (by decide +kernel)
private def chk_57 : PLift (runSeg64 57 st_57 = some st_58) := PLift.up (by decide +kernel)
private def chk_58 : PLift (runSeg64 58 st_58 = some st_59) := PLift.up (by decide +kernel)
private def chk_59 : PLift (runSeg64 59 st_59 = some st_60) := PLift.up (by decide +kernel)
private def chk_60 : PLift (runSeg64 60 st_60 = some st_61) := PLift.up (by decide +kernel)
private def chk_61 : PLift (runSegSub 5 61 st_61 = some st_62) := PLift.up (by decide +kernel)
private def chk_62 : PLift (runSeg64 62 st_62 = some st_63) := PLift.up (by decide +kernel)
private def chk_63 : PLift (runSeg64 63 st_63 = some st_64) := PLift.up (by decide +kernel)
private def chk_64 : PLift (runSegSub 5 64 st_64 = some st_65) := PLift.up (by decide +kernel)
private def chk_65 : PLift (runSegSub 4 65 st_65 = some st_66) := PLift.up (by decide +kernel)
private def chk_66 : PLift (runSegSub 5 66 st_66 = some st_67) := PLift.up (by decide +kernel)
private def chk_67 : PLift (runSeg64 67 st_67 = some st_68) := PLift.up (by decide +kernel)
private def chk_68 : PLift (runSeg64 68 st_68 = some st_69) := PLift.up (by decide +kernel)
private def chk_69 : PLift (runSeg64 69 st_69 = some st_70) := PLift.up (by decide +kernel)
private def chk_70 : PLift (runSeg64 70 st_70 = some st_71) := PLift.up (by decide +kernel)
private def chk_71 : PLift (runSeg64 71 st_71 = some st_72) := PLift.up (by decide +kernel)
private def chk_72 : PLift (runSeg64 72 st_72 = some st_73) := PLift.up (by decide +kernel)

theorem allChunks_sound : Valid st_73 ∧ Cover st_73.a ∧ st_73.a = 73 * SEG_LEN_210 := by
  have h0 : Valid st_0 ∧ Cover st_0.a ∧ st_0.a = A0_210 := ⟨initSt210_valid.1, initSt210_valid.2, rfl⟩
  have h1 := runSeg0_sound st_0 st_1 h0.1 h0.2.1 h0.2.2 chk_0.down
  have h2 := runSegSub_sound 2 1 st_1 st_2 (by decide) (by decide) (by decide) h1.1 h1.2.1 (h1.2.2.trans (by ring)) chk_1.down
  have h3 := runSegSub_sound 2 2 st_2 st_3 (by decide) (by decide) (by decide) h2.1 h2.2.1 (h2.2.2) chk_2.down
  have h4 := runSegSub_sound 3 3 st_3 st_4 (by decide) (by decide) (by decide) h3.1 h3.2.1 (h3.2.2) chk_3.down
  have h5 := runSegSub_sound 3 4 st_4 st_5 (by decide) (by decide) (by decide) h4.1 h4.2.1 (h4.2.2) chk_4.down
  have h6 := runSegSub_sound 4 5 st_5 st_6 (by decide) (by decide) (by decide) h5.1 h5.2.1 (h5.2.2) chk_5.down
  have h7 := runSegSub_sound 4 6 st_6 st_7 (by decide) (by decide) (by decide) h6.1 h6.2.1 (h6.2.2) chk_6.down
  have h8 := runSegSub_sound 3 7 st_7 st_8 (by decide) (by decide) (by decide) h7.1 h7.2.1 (h7.2.2) chk_7.down
  have h9 := runSegSub_sound 3 8 st_8 st_9 (by decide) (by decide) (by decide) h8.1 h8.2.1 (h8.2.2) chk_8.down
  have h10 := runSegSub_sound 5 9 st_9 st_10 (by decide) (by decide) (by decide) h9.1 h9.2.1 (h9.2.2) chk_9.down
  have h11 := runSegSub_sound 4 10 st_10 st_11 (by decide) (by decide) (by decide) h10.1 h10.2.1 (h10.2.2) chk_10.down
  have h12 := runSegSub_sound 4 11 st_11 st_12 (by decide) (by decide) (by decide) h11.1 h11.2.1 (h11.2.2) chk_11.down
  have h13 := runSegSub_sound 4 12 st_12 st_13 (by decide) (by decide) (by decide) h12.1 h12.2.1 (h12.2.2) chk_12.down
  have h14 := runSegSub_sound 4 13 st_13 st_14 (by decide) (by decide) (by decide) h13.1 h13.2.1 (h13.2.2) chk_13.down
  have h15 := runSegSub_sound 5 14 st_14 st_15 (by decide) (by decide) (by decide) h14.1 h14.2.1 (h14.2.2) chk_14.down
  have h16 := runSegSub_sound 5 15 st_15 st_16 (by decide) (by decide) (by decide) h15.1 h15.2.1 (h15.2.2) chk_15.down
  have h17 := runSegSub_sound 4 16 st_16 st_17 (by decide) (by decide) (by decide) h16.1 h16.2.1 (h16.2.2) chk_16.down
  have h18 := runSegSub_sound 4 17 st_17 st_18 (by decide) (by decide) (by decide) h17.1 h17.2.1 (h17.2.2) chk_17.down
  have h19 := runSegSub_sound 5 18 st_18 st_19 (by decide) (by decide) (by decide) h18.1 h18.2.1 (h18.2.2) chk_18.down
  have h20 := runSegSub_sound 5 19 st_19 st_20 (by decide) (by decide) (by decide) h19.1 h19.2.1 (h19.2.2) chk_19.down
  have h21 := runSegSub_sound 5 20 st_20 st_21 (by decide) (by decide) (by decide) h20.1 h20.2.1 (h20.2.2) chk_20.down
  have h22 := runSegSub_sound 5 21 st_21 st_22 (by decide) (by decide) (by decide) h21.1 h21.2.1 (h21.2.2) chk_21.down
  have h23 := runSegSub_sound 5 22 st_22 st_23 (by decide) (by decide) (by decide) h22.1 h22.2.1 (h22.2.2) chk_22.down
  have h24 := runSegSub_sound 5 23 st_23 st_24 (by decide) (by decide) (by decide) h23.1 h23.2.1 (h23.2.2) chk_23.down
  have h25 := runSegSub_sound 5 24 st_24 st_25 (by decide) (by decide) (by decide) h24.1 h24.2.1 (h24.2.2) chk_24.down
  have h26 := runSegSub_sound 5 25 st_25 st_26 (by decide) (by decide) (by decide) h25.1 h25.2.1 (h25.2.2) chk_25.down
  have h27 := runSegSub_sound 5 26 st_26 st_27 (by decide) (by decide) (by decide) h26.1 h26.2.1 (h26.2.2) chk_26.down
  have h28 := runSegSub_sound 4 27 st_27 st_28 (by decide) (by decide) (by decide) h27.1 h27.2.1 (h27.2.2) chk_27.down
  have h29 := runSegSub_sound 5 28 st_28 st_29 (by decide) (by decide) (by decide) h28.1 h28.2.1 (h28.2.2) chk_28.down
  have h30 := runSeg64_sound 29 st_29 st_30 (by decide) (by decide) h29.1 h29.2.1 (h29.2.2) chk_29.down
  have h31 := runSegSub_sound 5 30 st_30 st_31 (by decide) (by decide) (by decide) h30.1 h30.2.1 (h30.2.2) chk_30.down
  have h32 := runSegSub_sound 5 31 st_31 st_32 (by decide) (by decide) (by decide) h31.1 h31.2.1 (h31.2.2) chk_31.down
  have h33 := runSegSub_sound 5 32 st_32 st_33 (by decide) (by decide) (by decide) h32.1 h32.2.1 (h32.2.2) chk_32.down
  have h34 := runSegSub_sound 5 33 st_33 st_34 (by decide) (by decide) (by decide) h33.1 h33.2.1 (h33.2.2) chk_33.down
  have h35 := runSegSub_sound 5 34 st_34 st_35 (by decide) (by decide) (by decide) h34.1 h34.2.1 (h34.2.2) chk_34.down
  have h36 := runSegSub_sound 5 35 st_35 st_36 (by decide) (by decide) (by decide) h35.1 h35.2.1 (h35.2.2) chk_35.down
  have h37 := runSegSub_sound 5 36 st_36 st_37 (by decide) (by decide) (by decide) h36.1 h36.2.1 (h36.2.2) chk_36.down
  have h38 := runSegSub_sound 4 37 st_37 st_38 (by decide) (by decide) (by decide) h37.1 h37.2.1 (h37.2.2) chk_37.down
  have h39 := runSegSub_sound 5 38 st_38 st_39 (by decide) (by decide) (by decide) h38.1 h38.2.1 (h38.2.2) chk_38.down
  have h40 := runSegSub_sound 5 39 st_39 st_40 (by decide) (by decide) (by decide) h39.1 h39.2.1 (h39.2.2) chk_39.down
  have h41 := runSegSub_sound 5 40 st_40 st_41 (by decide) (by decide) (by decide) h40.1 h40.2.1 (h40.2.2) chk_40.down
  have h42 := runSegSub_sound 5 41 st_41 st_42 (by decide) (by decide) (by decide) h41.1 h41.2.1 (h41.2.2) chk_41.down
  have h43 := runSegSub_sound 5 42 st_42 st_43 (by decide) (by decide) (by decide) h42.1 h42.2.1 (h42.2.2) chk_42.down
  have h44 := runSegSub_sound 5 43 st_43 st_44 (by decide) (by decide) (by decide) h43.1 h43.2.1 (h43.2.2) chk_43.down
  have h45 := runSegSub_sound 5 44 st_44 st_45 (by decide) (by decide) (by decide) h44.1 h44.2.1 (h44.2.2) chk_44.down
  have h46 := runSeg64_sound 45 st_45 st_46 (by decide) (by decide) h45.1 h45.2.1 (h45.2.2) chk_45.down
  have h47 := runSeg64_sound 46 st_46 st_47 (by decide) (by decide) h46.1 h46.2.1 (h46.2.2) chk_46.down
  have h48 := runSeg64_sound 47 st_47 st_48 (by decide) (by decide) h47.1 h47.2.1 (h47.2.2) chk_47.down
  have h49 := runSegSub_sound 5 48 st_48 st_49 (by decide) (by decide) (by decide) h48.1 h48.2.1 (h48.2.2) chk_48.down
  have h50 := runSeg64_sound 49 st_49 st_50 (by decide) (by decide) h49.1 h49.2.1 (h49.2.2) chk_49.down
  have h51 := runSegSub_sound 5 50 st_50 st_51 (by decide) (by decide) (by decide) h50.1 h50.2.1 (h50.2.2) chk_50.down
  have h52 := runSegSub_sound 5 51 st_51 st_52 (by decide) (by decide) (by decide) h51.1 h51.2.1 (h51.2.2) chk_51.down
  have h53 := runSeg64_sound 52 st_52 st_53 (by decide) (by decide) h52.1 h52.2.1 (h52.2.2) chk_52.down
  have h54 := runSeg64_sound 53 st_53 st_54 (by decide) (by decide) h53.1 h53.2.1 (h53.2.2) chk_53.down
  have h55 := runSegSub_sound 5 54 st_54 st_55 (by decide) (by decide) (by decide) h54.1 h54.2.1 (h54.2.2) chk_54.down
  have h56 := runSegSub_sound 4 55 st_55 st_56 (by decide) (by decide) (by decide) h55.1 h55.2.1 (h55.2.2) chk_55.down
  have h57 := runSegSub_sound 5 56 st_56 st_57 (by decide) (by decide) (by decide) h56.1 h56.2.1 (h56.2.2) chk_56.down
  have h58 := runSeg64_sound 57 st_57 st_58 (by decide) (by decide) h57.1 h57.2.1 (h57.2.2) chk_57.down
  have h59 := runSeg64_sound 58 st_58 st_59 (by decide) (by decide) h58.1 h58.2.1 (h58.2.2) chk_58.down
  have h60 := runSeg64_sound 59 st_59 st_60 (by decide) (by decide) h59.1 h59.2.1 (h59.2.2) chk_59.down
  have h61 := runSeg64_sound 60 st_60 st_61 (by decide) (by decide) h60.1 h60.2.1 (h60.2.2) chk_60.down
  have h62 := runSegSub_sound 5 61 st_61 st_62 (by decide) (by decide) (by decide) h61.1 h61.2.1 (h61.2.2) chk_61.down
  have h63 := runSeg64_sound 62 st_62 st_63 (by decide) (by decide) h62.1 h62.2.1 (h62.2.2) chk_62.down
  have h64 := runSeg64_sound 63 st_63 st_64 (by decide) (by decide) h63.1 h63.2.1 (h63.2.2) chk_63.down
  have h65 := runSegSub_sound 5 64 st_64 st_65 (by decide) (by decide) (by decide) h64.1 h64.2.1 (h64.2.2) chk_64.down
  have h66 := runSegSub_sound 4 65 st_65 st_66 (by decide) (by decide) (by decide) h65.1 h65.2.1 (h65.2.2) chk_65.down
  have h67 := runSegSub_sound 5 66 st_66 st_67 (by decide) (by decide) (by decide) h66.1 h66.2.1 (h66.2.2) chk_66.down
  have h68 := runSeg64_sound 67 st_67 st_68 (by decide) (by decide) h67.1 h67.2.1 (h67.2.2) chk_67.down
  have h69 := runSeg64_sound 68 st_68 st_69 (by decide) (by decide) h68.1 h68.2.1 (h68.2.2) chk_68.down
  have h70 := runSeg64_sound 69 st_69 st_70 (by decide) (by decide) h69.1 h69.2.1 (h69.2.2) chk_69.down
  have h71 := runSeg64_sound 70 st_70 st_71 (by decide) (by decide) h70.1 h70.2.1 (h70.2.2) chk_70.down
  have h72 := runSeg64_sound 71 st_71 st_72 (by decide) (by decide) h71.1 h71.2.1 (h71.2.2) chk_71.down
  have h73 := runSeg64_sound 72 st_72 st_73 (by decide) (by decide) h72.1 h72.2.1 (h72.2.2) chk_72.down
  exact h73

theorem mertens_main :
    ∀ (x2 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x2 → x2 ≤ ((10 : ℝ) ^ (9 : ℕ) : ℝ) →
      Real.log (Real.log x2) + M_const - 2964e-9 / Real.log x2 ≤
        ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧
      ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤
        Real.log (Real.log x2) + M_const + (2 : ℝ) / (√x2 * Real.log x2) := by
  have hres := allChunks_sound
  intro x2 hx1 hx2
  have hle_a : x2 ≤ (st_73.a : ℝ) := by
    have h1 : ((10 : ℝ) ^ (9 : ℕ) : ℝ) ≤ (st_73.a : ℝ) := by
      rw [hres.2.2]; dsimp [SEG_LEN_210]; norm_num
    linarith
  have hle_9 : x2 ≤ (10 : ℝ) ^ (9 : ℕ) := by
    have h1 : ((10 : ℝ) ^ (9 : ℕ) : ℝ) ≤ (10 : ℝ) ^ (9 : ℕ) := by norm_num
    linarith
  exact hres.2.1 x2 hx1 hle_a hle_9

end Mertens10e9

theorem Conjectures.Cuts.Task13c79ee6587a766928235438 : (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (6 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (9 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + (2 : ℝ) / (√x2 * Real.log x2)) := by
  exact Mertens10e9.mertens_main
