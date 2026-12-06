import Goldbach.Defs

/-!
# Goldbach.ModelCount, part 1: counting

Correlations of the model `Λ*(m) = ∑_{d ∣ m, d ≤ Q0} w_d` are expanded into weighted counts of
integers in an interval satisfying two congruence conditions, and those counts are evaluated up
to a bounded error.  The outcome is that the three correlation sums (Goldbach count, shifted
pair count, mean square) equal `T · sing Q0 a + O((Q0·Wm)²)`, where `sing` is a quadratic form
in the weights (the truncated singular series, evaluated in part 2).
-/

namespace Goldbach.ModelCount

open Finset

/-! ## Residue classes in an interval -/

/-- A residue class modulo `L` has `(B - A)/L + θ`, `|θ| ≤ 1`, elements in `(A, B]`. -/
lemma card_modEq_Ioc_sub_abs_le (A B L v : ℕ) (hL : 0 < L) (hAB : A ≤ B) :
    |((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℝ) - ((B : ℝ) - A) / L| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card A B hL v
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hABq : (A : ℚ) ≤ B := by exact_mod_cast hAB
  have h1 := Int.floor_le (((B : ℚ) - v) / L)
  have h2 := Int.lt_floor_add_one (((B : ℚ) - v) / L)
  have h3 := Int.floor_le (((A : ℚ) - v) / L)
  have h4 := Int.lt_floor_add_one (((A : ℚ) - v) / L)
  obtain ⟨fx, hfx⟩ : ∃ fx : ℤ, fx = ⌊((B : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  obtain ⟨fy, hfy⟩ : ∃ fy : ℤ, fy = ⌊((A : ℚ) - v) / L⌋ := ⟨_, rfl⟩
  rw [← hfx, ← hfy] at h
  rw [← hfx] at h1 h2
  rw [← hfy] at h3 h4
  have hxy : ((B : ℚ) - v) / L - ((A : ℚ) - v) / L = ((B : ℚ) - A) / L := by ring
  have hnn : (0 : ℚ) ≤ ((B : ℚ) - A) / L := div_nonneg (sub_nonneg.mpr hABq) hLq.le
  have hcq : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) = max ((fx : ℚ) - (fy : ℚ)) 0 := by
    exact_mod_cast h
  have hub : ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) ≤ ((B : ℚ) - A) / L + 1 := by
    rw [hcq]; exact max_le (by linarith) (by linarith)
  have hlb : ((B : ℚ) - A) / L - 1 ≤ ((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) := by
    rw [hcq]; exact le_trans (by linarith) (le_max_left _ _)
  have hub' : (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) ≤
      ((((B : ℚ) - A) / L + 1 : ℚ) : ℝ) := by exact_mod_cast hub
  have hlb' : ((((B : ℚ) - A) / L - 1 : ℚ) : ℝ) ≤
      (((#{x ∈ Ioc A B | x ≡ v [MOD L]} : ℕ) : ℚ) : ℝ) := by exact_mod_cast hlb
  push_cast at hub' hlb'
  rw [abs_le]
  constructor <;> linarith

/-- `gcd(d₁,d₂)·[gcd(d₁,d₂) ∣ a] / (d₁ d₂)`: the density of `{m : d₁ ∣ m, m ≡ a mod d₂}`. -/
noncomputable def gterm (d1 d2 a : ℕ) : ℝ :=
  (if Nat.gcd d1 d2 ∣ a then (Nat.gcd d1 d2 : ℝ) else 0) / ((d1 : ℝ) * d2)

lemma gterm_nonneg (d1 d2 a : ℕ) : 0 ≤ gterm d1 d2 a := by
  unfold gterm
  split_ifs <;> positivity

lemma gterm_le_one (d1 d2 a : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) : gterm d1 d2 a ≤ 1 := by
  unfold gterm
  have hpos : (0 : ℝ) < (d1 : ℝ) * d2 := by positivity
  rw [div_le_one hpos]
  split_ifs
  · have : Nat.gcd d1 d2 ≤ d1 * d2 :=
      (Nat.gcd_le_left d2 h1).trans (Nat.le_mul_of_pos_right d1 h2)
    exact_mod_cast this
  · exact hpos.le

lemma gterm_congr (d1 d2 a b : ℕ) (h : Nat.gcd d1 d2 ∣ a ↔ Nat.gcd d1 d2 ∣ b) :
    gterm d1 d2 a = gterm d1 d2 b := by
  unfold gterm
  by_cases hg : Nat.gcd d1 d2 ∣ a
  · rw [if_pos hg, if_pos (h.mp hg)]
  · rw [if_neg hg, if_neg (fun hb => hg (h.mpr hb))]

/-- Integers in `(A, B]` divisible by `d₁` and congruent to `a` modulo `d₂`. -/
lemma card_pair_bound (A B d1 d2 a : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) (hAB : A ≤ B) :
    |((#{x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]} : ℕ) : ℝ)
      - ((B : ℝ) - A) * gterm d1 d2 a| ≤ 1 := by
  unfold gterm
  by_cases hg : Nat.gcd d1 d2 ∣ a
  · have h0a : 0 ≡ a [MOD Nat.gcd d1 d2] := (Nat.modEq_zero_iff_dvd.mpr hg).symm
    obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder' h0a
    have hset : {x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]}
        = {x ∈ Ioc A B | x ≡ k [MOD Nat.lcm d1 d2]} := by
      refine Finset.filter_congr fun x _ => ?_
      constructor
      · rintro ⟨hx1, hx2⟩
        exact Nat.mod_lcm (hx1.trans hk1.symm) (hx2.trans hk2.symm)
      · intro hx
        exact ⟨(hx.of_dvd (Nat.dvd_lcm_left d1 d2)).trans hk1,
          (hx.of_dvd (Nat.dvd_lcm_right d1 d2)).trans hk2⟩
    rw [hset, if_pos hg]
    have hL : 0 < Nat.lcm d1 d2 := Nat.lcm_pos h1 h2
    have hmain := card_modEq_Ioc_sub_abs_le A B (Nat.lcm d1 d2) k hL hAB
    have hgl : ((Nat.gcd d1 d2 : ℕ) : ℝ) * ((Nat.lcm d1 d2 : ℕ) : ℝ) = (d1 : ℝ) * d2 := by
      exact_mod_cast Nat.gcd_mul_lcm d1 d2
    have hLne : ((Nat.lcm d1 d2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hgne : ((Nat.gcd d1 d2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left d2 h1).ne'
    have heq : ((B : ℝ) - A) * (((Nat.gcd d1 d2 : ℕ) : ℝ) / ((d1 : ℝ) * d2))
        = ((B : ℝ) - A) / ((Nat.lcm d1 d2 : ℕ) : ℝ) := by
      rw [← hgl, div_mul_eq_div_div, div_self hgne, mul_one_div]
    rw [heq]
    exact hmain
  · have hset : {x ∈ Ioc A B | x ≡ 0 [MOD d1] ∧ x ≡ a [MOD d2]} = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun x _ hx => hg ?_
      have e1 : x ≡ 0 [MOD Nat.gcd d1 d2] := hx.1.of_dvd (Nat.gcd_dvd_left d1 d2)
      have e2 : x ≡ a [MOD Nat.gcd d1 d2] := hx.2.of_dvd (Nat.gcd_dvd_right d1 d2)
      exact Nat.modEq_zero_iff_dvd.mp (e2.symm.trans e1)
    rw [hset, if_neg hg]
    simp

/-! ## The three counts -/

/-- Goldbach-type count: `m ∈ [1, n-1]`, `d₁ ∣ m`, `d₂ ∣ n - m`. -/
lemma sum_count_bound (N n d1 d2 : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ)
      - (n : ℝ) * gterm d1 d2 n| ≤ 2 := by
  have hset : ((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
        (fun m => d1 ∣ m ∧ d2 ∣ n - m)
      = {x ∈ Ioc 0 (n - 1) | x ≡ 0 [MOD d1] ∧ x ≡ n [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hm1, _⟩, hmn, _⟩, hd1, hd2⟩
      exact ⟨⟨by omega, by omega⟩, Nat.modEq_zero_iff_dvd.mpr hd1,
        (Nat.modEq_iff_dvd' hmn.le).mpr hd2⟩
    · rintro ⟨⟨hm0, hmn⟩, hd1, hd2⟩
      have hmn' : m ≤ n := by omega
      exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Nat.modEq_zero_iff_dvd.mp hd1,
        (Nat.modEq_iff_dvd' hmn').mp hd2⟩
  rw [hset]
  have hb := card_pair_bound 0 (n - 1) d1 d2 n h1 h2 (Nat.zero_le _)
  have hG0 := gterm_nonneg d1 d2 n
  have hG1 := gterm_le_one d1 d2 n h1 h2
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hcast, Nat.cast_zero, sub_zero] at hb
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith [hb.1, hb.2]

/-- Shifted pair count: `m ∈ [1, N-h]`, `d₁ ∣ m`, `d₂ ∣ m + h`. -/
lemma diff_count_bound (N h d1 d2 : ℕ) (hhN : h ≤ N) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#((Icc 1 (N - h)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)) : ℕ) : ℝ)
      - ((N : ℝ) - h) * gterm d1 d2 h| ≤ 1 := by
  have hle : h ≤ d2 * h := Nat.le_mul_of_pos_left h h2
  have hset : (Icc 1 (N - h)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)
      = {x ∈ Ioc 0 (N - h) | x ≡ 0 [MOD d1] ∧ x ≡ d2 * h - h [MOD d2]} := by
    ext m
    have key : d2 ∣ m + h ↔ m ≡ d2 * h - h [MOD d2] := by
      have hz : d2 * h ≡ 0 [MOD d2] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d2 h)
      constructor
      · intro hd
        have e1 : m + h ≡ (d2 * h - h) + h [MOD d2] := by
          rw [Nat.sub_add_cancel hle]
          exact (Nat.modEq_zero_iff_dvd.mpr hd).trans hz.symm
        exact Nat.ModEq.add_right_cancel' h e1
      · intro hm
        have e1 : m + h ≡ (d2 * h - h) + h [MOD d2] := Nat.ModEq.add_right h hm
        rw [Nat.sub_add_cancel hle] at e1
        exact Nat.modEq_zero_iff_dvd.mp (e1.trans hz)
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hd1, hd2⟩
      exact ⟨⟨by omega, hmN⟩, Nat.modEq_zero_iff_dvd.mpr hd1, key.mp hd2⟩
    · rintro ⟨⟨hm0, hmN⟩, hd1, hd2⟩
      exact ⟨⟨by omega, hmN⟩, Nat.modEq_zero_iff_dvd.mp hd1, key.mpr hd2⟩
  rw [hset]
  have hb := card_pair_bound 0 (N - h) d1 d2 (d2 * h - h) h1 h2 (Nat.zero_le _)
  have hiff : Nat.gcd d1 d2 ∣ d2 * h - h ↔ Nat.gcd d1 d2 ∣ h :=
    Nat.dvd_sub_iff_right hle (Dvd.dvd.mul_right (Nat.gcd_dvd_right d1 d2) h)
  have hcast : ((N - h : ℕ) : ℝ) = (N : ℝ) - h := Nat.cast_sub hhN
  rw [hcast, Nat.cast_zero, sub_zero, gterm_congr d1 d2 _ _ hiff] at hb
  exact hb

/-- Mean-square count: `m ∈ [1, N]`, `d₁ ∣ m`, `d₂ ∣ m`. -/
lemma l2_count_bound (N d1 d2 : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ)
      - (N : ℝ) * gterm d1 d2 0| ≤ 1 := by
  have hset : (Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)
      = {x ∈ Ioc 0 N | x ≡ 0 [MOD d1] ∧ x ≡ 0 [MOD d2]} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
    · rintro ⟨⟨hm0, hmN⟩, hd⟩
      exact ⟨⟨by omega, hmN⟩, hd⟩
  rw [hset]
  have hb := card_pair_bound 0 N d1 d2 0 h1 h2 (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hb
  exact hb

/-! ## Expansion of correlations -/

/-- A correlation of two divisor sums is a weighted count. -/
lemma pair_expand (F D : Finset ℕ) (u v : ℕ → ℕ) (w : ℕ → ℝ) :
    ∑ m ∈ F, (∑ d ∈ D.filter (fun d => d ∣ u m), w d) * (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
      = ∑ d1 ∈ D, ∑ d2 ∈ D,
          w d1 * w d2 * ((#(F.filter (fun m => d1 ∣ u m ∧ d2 ∣ v m)) : ℕ) : ℝ) := by
  have h1 : ∀ m ∈ F,
      (∑ d ∈ D.filter (fun d => d ∣ u m), w d) * (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
        = ∑ d1 ∈ D, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) := by
    intro m _
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
    by_cases hd1 : d1 ∣ u m
    · by_cases hd2 : d2 ∣ v m
      · rw [if_pos hd1, if_pos hd2, if_pos ⟨hd1, hd2⟩]
      · rw [if_neg hd2, if_neg (fun hc : d1 ∣ u m ∧ d2 ∣ v m => hd2 hc.2), mul_zero]
    · rw [if_neg hd1, if_neg (fun hc : d1 ∣ u m ∧ d2 ∣ v m => hd1 hc.1), zero_mul]
  calc ∑ m ∈ F, (∑ d ∈ D.filter (fun d => d ∣ u m), w d) *
          (∑ d ∈ D.filter (fun d => d ∣ v m), w d)
      = ∑ m ∈ F, ∑ d1 ∈ D, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ d1 ∈ D, ∑ m ∈ F, ∑ d2 ∈ D, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_comm
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ m ∈ F, (if d1 ∣ u m ∧ d2 ∣ v m then w d1 * w d2 else 0) :=
        Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
          w d1 * w d2 * ((#(F.filter (fun m => d1 ∣ u m ∧ d2 ∣ v m)) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Error term of a quadratic form whose coefficients are known up to `K`. -/
lemma quad_error (D : Finset ℕ) (w : ℕ → ℝ) (c M : ℕ → ℕ → ℝ) (T K : ℝ)
    (hK : ∀ d1 ∈ D, ∀ d2 ∈ D, |c d1 d2 - T * M d1 d2| ≤ K) :
    |∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * c d1 d2
        - T * ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * M d1 d2|
      ≤ K * (∑ d ∈ D, |w d|) ^ 2 := by
  have h1 : ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * c d1 d2
        - T * ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * M d1 d2
      = ∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d1 _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d2 _ => ?_
    ring
  rw [h1]
  calc |∑ d1 ∈ D, ∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2)|
      ≤ ∑ d1 ∈ D, |∑ d2 ∈ D, w d1 * w d2 * (c d1 d2 - T * M d1 d2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, |w d1 * w d2 * (c d1 d2 - T * M d1 d2)| :=
        Finset.sum_le_sum fun d1 _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, K * (|w d1| * |w d2|) := by
        refine Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => ?_
        rw [abs_mul, abs_mul, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK d1 hd1 d2 hd2)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = K * (∑ d ∈ D, |w d|) ^ 2 := by
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d1 _ => ?_
        rw [Finset.mul_sum]

lemma sum_abs_weight_le (Q0 : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    ∑ d ∈ Icc 1 Q0, |modelWeight Q0 d| ≤ (Q0 : ℝ) * Wm := by
  calc ∑ d ∈ Icc 1 Q0, |modelWeight Q0 d| ≤ ∑ _d ∈ Icc 1 Q0, Wm :=
        Finset.sum_le_sum fun d _ => hW d
    _ = (Q0 : ℝ) * Wm := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]

lemma sq_sum_abs_weight_le (Q0 : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    (∑ d ∈ Icc 1 Q0, |modelWeight Q0 d|) ^ 2 ≤ ((Q0 : ℝ) * Wm) ^ 2 :=
  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_weight_le Q0 Wm hW) 2

/-! ## The three correlations of the model -/

/-- The truncated singular series as a quadratic form in the weights:
`∑_{d₁,d₂ ≤ Q0} w_{d₁} w_{d₂} · gcd(d₁,d₂)[gcd(d₁,d₂) ∣ a] / (d₁d₂)`. -/
noncomputable def sing (Q0 a : ℕ) : ℝ :=
  ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 * gterm d1 d2 a

lemma addCount_model_re (Q0 N n : ℕ) :
    (addCount (model Q0) (model Q0) N n).re =
      ∑ m ∈ (Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N), modelR Q0 m * modelR Q0 (n - m) := by
  unfold addCount model
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma subCount_model_re (Q0 N h : ℕ) :
    (subCount (model Q0) (model Q0) N h).re =
      ∑ m ∈ Icc 1 (N - h), modelR Q0 m * modelR Q0 (m + h) := by
  unfold subCount model
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma model_norm_sq (Q0 m : ℕ) : ‖model Q0 m‖ ^ 2 = modelR Q0 m * modelR Q0 m := by
  unfold model
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]

/-- The model's Goldbach count is `n · sing Q0 n + O((Q0 Wm)²)`. -/
theorem addCount_model_approx (Q0 N n : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model Q0) (model Q0) N n).re - (n : ℝ) * sing Q0 n|
      ≤ 2 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : (addCount (model Q0) (model Q0) N n).re =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ) := by
    rw [addCount_model_re]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => n - m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#(((Icc 1 N).filter (fun m => m < n ∧ n - m ≤ N)).filter
          (fun m => d1 ∣ m ∧ d2 ∣ n - m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 n) (n : ℝ) 2 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact sum_count_bound N n d1 d2 hn1 hnN (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

/-- The model's shifted pair count is `(N - h) · sing Q0 h + O((Q0 Wm)²)`. -/
theorem subCount_model_approx (Q0 N h : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm)
    (hhN : h ≤ N) :
    |(subCount (model Q0) (model Q0) N h).re - ((N : ℝ) - h) * sing Q0 h|
      ≤ 1 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : (subCount (model Q0) (model Q0) N h).re =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#((Icc 1 (N - h)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)) : ℕ) : ℝ) := by
    rw [subCount_model_re]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => m + h) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#((Icc 1 (N - h)).filter (fun m => d1 ∣ m ∧ d2 ∣ m + h)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 h) ((N : ℝ) - h) 1 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact diff_count_bound N h d1 d2 hhN (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

/-- The model's mean square is `N · sing Q0 0 + O((Q0 Wm)²)`. -/
theorem model_l2_approx (Q0 N : ℕ) (Wm : ℝ) (hW : ∀ d, |modelWeight Q0 d| ≤ Wm) :
    |∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 - (N : ℝ) * sing Q0 0| ≤ 1 * ((Q0 : ℝ) * Wm) ^ 2 := by
  have hexp : ∑ m ∈ Icc 1 N, ‖model Q0 m‖ ^ 2 =
      ∑ d1 ∈ Icc 1 Q0, ∑ d2 ∈ Icc 1 Q0, modelWeight Q0 d1 * modelWeight Q0 d2 *
        ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl fun m _ => model_norm_sq Q0 m]
    exact pair_expand _ (Icc 1 Q0) (fun m => m) (fun m => m) (modelWeight Q0)
  rw [hexp]
  unfold sing
  refine (quad_error (Icc 1 Q0) (modelWeight Q0)
    (fun d1 d2 => ((#((Icc 1 N).filter (fun m => d1 ∣ m ∧ d2 ∣ m)) : ℕ) : ℝ))
    (fun d1 d2 => gterm d1 d2 0) (N : ℝ) 1 ?_).trans ?_
  · intro d1 hd1 d2 hd2
    exact l2_count_bound N d1 d2 (Finset.mem_Icc.mp hd1).1 (Finset.mem_Icc.mp hd2).1
  · exact mul_le_mul_of_nonneg_left (sq_sum_abs_weight_le Q0 Wm hW) (by norm_num)

end Goldbach.ModelCount
