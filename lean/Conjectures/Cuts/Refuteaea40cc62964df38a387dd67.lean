import Mathlib

open scoped BigOperators
open Classical

namespace Refute4aecd5

def cardR (ℓ n : ℕ) : ℕ := ([0, ℓ - 2, n % ℓ, (n + 2) % ℓ].toFinset).card

noncomputable def series (P n : ℕ) : ℝ :=
  (27 / 2 : ℝ) * ∏ ℓ ∈ (Finset.Ico 5 P).filter Nat.Prime,
    (1 - ((cardR ℓ n : ℕ) : ℝ) / (ℓ : ℝ)) / (1 - 1 / (ℓ : ℝ)) ^ 4

abbrev ch (p : ℕ) : Prop := Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2

def band (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun p => 2 * X ≤ p ^ 2 ∧ p ^ 3 ≤ X ^ 2)

noncomputable def count (X n : ℕ) : ℕ := ((band X).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card

def targets (X : ℕ) : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n => n % 6 = 4)

noncomputable def scale (X : ℕ) : ℝ :=
  (1 + ((band X).card : ℝ)) / ((X : ℝ) + 1) ^ (1 / 32 : ℝ)

noncomputable def moment (X : ℕ) : ℝ :=
  ∑ n ∈ targets X, (series (Nat.log 2 (X + 2)) n - (count X n : ℝ) / scale X) ^ 2

def Claim : Prop :=
  ∃ (δ C : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    moment X ≤ C * (X : ℝ) ^ (1 - δ)

noncomputable def fν (ν ℓ : ℝ) : ℝ := (1 - ν / ℓ) / (1 - 1 / ℓ) ^ 4

def X1 (ℓ : ℕ) : ℕ := 2 ^ (ℓ + 1) - 3

def X2 (ℓ : ℕ) : ℕ := 2 ^ (ℓ + 1) - 2

end Refute4aecd5

namespace Refute4aecd5

lemma log_X1 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Nat.log 2 (X1 ℓ + 2) = ℓ := by
  have hℓ0 : ℓ ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hℓ)
  have hge : 2 ≤ 2 ^ ℓ := by
    have h : 1 < 2 ^ ℓ := Nat.one_lt_two_pow_iff.mpr hℓ0
    omega
  have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
  have h1 : 2 ^ ℓ ≤ X1 ℓ + 2 := by
    unfold X1
    rw [hp]
    omega
  have h2 : X1 ℓ + 2 < 2 ^ (ℓ + 1) := by
    unfold X1
    rw [hp]
    omega
  exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2

lemma log_X2 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Nat.log 2 (X2 ℓ + 2) = ℓ + 1 := by
  have hℓ0 : ℓ ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hℓ)
  have hge : 2 ≤ 2 ^ ℓ := by
    have h : 1 < 2 ^ ℓ := Nat.one_lt_two_pow_iff.mpr hℓ0
    omega
  have hp : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := Nat.pow_succ 2 ℓ
  have h : X2 ℓ + 2 = 2 ^ (ℓ + 1) := by
    unfold X2
    rw [hp]
    omega
  rw [h]
  exact Nat.log_pow (by omega) (ℓ + 1)

lemma cardR_bounds {ℓ n : ℕ} (hℓ : 3 ≤ ℓ) : 2 ≤ cardR ℓ n ∧ cardR ℓ n ≤ 4 := by
  unfold cardR
  constructor
  · have hsub : ({0, ℓ - 2} : Finset ℕ) ⊆
        ([0, ℓ - 2, n % ℓ, (n + 2) % ℓ] : List ℕ).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    have hle := Finset.card_le_card hsub
    have hcard : ({0, ℓ - 2} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair_eq_two_iff]
      omega
    rw [hcard] at hle
    exact hle
  · calc ([0, ℓ - 2, n % ℓ, (n + 2) % ℓ] : List ℕ).toFinset.card
        ≤ ([0, ℓ - 2, n % ℓ, (n + 2) % ℓ] : List ℕ).length := List.toFinset_card_le _
      _ = 4 := by simp

namespace Floor

private noncomputable def weight (t : ℝ) := ((t - 4) * t ^ 3) / (t - 1) ^ 4

private noncomputable def boundary (t : ℝ) := (t - 1)^3 / ((t - 2) * (t - 3) * (t - 4))

private lemma weight_nonneg {t : ℝ} (h : 5 ≤ t) : 0 ≤ weight t := by
  unfold weight
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)

private lemma weight_le_one {t : ℝ} (h : 5 ≤ t) : weight t ≤ 1 := by
  have h1 : 0 < t - 1 := by linarith
  apply (div_le_one (pow_pos h1 4)).2
  nlinarith [sq_nonneg (t - 1), mul_nonneg (show 0 ≤ t - 5 by linarith) (show 0 ≤ t by linarith)]

private lemma boundary_ge_one {t : ℝ} (h : 5 ≤ t) : 1 ≤ boundary t := by
  have h2 : 0 < t - 2 := by linarith
  have h3 : 0 < t - 3 := by linarith
  have h4 : 0 < t - 4 := by linarith
  apply (one_le_div (mul_pos (mul_pos h2 h3) h4)).2
  calc
    (t - 2) * (t - 3) * (t - 4) ≤ (t - 1) * (t - 1) * (t - 1) := by gcongr <;> nlinarith [sq_nonneg (t-1)]
    _ = (t - 1)^3 := by ring

private lemma boundary_step {t : ℝ} (h : 5 ≤ t) :
    boundary (t + 1) = boundary t * weight t := by
  have h1 : t - 1 ≠ 0 := by linarith
  have h2 : t - 2 ≠ 0 := by linarith
  have h3 : t - 3 ≠ 0 := by linarith
  have h4 : t - 4 ≠ 0 := by linarith
  unfold boundary weight
  rw [show t + 1 - 1 = t by ring, show t + 1 - 2 = t - 1 by ring,
      show t + 1 - 3 = t - 2 by ring, show t + 1 - 4 = t - 3 by ring]
  field_simp

private lemma product_lower (f : ℕ → ℝ) (hf : ∀ k : ℕ, 5 ≤ k → weight k ≤ f k)
    (P : ℕ) (hP : 5 ≤ P) :
    (3/32 : ℝ) * boundary P ≤ ∏ k ∈ Finset.Ico 5 P, f k := by
  induction P, hP using Nat.le_induction with
  | base => norm_num [boundary]
  | succ k hk ih =>
    have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Finset.prod_Ico_succ_top hk]
    push_cast
    rw [boundary_step hk', ← mul_assoc]
    exact mul_le_mul ih (hf k hk) (weight_nonneg hk')
      (by
        apply Finset.prod_nonneg
        intro j hj
        have hj5 := (Finset.mem_Ico.mp hj).1
        exact (weight_nonneg (by exact_mod_cast hj5)).trans (hf j hj5))

private lemma card_four (a b c d : ℕ) : ({a,b,c,d} : Finset ℕ).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b,c,d} : Finset ℕ)
  have h2 := Finset.card_insert_le b ({c,d} : Finset ℕ)
  have h3 := Finset.card_insert_le c ({d} : Finset ℕ)
  simp only [Finset.card_singleton] at h3
  omega

theorem singular_floor' (P n : ℕ) :
    (81/64 : ℝ) ≤ (27/2 : ℝ) * ∏ k ∈ (Finset.Ico 5 P).filter Nat.Prime,
      (1 - (({0, k-2, n % k, (n+2) % k} : Finset ℕ).card : ℝ)/(k : ℝ)) /
        (1 - 1/(k : ℝ))^4 := by
  classical
  by_cases hP : 5 ≤ P
  · rw [Finset.prod_filter]
    apply le_trans (b := (27/2 : ℝ) * ((3/32) * boundary P))
    · have h := boundary_ge_one (t := (P : ℝ)) (by exact_mod_cast hP)
      linarith
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply product_lower _ _ _ hP
      intro k hk
      have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
      split_ifs
      · have hk0 : (0 : ℝ) < k := by linarith
        have h1 : (0 : ℝ) < 1 - 1/(k:ℝ) := by
          have := (div_lt_one hk0).2 (show (1 : ℝ) < k by linarith)
          linarith
        have hc : (({0,k-2,n % k,(n+2) % k} : Finset ℕ).card : ℝ) ≤ 4 := by
          exact_mod_cast card_four 0 (k-2) (n % k) ((n+2) % k)
        calc weight k = (1 - 4/(k:ℝ)) / (1 - 1/(k:ℝ)) ^ 4 := by
               unfold weight
               have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
               field_simp [ne_of_gt hk0, ne_of_gt h1]
             _ ≤ _ := by
               apply div_le_div_of_nonneg_right _ (by positivity)
               exact sub_le_sub_left (div_le_div_of_nonneg_right hc hk0.le) _
      · exact weight_le_one hk'
  · rw [Finset.Ico_eq_empty_of_le (by omega : P ≤ 5)]
    norm_num

end Floor

lemma series_floor (P n : ℕ) : (81 / 64 : ℝ) ≤ series P n := by
  have h := Floor.singular_floor' P n
  simpa [series, cardR, List.toFinset_cons, List.toFinset_nil] using h

private lemma fν_eq {ν ℓ : ℝ} (hℓ0 : ℓ ≠ 0) (hℓ1 : ℓ - 1 ≠ 0) :
    fν ν ℓ = (ℓ - ν) * ℓ ^ 3 / (ℓ - 1) ^ 4 := by
  unfold fν
  have h1 : 1 - 1 / ℓ = (ℓ - 1) / ℓ := by field_simp
  have h2 : 1 - ν / ℓ = (ℓ - ν) / ℓ := by field_simp
  rw [h1, h2, div_pow, div_div]
  field_simp

private lemma fν_le_four {ℓ : ℝ} (hℓ : 7 ≤ ℓ) : fν 4 ℓ ≤ 1 - 1 / ℓ ^ 2 := by
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (0 : ℝ) < ℓ - 1 := by linarith
  have hfac : fν 4 ℓ = (ℓ - 4) * ℓ ^ 3 / (ℓ - 1) ^ 4 :=
    fν_eq (ν := 4) (ℓ := ℓ) (by linarith) (by linarith)
  have hR : 1 - 1 / ℓ ^ 2 = (ℓ ^ 2 - 1) / ℓ ^ 2 := by field_simp
  rw [hfac, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : (ℓ ^ 2 - 1) * (ℓ - 1) ^ 4 - (ℓ - 4) * ℓ ^ 3 * ℓ ^ 2 =
      5 * ℓ ^ 2 * (ℓ ^ 2 - 1) + (4 * ℓ - 1) := by ring
  have ha : 0 ≤ ℓ ^ 2 - 1 := by nlinarith
  have hb : 0 ≤ 4 * ℓ - 1 := by linarith
  have hc : 0 ≤ 5 * ℓ ^ 2 * (ℓ ^ 2 - 1) := by positivity
  linarith

private lemma fν_ge_three {ℓ : ℝ} (hℓ : 7 ≤ ℓ) : 1 + 1 / ℓ ^ 2 ≤ fν 3 ℓ := by
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (0 : ℝ) < ℓ - 1 := by linarith
  have hfac : fν 3 ℓ = (ℓ - 3) * ℓ ^ 3 / (ℓ - 1) ^ 4 :=
    fν_eq (ν := 3) (ℓ := ℓ) (by linarith) (by linarith)
  have hR : 1 + 1 / ℓ ^ 2 = (ℓ ^ 2 + 1) / ℓ ^ 2 := by field_simp
  rw [hfac, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have hid : (ℓ - 3) * ℓ ^ 3 * ℓ ^ 2 - (ℓ ^ 2 + 1) * (ℓ - 1) ^ 4 =
      ℓ ^ 4 * (ℓ - 7) + (ℓ ^ 2 * (8 * ℓ - 7) + (4 * ℓ - 1)) := by ring
  have ha : 0 ≤ ℓ ^ 4 * (ℓ - 7) := mul_nonneg (by positivity) (by linarith)
  have hb : 0 ≤ ℓ ^ 2 * (8 * ℓ - 7) := mul_nonneg (by positivity) (by linarith)
  have hc : 0 ≤ 4 * ℓ - 1 := by linarith
  linarith

private lemma fν_two_ge_three {ℓ : ℝ} (hℓ : 7 ≤ ℓ) : fν 3 ℓ ≤ fν 2 ℓ := by
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hℓ1 : (0 : ℝ) < ℓ - 1 := by linarith
  rw [fν_eq (ν := 3) (ℓ := ℓ) (by linarith) (by linarith),
    fν_eq (ν := 2) (ℓ := ℓ) (by linarith) (by linarith)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : ℓ - 3 ≤ ℓ - 2) (by positivity)) (by positivity)

lemma abs_fν_sub_one {ℓ ν : ℕ} (hℓ : 7 ≤ ℓ) (hν2 : 2 ≤ ν) (hν4 : ν ≤ 4) :
    1 / (ℓ : ℝ) ^ 2 ≤ |fν (ν : ℝ) (ℓ : ℝ) - 1| := by
  have hℓ' : (7 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hν : ν = 2 ∨ ν = 3 ∨ ν = 4 := by omega
  rcases hν with rfl | rfl | rfl <;> push_cast
  · have h1 : 1 + 1 / (ℓ : ℝ) ^ 2 ≤ fν 3 (ℓ : ℝ) := fν_ge_three hℓ'
    have h2 : fν 3 (ℓ : ℝ) ≤ fν 2 (ℓ : ℝ) := fν_two_ge_three hℓ'
    have h3 : 1 / (ℓ : ℝ) ^ 2 ≤ fν 2 (ℓ : ℝ) - 1 := by linarith
    exact h3.trans (le_abs_self _)
  · have h1 : 1 + 1 / (ℓ : ℝ) ^ 2 ≤ fν 3 (ℓ : ℝ) := fν_ge_three hℓ'
    have h3 : 1 / (ℓ : ℝ) ^ 2 ≤ fν 3 (ℓ : ℝ) - 1 := by linarith
    exact h3.trans (le_abs_self _)
  · have h1 : fν 4 (ℓ : ℝ) ≤ 1 - 1 / (ℓ : ℝ) ^ 2 := fν_le_four hℓ'
    have h3 : 1 / (ℓ : ℝ) ^ 2 ≤ -(fν 4 (ℓ : ℝ) - 1) := by linarith
    exact h3.trans (neg_le_abs _)

private lemma series_succ_not_prime {ℓ n : ℕ} (hℓ : 5 ≤ ℓ) (hp : ¬ Nat.Prime ℓ) :
    series (ℓ + 1) n = series ℓ n := by
  have hIco : (Finset.Ico 5 (ℓ + 1)).filter Nat.Prime = (Finset.Ico 5 ℓ).filter Nat.Prime := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hk⟩
      refine ⟨⟨h1, ?_⟩, hk⟩
      by_contra hlt
      have hkl : k = ℓ := by omega
      subst hkl
      exact hp hk
    · rintro ⟨⟨h1, h2⟩, hk⟩
      exact ⟨⟨h1, by omega⟩, hk⟩
  unfold series
  rw [hIco]

lemma series_succ_prime {ℓ n : ℕ} (hℓ : 5 ≤ ℓ) (hp : Nat.Prime ℓ) :
    series (ℓ + 1) n = series ℓ n * fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ) := by
  have hIco : (Finset.Ico 5 (ℓ + 1)).filter Nat.Prime =
      insert ℓ ((Finset.Ico 5 ℓ).filter Nat.Prime) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hk⟩
      by_cases hkl : k = ℓ
      · exact Or.inl hkl
      · exact Or.inr ⟨⟨h1, by omega⟩, hk⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hk⟩)
      · exact ⟨⟨by omega, by omega⟩, hp⟩
      · exact ⟨⟨h1, by omega⟩, hk⟩
  have hmem : ℓ ∉ (Finset.Ico 5 ℓ).filter Nat.Prime := by
    simp [Finset.mem_Ico]
  have hfac : (1 - ((cardR ℓ n : ℕ) : ℝ) / (ℓ : ℝ)) / (1 - 1 / (ℓ : ℝ)) ^ 4 =
      fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ) := rfl
  unfold series
  rw [hIco, Finset.prod_insert hmem, hfac]
  ring

lemma series_succ_general {ℓ n : ℕ} (hℓ : 5 ≤ ℓ) :
    series (ℓ + 1) n =
      if Nat.Prime ℓ then series ℓ n * fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ) else series ℓ n := by
  split_ifs with hp
  · exact series_succ_prime hℓ hp
  · exact series_succ_not_prime hℓ hp

lemma abs_series_jump_prime {ℓ n : ℕ} (hℓ : 7 ≤ ℓ) (hp : Nat.Prime ℓ) :
    81 / (64 * (ℓ : ℝ) ^ 2) ≤ |series (ℓ + 1) n - series ℓ n| := by
  have hs := series_succ_prime (ℓ := ℓ) (n := n) (by omega) hp
  have hfloor : (81 / 64 : ℝ) ≤ series ℓ n := series_floor ℓ n
  have hnn : 0 ≤ series ℓ n := by linarith
  have hb := cardR_bounds (ℓ := ℓ) (n := n) (by omega)
  have habs := abs_fν_sub_one (ℓ := ℓ) (ν := cardR ℓ n) hℓ hb.1 hb.2
  have hjump : series (ℓ + 1) n - series ℓ n =
      series ℓ n * (fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ) - 1) := by
    rw [hs]
    ring
  rw [hjump, abs_mul, abs_of_nonneg hnn]
  calc 81 / (64 * (ℓ : ℝ) ^ 2) = (81 / 64 : ℝ) * (1 / (ℓ : ℝ) ^ 2) := by ring
    _ ≤ series ℓ n * |fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ) - 1| :=
        mul_le_mul hfloor habs (by positivity) hnn

private lemma fν_six_ne_one (ν : ℕ) (h2 : 2 ≤ ν) (h4 : ν ≤ 4) :
    fν (ν : ℝ) ((6 : ℕ) : ℝ) ≠ 1 := by
  have hν : ν = 2 ∨ ν = 3 ∨ ν = 4 := by omega
  rcases hν with rfl | rfl | rfl <;> norm_num [fν]

private lemma not_series_succ : ¬ (∀ ℓ n : ℕ, 5 ≤ ℓ →
    series (ℓ + 1) n = series ℓ n * fν ((cardR ℓ n : ℕ) : ℝ) (ℓ : ℝ)) := by
  intro h
  have h6 : ¬ Nat.Prime 6 := by decide
  have h1 := h 6 0 (by omega)
  rw [series_succ_not_prime (ℓ := 6) (n := 0) (by omega) h6] at h1
  have hpos : 0 < series 6 0 := by
    have := series_floor 6 0
    linarith
  have hν : fν ((cardR 6 0 : ℕ) : ℝ) ((6 : ℕ) : ℝ) = 1 := by
    have h2 : series 6 0 * 1 = series 6 0 * fν ((cardR 6 0 : ℕ) : ℝ) ((6 : ℕ) : ℝ) := by
      linarith [h1]
    exact (mul_left_cancel₀ (ne_of_gt hpos) h2).symm
  have hb := cardR_bounds (ℓ := 6) (n := 0) (by omega)
  exact fν_six_ne_one (cardR 6 0) hb.1 hb.2 hν

private lemma not_abs_series_jump : ¬ (∀ ℓ n : ℕ, 7 ≤ ℓ →
    81 / (64 * (ℓ : ℝ) ^ 2) ≤ |series (ℓ + 1) n - series ℓ n|) := by
  intro h
  have h8 : ¬ Nat.Prime 8 := by decide
  have h1 := h 8 0 (by omega)
  rw [series_succ_not_prime (ℓ := 8) (n := 0) (by omega) h8, sub_self, abs_zero] at h1
  norm_num at h1

lemma targets_card_lower {X : ℕ} (hX : 14 ≤ X) :
    (X : ℝ) / 12 ≤ ((targets X).card : ℝ) := by
  classical
  set a := (X + 2) / 6
  set b := (2 * X) / 6 - 1
  have hb : a ≤ b := by
    show (X + 2) / 6 ≤ 2 * X / 6 - 1
    omega
  have hsub : ((Finset.Icc a b).image (fun k => 6 * k + 4)) ⊆ targets X := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    have hk1 : (X + 2) / 6 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ 2 * X / 6 - 1 := (Finset.mem_Icc.mp hk).2
    have h1 : X ≤ 6 * k + 4 := by omega
    have h2 : 6 * k + 4 ≤ 2 * X := by omega
    have h3 : (6 * k + 4) % 6 = 4 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3⟩
  have hinj : Function.Injective (fun k : ℕ => 6 * k + 4) := by
    intro k k' h
    have h' : 6 * k + 4 = 6 * k' + 4 := h
    omega
  have hcard : ((Finset.Icc a b).image (fun k => 6 * k + 4)).card = b - a + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    omega
  have hle : b - a + 1 ≤ (targets X).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hcast : ((b - a + 1 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
  have ha : (a : ℝ) ≤ ((X + 2 : ℕ) : ℝ) / 6 := by
    have hd : (X + 2) / 6 * 6 ≤ X + 2 := Nat.div_mul_le_self _ _
    have h6 : (0 : ℝ) < 6 := by norm_num
    have hd' : (6 : ℝ) * ((X + 2) / 6 : ℕ) ≤ ((X + 2 : ℕ) : ℝ) := by
      have : (6 : ℕ) * ((X + 2) / 6) ≤ X + 2 := by simpa [mul_comm] using hd
      exact_mod_cast this
    rw [le_div_iff₀ h6]
    linarith
  have hb' : (2 * (X : ℝ) - 11) / 6 ≤ (b : ℝ) := by
    have hq : (2 * X) / 6 * 6 ≥ 2 * X - 5 := by omega
    have h6 : (0 : ℝ) < 6 := by norm_num
    have hq' : (6 : ℝ) * ((2 * X) / 6 : ℕ) ≥ ((2 * X - 5 : ℕ) : ℝ) := by
      have : (6 : ℕ) * ((2 * X) / 6) ≥ 2 * X - 5 := by simpa [mul_comm] using hq
      exact_mod_cast this
    have hcast2 : ((2 * X - 5 : ℕ) : ℝ) = 2 * (X : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hbb : (b : ℝ) = (((2 * X) / 6 : ℕ) : ℝ) - 1 := by
      have : b = (2 * X) / 6 - 1 := rfl
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    rw [hbb, div_le_iff₀ h6]
    linarith
  have hX' : (14 : ℝ) ≤ X := by exact_mod_cast hX
  have hle' : ((b - a + 1 : ℕ) : ℝ) ≤ ((targets X).card : ℝ) := by exact_mod_cast hle
  rw [hcast] at hle'
  have hX2 : ((X + 2 : ℕ) : ℝ) = (X : ℝ) + 2 := by push_cast; ring
  have hmid : (X : ℝ) / 12 ≤ (b : ℝ) - (a : ℝ) + 1 := by
    have : (2 * (X : ℝ) - 11) / 6 - ((X + 2 : ℕ) : ℝ) / 6 + 1 ≤ (b : ℝ) - (a : ℝ) + 1 := by
      linarith
    rw [hX2] at this
    linarith
  linarith

lemma nat_le_two_pow {ℓ : ℕ} (hℓ : 256 ≤ ℓ) : (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 16) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h : (2 : ℝ) ^ (((256 : ℕ) : ℝ) / 16) = 65536 := by
      rw [show ((256 : ℕ) : ℝ) / 16 = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith
  | succ k hk ih =>
    have hstep : (1.04 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 16) := by
      by_contra hlt
      have hlt' : (2 : ℝ) ^ ((1 : ℝ) / 16) < 1.04 := lt_of_not_ge hlt
      have hp : ((2 : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 < (1.04 : ℝ) ^ 16 :=
        pow_lt_pow_left₀ hlt' (by positivity) (by norm_num)
      have h16 : ((2 : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 = 2 := by
        rw [← Real.rpow_natCast]
        have h := Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 16) ((16 : ℕ) : ℝ)
        rw [show (1 : ℝ) / 16 * ((16 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h.symm
      have h104 : (1.04 : ℝ) ^ 16 ≤ 2 := by norm_num
      linarith
    have hk' : (256 : ℝ) ≤ k := by exact_mod_cast hk
    have hmul : (k : ℝ) * 1.04 ≤ (2 : ℝ) ^ ((k : ℝ) / 16) * (2 : ℝ) ^ ((1 : ℝ) / 16) :=
      mul_le_mul ih hstep (by norm_num) (by positivity)
    push_cast
    rw [show ((k : ℝ) + 1) / 16 = (k : ℝ) / 16 + 1 / 16 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    linarith

end Refute4aecd5

namespace Refute4aecd5

private lemma xp_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 4 ≤ 2 ^ (ℓ + 1) := by
  have h1 : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := by rw [pow_succ]
  have h3 : 2 ^ 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.zero_lt_two hℓ
  norm_num at h3
  omega

private lemma x2_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : X2 ℓ = X1 ℓ + 1 := by
  have h := xp_ge hℓ
  unfold X1 X2
  omega

private lemma x1_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 1 ≤ X1 ℓ := by
  have h := xp_ge hℓ
  unfold X1
  omega

lemma band_sdiff12 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ((band (X1 ℓ)) \ (band (X2 ℓ))).card ≤ 2 := by
  have hX : X2 ℓ = X1 ℓ + 1 := x2_eq hℓ
  have hsub : ∀ u ∈ band (X1 ℓ) \ band (X2 ℓ),
      u ^ 2 = 2 * X1 ℓ ∨ u ^ 2 = 2 * X1 ℓ + 1 := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    simp only [band, Finset.mem_filter, Finset.mem_Icc] at hu1
    have hlt : u ^ 2 < 2 * X2 ℓ := by
      by_contra hge
      have hge' : 2 * X2 ℓ ≤ u ^ 2 := Nat.le_of_not_lt hge
      apply hu2
      simp only [band, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hu1.1.1, ?_⟩, hge', ?_⟩
      · omega
      · calc u ^ 3 ≤ (X1 ℓ) ^ 2 := hu1.2.2
          _ ≤ (X2 ℓ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hlo : 2 * X1 ℓ ≤ u ^ 2 := hu1.2.1
    rw [hX] at hlt
    have hhi : u ^ 2 ≤ 2 * X1 ℓ + 1 := by omega
    by_cases h : u ^ 2 = 2 * X1 ℓ
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hcard : ((band (X1 ℓ) \ band (X2 ℓ)).image (fun u => u ^ 2)).card =
      (band (X1 ℓ) \ band (X2 ℓ)).card :=
    Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num))
  have himg : (band (X1 ℓ) \ band (X2 ℓ)).image (fun u => u ^ 2) ⊆
      ({2 * X1 ℓ, 2 * X1 ℓ + 1} : Finset ℕ) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact hsub u hu
  calc ((band (X1 ℓ)) \ (band (X2 ℓ))).card
      = ((band (X1 ℓ) \ band (X2 ℓ)).image (fun u => u ^ 2)).card := hcard.symm
    _ ≤ ({2 * X1 ℓ, 2 * X1 ℓ + 1} : Finset ℕ).card := Finset.card_le_card himg
    _ ≤ 2 := by
      have h2 := Finset.card_insert_le (2 * X1 ℓ) ({2 * X1 ℓ + 1} : Finset ℕ)
      simp only [Finset.card_singleton] at h2
      omega

private lemma band21_mem {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {u : ℕ}
    (hu : u ∈ band (X2 ℓ) \ band (X1 ℓ)) : u ≤ X1 ℓ ∧ (X1 ℓ) ^ 2 < u ^ 3 := by
  obtain ⟨hu2, hu1⟩ := Finset.mem_sdiff.mp hu
  simp only [band, Finset.mem_filter, Finset.mem_Icc] at hu2
  have hX : X2 ℓ = X1 ℓ + 1 := x2_eq hℓ
  have hXpos : 1 ≤ X1 ℓ := x1_pos hℓ
  have hne : u ≠ X2 ℓ := by
    intro heq
    have hcube : u ^ 3 ≤ u ^ 2 := by
      calc u ^ 3 ≤ (X2 ℓ) ^ 2 := hu2.2.2
        _ = u ^ 2 := by rw [heq]
    have hu1' : u ≤ 1 := by
      have h : u ^ 2 * u ≤ u ^ 2 * 1 := by
        calc u ^ 2 * u = u ^ 3 := by ring
          _ ≤ u ^ 2 := hcube
          _ = u ^ 2 * 1 := (Nat.mul_one _).symm
      exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by omega : 0 < u))
    have hsq : u ^ 2 ≤ 1 := by
      have h := Nat.pow_le_pow_left hu1' 2
      simpa using h
    have h2 : 2 * X2 ℓ ≤ u ^ 2 := hu2.2.1
    omega
  constructor
  · omega
  · by_contra hle
    have hle' : u ^ 3 ≤ (X1 ℓ) ^ 2 := Nat.le_of_not_lt hle
    apply hu1
    simp only [band, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hu2.1.1, by omega⟩, ⟨by omega, hle'⟩⟩

private lemma band21_inj {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {u v : ℕ}
    (hu : u ∈ band (X2 ℓ) \ band (X1 ℓ)) (hv : v ∈ band (X2 ℓ) \ band (X1 ℓ))
    (huv : u < v) : False := by
  obtain ⟨hule, hu3⟩ := band21_mem hℓ hu
  obtain ⟨hvle, hv3⟩ := band21_mem hℓ hv
  have hX : X2 ℓ = X1 ℓ + 1 := x2_eq hℓ
  have hXpos : 1 ≤ X1 ℓ := x1_pos hℓ
  have hv2 : v ∈ band (X2 ℓ) := (Finset.mem_sdiff.mp hv).1
  simp only [band, Finset.mem_filter, Finset.mem_Icc] at hv2
  have hv3le : v ^ 3 ≤ ((X1 ℓ) + 1) ^ 2 := by
    have h := hv2.2.2
    rwa [hX] at h
  have hstep : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left huv 3
  have hmul : u * ((X1 ℓ) + 1) ≤ (X1 ℓ) * (u + 1) := by
    calc u * ((X1 ℓ) + 1) = u * (X1 ℓ) + u := by ring
      _ ≤ u * (X1 ℓ) + (X1 ℓ) := by omega
      _ = (X1 ℓ) * (u + 1) := by ring
  have hpow : (u * ((X1 ℓ) + 1)) ^ 3 ≤ ((X1 ℓ) * (u + 1)) ^ 3 := Nat.pow_le_pow_left hmul 3
  have hpow' : u ^ 3 * ((X1 ℓ) + 1) ^ 3 ≤ (X1 ℓ) ^ 3 * (u + 1) ^ 3 := by
    have h1 : (u * ((X1 ℓ) + 1)) ^ 3 = u ^ 3 * ((X1 ℓ) + 1) ^ 3 := by ring
    have h2 : ((X1 ℓ) * (u + 1)) ^ 3 = (X1 ℓ) ^ 3 * (u + 1) ^ 3 := by ring
    omega
  have h3 : (u + 1) ^ 3 ≤ ((X1 ℓ) + 1) ^ 2 := le_trans hstep hv3le
  have hchain : u ^ 3 * ((X1 ℓ) + 1) ^ 3 ≤ (X1 ℓ) ^ 3 * ((X1 ℓ) + 1) ^ 2 :=
    le_trans hpow' (Nat.mul_le_mul_left ((X1 ℓ) ^ 3) h3)
  have hfact : u ^ 3 * ((X1 ℓ) + 1) * ((X1 ℓ) + 1) ^ 2 ≤
      (X1 ℓ) ^ 3 * ((X1 ℓ) + 1) ^ 2 := by
    have h : u ^ 3 * ((X1 ℓ) + 1) ^ 3 = u ^ 3 * ((X1 ℓ) + 1) * ((X1 ℓ) + 1) ^ 2 := by ring
    omega
  have hle : u ^ 3 * ((X1 ℓ) + 1) ≤ (X1 ℓ) ^ 3 :=
    Nat.le_of_mul_le_mul_right hfact (Nat.pow_pos (by omega : 0 < (X1 ℓ) + 1))
  have hlt : (X1 ℓ) ^ 3 < (X1 ℓ) * u ^ 3 := by
    have h := Nat.mul_lt_mul_of_pos_left hu3 (by omega : 0 < (X1 ℓ))
    have h2 : (X1 ℓ) * (X1 ℓ) ^ 2 = (X1 ℓ) ^ 3 := by ring
    omega
  have hfinal : (X1 ℓ) ^ 3 < u ^ 3 * ((X1 ℓ) + 1) := by
    calc (X1 ℓ) ^ 3 < (X1 ℓ) * u ^ 3 := hlt
      _ = u ^ 3 * (X1 ℓ) := Nat.mul_comm _ _
      _ ≤ u ^ 3 * ((X1 ℓ) + 1) := Nat.mul_le_mul_left (u ^ 3) (Nat.le_succ (X1 ℓ))
  omega

lemma band_sdiff21 {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ((band (X2 ℓ)) \ (band (X1 ℓ))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  rcases lt_trichotomy u v with h | h | h
  · exact (band21_inj hℓ hu hv h).elim
  · exact h
  · exact (band21_inj hℓ hv hu h).elim

lemma band_card_diff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (band (X1 ℓ)).card ≤ (band (X2 ℓ)).card + 2 ∧
    (band (X2 ℓ)).card ≤ (band (X1 ℓ)).card + 1 := by
  have h1 := band_sdiff12 hℓ
  have h2 := band_sdiff21 hℓ
  constructor
  · have hsub : band (X1 ℓ) ⊆ band (X2 ℓ) ∪ (band (X1 ℓ) \ band (X2 ℓ)) := by
      intro u hu
      by_cases h : u ∈ band (X2 ℓ)
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, h⟩))
    calc (band (X1 ℓ)).card ≤ (band (X2 ℓ) ∪ (band (X1 ℓ) \ band (X2 ℓ))).card :=
        Finset.card_le_card hsub
      _ ≤ (band (X2 ℓ)).card + ((band (X1 ℓ) \ band (X2 ℓ))).card :=
        Finset.card_union_le _ _
      _ ≤ (band (X2 ℓ)).card + 2 := by omega
  · have hsub : band (X2 ℓ) ⊆ band (X1 ℓ) ∪ (band (X2 ℓ) \ band (X1 ℓ)) := by
      intro u hu
      by_cases h : u ∈ band (X1 ℓ)
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, h⟩))
    calc (band (X2 ℓ)).card ≤ (band (X1 ℓ) ∪ (band (X2 ℓ) \ band (X1 ℓ))).card :=
        Finset.card_le_card hsub
      _ ≤ (band (X1 ℓ)).card + ((band (X2 ℓ) \ band (X1 ℓ))).card :=
        Finset.card_union_le _ _
      _ ≤ (band (X1 ℓ)).card + 1 := by omega

private lemma filter_card_le {X Y n k : ℕ} (hk : ((band X) \ (band Y)).card ≤ k) :
    ((band X).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card ≤
      ((band Y).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card + k := by
  have hsub : (band X).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p)) ⊆
      (band Y).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p)) ∪ ((band X) \ (band Y)) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    by_cases h : u ∈ band Y
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h, hu.2⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu.1, h⟩))
  calc ((band X).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card
      ≤ ((band Y).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p)) ∪ ((band X) \ (band Y))).card :=
        Finset.card_le_card hsub
    _ ≤ ((band Y).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card +
        ((band X) \ (band Y)).card := Finset.card_union_le _ _
    _ ≤ ((band Y).filter (fun p => p ≤ n ∧ ch p ∧ ch (n - p))).card + k := by omega

lemma count_diff {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) :
    count (X1 ℓ) n ≤ count (X2 ℓ) n + 2 ∧
    count (X2 ℓ) n ≤ count (X1 ℓ) n + 1 := by
  unfold count
  exact ⟨filter_card_le (band_sdiff12 hℓ), filter_card_le (band_sdiff21 hℓ)⟩

private lemma band_Icc {ℓ k X : ℕ} (hk1 : ℓ + 2 ≤ 2 * k) (hk2 : 3 * (k + 1) ≤ 2 * ℓ)
    (hk3 : k + 1 ≤ ℓ) (hX1 : 2 ^ ℓ ≤ X) (hX3 : 2 * X ≤ 2 ^ (ℓ + 2)) :
    Finset.Icc (2 ^ k) (2 ^ (k + 1)) ⊆ band X := by
  intro u hu
  rw [Finset.mem_Icc] at hu
  simp only [band, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (Nat.one_le_pow k 2 Nat.zero_lt_two) hu.1
  · calc u ≤ 2 ^ (k + 1) := hu.2
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.zero_lt_two hk3
      _ ≤ X := hX1
  · calc 2 * X ≤ 2 ^ (ℓ + 2) := hX3
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right Nat.zero_lt_two hk1
      _ = 2 ^ (k * 2) := by rw [Nat.mul_comm 2 k]
      _ = (2 ^ k) ^ 2 := pow_mul 2 k 2
      _ ≤ u ^ 2 := Nat.pow_le_pow_left hu.1 2
  · calc u ^ 3 ≤ (2 ^ (k + 1)) ^ 3 := Nat.pow_le_pow_left hu.2 3
      _ = 2 ^ ((k + 1) * 3) := (pow_mul 2 (k + 1) 3).symm
      _ = 2 ^ (3 * (k + 1)) := by rw [Nat.mul_comm (k + 1) 3]
      _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right Nat.zero_lt_two hk2
      _ = (2 ^ ℓ) ^ 2 := by rw [Nat.mul_comm 2 ℓ, pow_mul]
      _ ≤ X ^ 2 := Nat.pow_le_pow_left hX1 2

private lemma band_lower_aux {ℓ k : ℕ} (hℓ : 15 ≤ ℓ) (hk : k = (ℓ + 3) / 2) :
    2 ^ k ≤ (band (X1 ℓ)).card ∧ 2 ^ k ≤ (band (X2 ℓ)).card := by
  have hk1 : ℓ + 2 ≤ 2 * k := by omega
  have hk2 : 3 * (k + 1) ≤ 2 * ℓ := by omega
  have hk3 : k + 1 ≤ ℓ := by omega
  have h2l : 4 ≤ 2 ^ ℓ := by
    have h3 : 2 ^ 2 ≤ 2 ^ ℓ := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 2 ≤ ℓ)
    norm_num at h3
    exact h3
  have hp1 : 2 ^ (ℓ + 1) = 2 ^ ℓ * 2 := by rw [pow_succ]
  have hp2 : 2 ^ (ℓ + 2) = 2 ^ (ℓ + 1) * 2 := by rw [pow_succ]
  have hX1a : 2 ^ ℓ ≤ X1 ℓ := by unfold X1; omega
  have hX2a : 2 ^ ℓ ≤ X2 ℓ := by unfold X2; omega
  have hX1c : 2 * X1 ℓ ≤ 2 ^ (ℓ + 2) := by unfold X1; omega
  have hX2c : 2 * X2 ℓ ≤ 2 ^ (ℓ + 2) := by unfold X2; omega
  have hs1 : Finset.Icc (2 ^ k) (2 ^ (k + 1)) ⊆ band (X1 ℓ) :=
    band_Icc hk1 hk2 hk3 hX1a hX1c
  have hs2 : Finset.Icc (2 ^ k) (2 ^ (k + 1)) ⊆ band (X2 ℓ) :=
    band_Icc hk1 hk2 hk3 hX2a hX2c
  have hcard : 2 ^ k ≤ (Finset.Icc (2 ^ k) (2 ^ (k + 1))).card := by
    rw [Nat.card_Icc]
    have hkp : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    omega
  exact ⟨le_trans hcard (Finset.card_le_card hs1), le_trans hcard (Finset.card_le_card hs2)⟩

lemma band_lower {ℓ : ℕ} (hℓ : 15 ≤ ℓ) :
    2 ^ ((ℓ + 3) / 2) ≤ (band (X1 ℓ)).card ∧ 2 ^ ((ℓ + 3) / 2) ≤ (band (X2 ℓ)).card :=
  band_lower_aux hℓ rfl

end Refute4aecd5

namespace Refute4aecd5

private lemma count_le_band (X n : ℕ) : count X n ≤ (band X).card := by
  unfold count
  exact Finset.card_filter_le _ _

private lemma two_le_two_pow (m : ℕ) (h : 1 ≤ m) : 2 ≤ 2 ^ m := by
  have h1 : 1 < 2 ^ m := Nat.one_lt_two_pow (by omega)
  omega

private lemma cast_pow_two (m : ℕ) : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
  rw [Nat.cast_pow, Real.rpow_natCast]
  push_cast; ring

private lemma cast_succ (X : ℕ) : ((X + 1 : ℕ) : ℝ) = (X : ℝ) + 1 := by
  push_cast; ring

private lemma xfacts {ℓ : ℕ} (hℓ : 256 ≤ ℓ) :
    X1 ℓ + 1 = 2 ^ (ℓ + 1) - 2 ∧ X2 ℓ + 1 = 2 ^ (ℓ + 1) - 1 ∧
    2 ^ ℓ ≤ X1 ℓ + 1 ∧ X1 ℓ ≤ X2 ℓ := by
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have h2ℓ : 2 ≤ 2 ^ ℓ := two_le_two_pow ℓ (by omega)
  have h1 : X1 ℓ + 1 = 2 ^ (ℓ + 1) - 2 := by unfold X1; omega
  have h2 : X2 ℓ + 1 = 2 ^ (ℓ + 1) - 1 := by unfold X2; omega
  have h3 : 2 ^ ℓ ≤ X1 ℓ + 1 := by omega
  have h4 : X1 ℓ ≤ X2 ℓ := by unfold X1 X2; omega
  exact ⟨h1, h2, h3, h4⟩

private lemma x_real_ub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((X1 ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ)) ∧
    ((X2 ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ)) := by
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have h2ℓ : 2 ≤ 2 ^ ℓ := two_le_two_pow ℓ hℓ
  have h1 : X1 ℓ + 1 ≤ 2 ^ (ℓ + 1) := by unfold X1; omega
  have h2 : X2 ℓ + 1 ≤ 2 ^ (ℓ + 1) := by unfold X2; omega
  have c1 : ((X1 ℓ + 1 : ℕ) : ℝ) ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast h1
  have c2 : ((X2 ℓ + 1 : ℕ) : ℝ) ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
  rw [cast_succ, cast_pow_two] at c1
  rw [cast_succ, cast_pow_two] at c2
  exact ⟨c1, c2⟩

private lemma rpow_ub {ℓ : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ))) :
    x ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) := by
  calc x ^ (1 / 32 : ℝ) ≤ ((2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ))) ^ (1 / 32 : ℝ) :=
        Real.rpow_le_rpow hx h (by norm_num)
    _ = (2 : ℝ) ^ (((ℓ + 1 : ℕ) : ℝ) * (1 / 32)) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) := by
        rw [show ((ℓ + 1 : ℕ) : ℝ) * (1 / 32 : ℝ) = ((ℓ : ℝ) + 1) / 32 by push_cast; ring]

private lemma mul_q_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {A B : ℝ}
    (hA : A ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32))
    (hB : (2 : ℝ) ^ ((ℓ / 2 : ℕ) : ℝ) ≤ B) :
    A * (2 : ℝ) ^ ((ℓ : ℝ) / 4) ≤ B := by
  have hhalf : (ℓ : ℝ) / 2 - 1 / 2 ≤ ((ℓ / 2 : ℕ) : ℝ) := by
    have h1 : ℓ = 2 * (ℓ / 2) + ℓ % 2 := (Nat.div_add_mod ℓ 2).symm
    have h1' : (ℓ : ℝ) = 2 * ((ℓ / 2 : ℕ) : ℝ) + ((ℓ % 2 : ℕ) : ℝ) := by exact_mod_cast h1
    have h2 : ℓ % 2 ≤ 1 := by omega
    have h2' : ((ℓ % 2 : ℕ) : ℝ) ≤ 1 := by
      have : ((ℓ % 2 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) := by exact_mod_cast h2
      simpa using this
    linarith
  have h3 : (3 : ℝ) ≤ (ℓ : ℝ) := by
    have : ((3 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    simpa using this
  have hexp : ((ℓ : ℝ) + 1) / 32 + (ℓ : ℝ) / 4 ≤ (ℓ : ℝ) / 2 - 1 / 2 := by linarith
  have s1 : A * (2 : ℝ) ^ ((ℓ : ℝ) / 4)
      ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) * (2 : ℝ) ^ ((ℓ : ℝ) / 4) :=
    mul_le_mul hA le_rfl (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have s2 : (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) * (2 : ℝ) ^ ((ℓ : ℝ) / 4)
      = (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32 + (ℓ : ℝ) / 4) := by
    rw [Real.rpow_add (by norm_num)]
  have s3 : (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32 + (ℓ : ℝ) / 4) ≤ (2 : ℝ) ^ ((ℓ / 2 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

private lemma card_low {ℓ X : ℕ} (h : 2 ^ (ℓ / 2) ≤ (band X).card) :
    (2 : ℝ) ^ ((ℓ / 2 : ℕ) : ℝ) ≤ 1 + ((band X).card : ℝ) := by
  have h1 : ((2 ^ (ℓ / 2) : ℕ) : ℝ) ≤ ((band X).card : ℝ) := by exact_mod_cast h
  rw [cast_pow_two] at h1
  linarith

private lemma rpow_diff_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hbase : (2 : ℝ) ^ (ℓ : ℝ) ≤ ((X1 ℓ : ℝ) + 1)) :
    ((X2 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) - ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) ≤
      1 / (2 : ℝ) ^ ((ℓ : ℝ) / 4) := by
  have hane : ((X1 ℓ : ℝ) + 1) ≠ 0 := by positivity
  have hmul : ((X1 ℓ : ℝ) + 1) * (1 + 1 / ((X1 ℓ : ℝ) + 1)) = ((X1 ℓ : ℝ) + 1) + 1 := by
    rw [mul_add, mul_one, one_div, mul_inv_cancel₀ hane]
  have hX2eq : ((X2 ℓ : ℝ) + 1) = ((X1 ℓ : ℝ) + 1) * (1 + 1 / ((X1 ℓ : ℝ) + 1)) := by
    have h1 : X2 ℓ + 1 = X1 ℓ + 1 + 1 := by
      have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
      have h2ℓ : 2 ≤ 2 ^ ℓ := two_le_two_pow ℓ hℓ
      unfold X1 X2; omega
    have h2 : ((X2 ℓ + 1 : ℕ) : ℝ) = ((X1 ℓ + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((X2 ℓ + 1 : ℕ) : ℝ) = (X2 ℓ : ℝ) + 1 := by push_cast; ring
    have h4 : ((X1 ℓ + 1 + 1 : ℕ) : ℝ) = (X1 ℓ : ℝ) + 1 + 1 := by push_cast; ring
    rw [h3, h4] at h2
    rw [hmul]
    exact h2
  have hsplit : ((X2 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ)
      = ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) * (1 + 1 / ((X1 ℓ : ℝ) + 1)) ^ (1 / 32 : ℝ) := by
    rw [hX2eq, Real.mul_rpow (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < 1 / ((X1 ℓ : ℝ) + 1) := by positivity
  have hle : (1 + 1 / ((X1 ℓ : ℝ) + 1)) ^ (1 / 32 : ℝ) ≤ 1 + 1 / ((X1 ℓ : ℝ) + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by linarith : (1 : ℝ) ≤ 1 + 1 / ((X1 ℓ : ℝ) + 1)) (by norm_num : (1 / 32 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h
  have hstep : ((X2 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ)
      ≤ ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) * (1 + 1 / ((X1 ℓ : ℝ) + 1)) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hle
      (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (X1 ℓ : ℝ) + 1) _)
  have hA1div : ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) / ((X1 ℓ : ℝ) + 1)
      = ((X1 ℓ : ℝ) + 1) ^ ((1 / 32 - 1) : ℝ) := by
    have h := Real.rpow_sub (show (0 : ℝ) < (X1 ℓ : ℝ) + 1 by positivity) (1 / 32) 1
    rw [Real.rpow_one] at h
    exact h.symm
  have hsub : ((X2 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) - ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ)
      ≤ ((X1 ℓ : ℝ) + 1) ^ ((1 / 32 - 1) : ℝ) := by
    have hmul2 : ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) * (1 + 1 / ((X1 ℓ : ℝ) + 1))
        = ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ)
          + ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) / ((X1 ℓ : ℝ) + 1) := by ring
    linarith [hstep, hmul2, hA1div]
  have hpowlt : (1 / 32 : ℝ) - 1 = -(1 - 1 / 32) := by ring
  have hqpos : 0 < (2 : ℝ) ^ ((ℓ : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
  have h6 : (2 : ℝ) ^ ((ℓ : ℝ) * ((1 - 1 / 32) : ℝ))
      ≤ ((X1 ℓ : ℝ) + 1) ^ ((1 - 1 / 32) : ℝ) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hbase (by norm_num)
  have h7 : (2 : ℝ) ^ ((ℓ : ℝ) / 4) ≤ (2 : ℝ) ^ ((ℓ : ℝ) * ((1 - 1 / 32) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h9 : (((X1 ℓ : ℝ) + 1) ^ ((1 - 1 / 32) : ℝ))⁻¹ ≤ ((2 : ℝ) ^ ((ℓ : ℝ) / 4))⁻¹ :=
    inv_anti₀ hqpos (le_trans h7 h6)
  have hinv : ((X1 ℓ : ℝ) + 1) ^ ((1 / 32 - 1) : ℝ) ≤ 1 / (2 : ℝ) ^ ((ℓ : ℝ) / 4) := by
    calc ((X1 ℓ : ℝ) + 1) ^ ((1 / 32 - 1) : ℝ)
        = (((X1 ℓ : ℝ) + 1) ^ ((1 - 1 / 32) : ℝ))⁻¹ := by
          rw [hpowlt, Real.rpow_neg (by positivity)]
      _ ≤ ((2 : ℝ) ^ ((ℓ : ℝ) / 4))⁻¹ := h9
      _ = 1 / (2 : ℝ) ^ ((ℓ : ℝ) / 4) := by rw [one_div]
  linarith [hsub, hinv]

private lemma combine {c1 c2 a1 a2 b1 b2 q : ℝ} (hq : 0 < q) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (hc1 : 0 ≤ c1)
    (habs1 : |c2 - c1| ≤ 2) (habs2 : |b1 - b2| ≤ 3) (habs3 : |a2 - a1| ≤ 1 / q)
    (hdiv1 : a1 / b2 ≤ 1 / q) (hdiv2 : a2 / b2 ≤ 1 / q) (hc1b1 : c1 ≤ b1)
    (hc1le : c1 ≤ 2 * b2) :
    |c2 * a2 / b2 - c1 * a1 / b1| ≤ 7 / q := by
  have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one (le_of_lt hq)
  have hdivc : c1 / b1 ≤ 1 := (div_le_one hb1).mpr hc1b1
  have hkey : c2 * a2 / b2 - c1 * a1 / b1
      = (c2 - c1) * (a2 / b2) + c1 * ((a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2)) := by
    have hb1' : b1 ≠ 0 := ne_of_gt hb1
    have hb2' : b2 ≠ 0 := ne_of_gt hb2
    have hb12 : b1 * b2 ≠ 0 := mul_ne_zero hb1' hb2'
    field_simp [hb1', hb2', hb12]
    ring
  have hT1 : |(c2 - c1) * (a2 / b2)| ≤ 2 / q := by
    rw [abs_mul, abs_of_pos (div_pos ha2 hb2)]
    calc |c2 - c1| * (a2 / b2) ≤ 2 * (1 / q) :=
          mul_le_mul habs1 hdiv2 (div_nonneg (le_of_lt ha2) (le_of_lt hb2)) (by norm_num)
      _ = 2 / q := by ring
  have hT2a : c1 * |(a2 - a1) / b2| ≤ 2 / q := by
    rw [abs_div, abs_of_pos hb2]
    have hrew : c1 * (|a2 - a1| / b2) = (c1 / b2) * |a2 - a1| := by ring
    rw [hrew]
    have hc1div : c1 / b2 ≤ 2 := by
      rw [div_le_iff₀ hb2]; linarith [hc1le]
    calc (c1 / b2) * |a2 - a1| ≤ 2 * (1 / q) :=
          mul_le_mul hc1div habs3 (abs_nonneg _) (by norm_num)
      _ = 2 / q := by ring
  have hT2b : c1 * |a1 * (b1 - b2) / (b1 * b2)| ≤ 3 / q := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hb1 hb2), abs_of_nonneg (le_of_lt ha1)]
    have hrew : c1 * (a1 * |b1 - b2| / (b1 * b2)) = (c1 / b1) * (a1 / b2) * |b1 - b2| := by ring
    rw [hrew]
    have s1 : (c1 / b1) * (a1 / b2) ≤ 1 / q := by
      calc (c1 / b1) * (a1 / b2) ≤ 1 * (1 / q) :=
            mul_le_mul hdivc hdiv1 (div_nonneg (le_of_lt ha1) (le_of_lt hb2)) zero_le_one
        _ = 1 / q := by ring
    calc (c1 / b1) * (a1 / b2) * |b1 - b2| ≤ (1 / q) * 3 :=
          mul_le_mul s1 habs2 (abs_nonneg _) hqinv
      _ = 3 / q := by ring
  have hT2 : |c1 * ((a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2))| ≤ 5 / q := by
    calc |c1 * ((a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2))|
        = c1 * |(a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2)| := by
          rw [abs_mul, abs_of_nonneg hc1]
      _ ≤ c1 * (|(a2 - a1) / b2| + |a1 * (b1 - b2) / (b1 * b2)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hc1
      _ = c1 * |(a2 - a1) / b2| + c1 * |a1 * (b1 - b2) / (b1 * b2)| := by ring
      _ ≤ 2 / q + 3 / q := add_le_add hT2a hT2b
      _ = 5 / q := by ring
  rw [hkey]
  calc |(c2 - c1) * (a2 / b2) + c1 * ((a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2))|
      ≤ |(c2 - c1) * (a2 / b2)| + |c1 * ((a2 - a1) / b2 + a1 * (b1 - b2) / (b1 * b2))| :=
        abs_add_le _ _
    _ ≤ 2 / q + 5 / q := add_le_add hT1 hT2
    _ = 7 / q := by ring

private lemma seven_div_q_le {ℓ : ℕ} (hℓ : 256 ≤ ℓ)
    (hnat : (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 16)) :
    7 / (2 : ℝ) ^ ((ℓ : ℝ) / 4) ≤ (81 / (64 * (ℓ : ℝ) ^ 2)) / 4 := by
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓnn : (0 : ℝ) ≤ (ℓ : ℝ) := le_of_lt hℓpos
  have hqpos : 0 < (2 : ℝ) ^ ((ℓ : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hsq : (ℓ : ℝ) * (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 16) * (2 : ℝ) ^ ((ℓ : ℝ) / 16) :=
    mul_le_mul hnat hnat hℓnn (le_trans hℓnn hnat)
  have heq : ((2 : ℝ) ^ ((ℓ : ℝ) / 16)) ^ 2 = (2 : ℝ) ^ ((ℓ : ℝ) / 8) := by
    have h1 : ((2 : ℝ) ^ ((ℓ : ℝ) / 16)) ^ 2
        = ((2 : ℝ) ^ ((ℓ : ℝ) / 16)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
    rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((ℓ : ℝ) / 16) * ((2 : ℕ) : ℝ) = (ℓ : ℝ) / 8 by push_cast; ring]
  have hℓsq : (ℓ : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 8) := by
    have h1 : (ℓ : ℝ) ^ 2 = (ℓ : ℝ) * (ℓ : ℝ) := by ring
    have h2 : (2 : ℝ) ^ ((ℓ : ℝ) / 16) * (2 : ℝ) ^ ((ℓ : ℝ) / 16)
        = ((2 : ℝ) ^ ((ℓ : ℝ) / 16)) ^ 2 := by ring
    linarith
  have h1 : ((256 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2 : ((256 : ℕ) : ℝ) * ((256 : ℕ) : ℝ) ≤ (ℓ : ℝ) * (ℓ : ℝ) :=
    mul_le_mul h1 h1 (by positivity) (by positivity)
  have h2' : (256 : ℝ) * 256 ≤ (ℓ : ℝ) * (ℓ : ℝ) := by push_cast at h2; exact h2
  have h3 : (65536 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
    have h4 : (ℓ : ℝ) ^ 2 = (ℓ : ℝ) * (ℓ : ℝ) := by ring
    linarith
  have hbig : 1792 ≤ 81 * (2 : ℝ) ^ ((ℓ : ℝ) / 8) := by linarith [hℓsq]
  have h1792 : 1792 * (ℓ : ℝ) ^ 2 ≤ 81 * (2 : ℝ) ^ ((ℓ : ℝ) / 4) := by
    have step : 1792 * (ℓ : ℝ) ^ 2
        ≤ 81 * ((2 : ℝ) ^ ((ℓ : ℝ) / 8) * (2 : ℝ) ^ ((ℓ : ℝ) / 8)) := by
      calc 1792 * (ℓ : ℝ) ^ 2 ≤ (81 * (2 : ℝ) ^ ((ℓ : ℝ) / 8)) * (2 : ℝ) ^ ((ℓ : ℝ) / 8) :=
            mul_le_mul hbig hℓsq (by positivity)
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))
        _ = 81 * ((2 : ℝ) ^ ((ℓ : ℝ) / 8) * (2 : ℝ) ^ ((ℓ : ℝ) / 8)) := by ring
    have heq2 : (2 : ℝ) ^ ((ℓ : ℝ) / 8) * (2 : ℝ) ^ ((ℓ : ℝ) / 8) = (2 : ℝ) ^ ((ℓ : ℝ) / 4) := by
      rw [← Real.rpow_add (by norm_num)]
      rw [show (ℓ : ℝ) / 8 + (ℓ : ℝ) / 8 = (ℓ : ℝ) / 4 by ring]
    rw [heq2] at step
    exact step
  have heq3 : (81 / (64 * (ℓ : ℝ) ^ 2)) / 4 = 81 / (256 * (ℓ : ℝ) ^ 2) := by ring
  rw [heq3, div_le_div_iff₀ hqpos (by positivity)]
  have h5 : (7 : ℝ) * (256 * (ℓ : ℝ) ^ 2) = 1792 * (ℓ : ℝ) ^ 2 := by ring
  linarith [h1792]

lemma abs_b_diff {ℓ n : ℕ} (hℓ : 256 ≤ ℓ)
    (hcard : (band (X1 ℓ)).card ≤ (band (X2 ℓ)).card + 2 ∧
             (band (X2 ℓ)).card ≤ (band (X1 ℓ)).card + 1)
    (hcount : count (X1 ℓ) n ≤ count (X2 ℓ) n + 2 ∧
              count (X2 ℓ) n ≤ count (X1 ℓ) n + 1)
    (hlow1 : 2 ^ (ℓ / 2) ≤ (band (X1 ℓ)).card)
    (hlow2 : 2 ^ (ℓ / 2) ≤ (band (X2 ℓ)).card)
    (hnat : (ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 16)) :
    |(count (X2 ℓ) n : ℝ) / scale (X2 ℓ) - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)| ≤
      (81 / (64 * (ℓ : ℝ) ^ 2)) / 4 := by
  have hxf := xfacts hℓ
  have hxub := x_real_ub ℓ (by omega)
  set a1 : ℝ := ((X1 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) with ha1
  set a2 : ℝ := ((X2 ℓ : ℝ) + 1) ^ (1 / 32 : ℝ) with ha2
  set b1 : ℝ := 1 + ((band (X1 ℓ)).card : ℝ) with hb1
  set b2 : ℝ := 1 + ((band (X2 ℓ)).card : ℝ) with hb2
  set c1 : ℝ := (count (X1 ℓ) n : ℝ) with hc1
  set c2 : ℝ := (count (X2 ℓ) n : ℝ) with hc2
  set q : ℝ := (2 : ℝ) ^ ((ℓ : ℝ) / 4) with hq
  have hqpos : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos (by norm_num) _
  have ha1pos : 0 < a1 := by
    rw [ha1]; exact Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (X1 ℓ : ℝ) + 1) _
  have ha2pos : 0 < a2 := by
    rw [ha2]; exact Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (X2 ℓ : ℝ) + 1) _
  have hb1pos : 0 < b1 := by rw [hb1]; positivity
  have hb2pos : 0 < b2 := by rw [hb2]; positivity
  have hc1nn : 0 ≤ c1 := by rw [hc1]; positivity
  have ha1ub : a1 ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) := by
    rw [ha1]; exact rpow_ub (by positivity) hxub.1
  have ha2ub : a2 ≤ (2 : ℝ) ^ (((ℓ : ℝ) + 1) / 32) := by
    rw [ha2]; exact rpow_ub (by positivity) hxub.2
  have ha1q : a1 * q ≤ b1 := by
    rw [hq, hb1]; exact mul_q_le (by omega) ha1ub (card_low hlow1)
  have ha2q : a2 * q ≤ b2 := by
    rw [hq, hb2]; exact mul_q_le (by omega) ha2ub (card_low hlow2)
  have ha12 : a1 ≤ a2 := by
    rw [ha1, ha2]
    have h : (X1 ℓ : ℝ) + 1 ≤ (X2 ℓ : ℝ) + 1 := by
      have h1 : (X1 ℓ : ℝ) ≤ (X2 ℓ : ℝ) := by exact_mod_cast hxf.2.2.2
      linarith
    exact Real.rpow_le_rpow (by positivity) h (by norm_num)
  have ha1q' : a1 * q ≤ b2 :=
    le_trans (mul_le_mul_of_nonneg_right ha12 (le_of_lt hqpos)) ha2q
  have hbase : (2 : ℝ) ^ (ℓ : ℝ) ≤ ((X1 ℓ : ℝ) + 1) := by
    have h2 : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((X1 ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hxf.2.2.1
    rw [cast_pow_two, cast_succ] at h2
    exact h2
  have hdiff : a2 - a1 ≤ 1 / q := by
    rw [ha1, ha2, hq]; exact rpow_diff_le (by omega) hbase
  have hb1b2 : b1 ≤ b2 + 2 := by
    have h1 : ((band (X1 ℓ)).card : ℝ) ≤ ((band (X2 ℓ)).card : ℝ) + 2 := by
      exact_mod_cast hcard.1
    rw [hb1, hb2]; linarith
  have hb2b1 : b2 ≤ b1 + 1 := by
    have h1 : ((band (X2 ℓ)).card : ℝ) ≤ ((band (X1 ℓ)).card : ℝ) + 1 := by
      exact_mod_cast hcard.2
    rw [hb1, hb2]; linarith
  have hc1c2 : c1 ≤ c2 + 2 := by
    have h1 : (count (X1 ℓ) n : ℝ) ≤ (count (X2 ℓ) n : ℝ) + 2 := by exact_mod_cast hcount.1
    rw [hc1, hc2]; linarith
  have hc2c1 : c2 ≤ c1 + 1 := by
    have h1 : (count (X2 ℓ) n : ℝ) ≤ (count (X1 ℓ) n : ℝ) + 1 := by exact_mod_cast hcount.2
    rw [hc1, hc2]; linarith
  have hc1b1 : c1 ≤ b1 := by
    have h1 : (count (X1 ℓ) n : ℝ) ≤ ((band (X1 ℓ)).card : ℝ) := by
      exact_mod_cast count_le_band (X1 ℓ) n
    rw [hc1, hb1]; linarith
  have hb2ge : 2 ≤ b2 := by
    have h2 : (2 : ℕ) ≤ 2 ^ (ℓ / 2) := two_le_two_pow (ℓ / 2) (by omega)
    have h3 : (2 : ℕ) ≤ (band (X2 ℓ)).card := le_trans h2 hlow2
    have h4 : ((2 : ℕ) : ℝ) ≤ ((band (X2 ℓ)).card : ℝ) := by exact_mod_cast h3
    have h5 : (2 : ℝ) ≤ ((band (X2 ℓ)).card : ℝ) := by push_cast at h4; exact h4
    rw [hb2]; linarith
  have hc1le : c1 ≤ 2 * b2 := by linarith [hc1b1, hb1b2, hb2ge]
  have habs1 : |c2 - c1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hc1c2, hc2c1]
  have habs2 : |b1 - b2| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith [hb1b2, hb2b1]
  have habs3 : |a2 - a1| ≤ 1 / q := by
    rw [abs_le]; constructor <;> linarith [ha12, hdiff]
  have hdiv2 : a2 / b2 ≤ 1 / q := by
    rw [div_le_div_iff₀ hb2pos hqpos]; linarith [ha2q]
  have hdiv1 : a1 / b2 ≤ 1 / q := by
    rw [div_le_div_iff₀ hb2pos hqpos]; linarith [ha1q']
  have hmain : |c2 * a2 / b2 - c1 * a1 / b1| ≤ 7 / q :=
    combine hqpos hb1pos hb2pos ha1pos ha2pos hc1nn habs1 habs2 habs3 hdiv1 hdiv2 hc1b1 hc1le
  have hfin : 7 / q ≤ (81 / (64 * (ℓ : ℝ) ^ 2)) / 4 := by
    rw [hq]; exact seven_div_q_le hℓ hnat
  have hsc1 : c1 / scale (X1 ℓ) = c1 * a1 / b1 := by
    rw [hb1, ha1]; unfold scale; rw [div_div_eq_mul_div]
  have hsc2 : c2 / scale (X2 ℓ) = c2 * a2 / b2 := by
    rw [hb2, ha2]; unfold scale; rw [div_div_eq_mul_div]
  rw [hsc1, hsc2]
  exact le_trans hmain hfin

end Refute4aecd5

namespace Refute4aecd5

lemma card_mul_le_sum (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) (h : ∀ n ∈ s, c ≤ f n) :
    (s.card : ℝ) * c ≤ ∑ n ∈ s, f n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun n hn => h n (Finset.mem_insert_of_mem hn))
    linarith

lemma five_mul_le_two_pow (J : ℕ) (hJ : 5 ≤ J) : 5 * J ≤ 2 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2 : 5 ≤ 2 ^ k := le_trans (by decide : 5 ≤ 2 ^ 5) (pow_le_pow_right₀ (by norm_num) hk)
    have h3 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
    omega

lemma exists_prime_pow_gt {β K : ℝ} (hβ : 1 < β) (hK : 0 ≤ K) (M : ℕ) :
    ∃ ℓ : ℕ, Nat.Prime ℓ ∧ M ≤ ℓ ∧ K * (ℓ : ℝ) ^ 4 < β ^ ℓ := by
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 / (β - 1))
  have hm₁2 : 2 < β ^ m₁ := by
    have h1 := one_add_mul_le_pow (a := β - 1) (n := m₁) (by linarith)
    have h3 : 2 < 1 + (m₁ : ℝ) * (β - 1) := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < β - 1)] at hm₁
      linarith
    have h4 : (1 + (β - 1)) ^ m₁ = β ^ m₁ := by rw [show 1 + (β - 1) = β by ring]
    linarith
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (K * 16 * (m₁ : ℝ) ^ 4)
  set J := max (max J₀ 5) M
  have hJdef : J = max (max J₀ 5) M := rfl
  have hJ5 : 5 ≤ J := le_trans (le_max_right _ _) (le_max_left _ _)
  have hJJ₀ : J₀ ≤ J := le_trans (le_max_left _ _) (le_max_left _ _)
  have hJM : M ≤ J := le_max_right _ _
  set m := m₁ * 2 ^ J
  have hmdef : m = m₁ * 2 ^ J := rfl
  have hm1' : 1 ≤ m₁ := by
    by_contra h0
    have : m₁ = 0 := by omega
    simp [this] at hm₁2
  have hm1 : 1 ≤ m := by
    rw [hmdef]
    calc 1 = 1 * 1 := by ring
      _ ≤ m₁ * 2 ^ J := Nat.mul_le_mul hm1' Nat.one_le_two_pow
  have hβm : 2 ^ (2 ^ J) < β ^ m := by
    have h1 : β ^ m = (β ^ m₁) ^ (2 ^ J) := by rw [hmdef, ← pow_mul, Nat.mul_comm]
    rw [h1]
    exact pow_lt_pow_left₀ hm₁2 (by norm_num) (by positivity)
  have hKm : K * (2 * (m : ℝ)) ^ 4 < 2 ^ (2 ^ J) := by
    have h1 : (m : ℝ) = (m₁ : ℝ) * (2 : ℝ) ^ J := by
      rw [hmdef, Nat.cast_mul, Nat.cast_pow]; norm_num
    have h2 : (2 * (m : ℝ)) ^ 4 = 16 * (m₁ : ℝ) ^ 4 * (2 : ℝ) ^ (4 * J) := by
      rw [h1, show (4 * J : ℕ) = J * 4 by ring, pow_mul]
      ring
    have h3 : K * 16 * (m₁ : ℝ) ^ 4 < (2 : ℝ) ^ J := by
      have hJ₀' : K * 16 * (m₁ : ℝ) ^ 4 < (J₀ : ℝ) := hJ₀
      have h4 : (J₀ : ℝ) ≤ (2 : ℝ) ^ J := by
        have : (J₀ : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
            (pow_le_pow_right₀ (by norm_num) hJJ₀)
        simpa [Nat.cast_pow] using this
      linarith
    have h4 : (2 : ℝ) ^ (4 * J) ≤ (2 : ℝ) ^ (2 ^ J) := by
      have : 4 * J ≤ 2 ^ J := le_trans (by omega) (five_mul_le_two_pow J hJ5)
      exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) this)
    calc
      K * (2 * (m : ℝ)) ^ 4 = (K * 16 * (m₁ : ℝ) ^ 4) * (2 : ℝ) ^ (4 * J) := by rw [h2]; ring
      _ < (2 : ℝ) ^ J * (2 : ℝ) ^ (4 * J) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = (2 : ℝ) ^ (5 * J) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ (2 ^ J) := by
        exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (five_mul_le_two_pow J hJ5))
  obtain ⟨ℓ, hℓp, hℓlt, hℓle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨ℓ, hℓp, ?_, ?_⟩
  · have hMm : M ≤ m := by
      have h1 : M ≤ 2 ^ J := le_trans hJM (Nat.le_of_lt Nat.lt_two_pow_self)
      rw [hmdef]
      calc M ≤ 2 ^ J := h1
        _ = 1 * 2 ^ J := by ring
        _ ≤ m₁ * 2 ^ J := Nat.mul_le_mul hm1' (le_refl (2 ^ J))
    omega
  · have h1 : (ℓ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hℓle
    have h2 : K * (ℓ : ℝ) ^ 4 ≤ K * (2 * (m : ℝ)) ^ 4 := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact pow_le_pow_left₀ (by positivity) h1 4
    have h5 : β ^ m ≤ β ^ ℓ := pow_le_pow_right₀ hβ.le hℓlt.le
    linarith

lemma tail_of_main {δ C J K : ℝ} {ℓ : ℕ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C)
    (hK : K = 300 * C + 120) (hJ : J = 81 / (64 * (ℓ : ℝ) ^ 2))
    (hX2le : X2 ℓ ≤ 2 ^ (ℓ + 1)) (hX2ge : 2 ^ ℓ ≤ X2 ℓ) (hX1le : X1 ℓ ≤ X2 ℓ)
    (hℓR : (256 : ℝ) ≤ (ℓ : ℝ))
    (hmain : ((X2 ℓ : ℕ) : ℝ) * (J ^ 2 / 192) ≤
      C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) / 4 + C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) + J ^ 2 / 8)
    (hℓgrow : K * (ℓ : ℝ) ^ 4 < ((2 : ℝ) ^ δ) ^ ℓ) : False := by
  have hJpos : 0 < J := by rw [hJ]; positivity
  have hX2leR : ((X2 ℓ : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) + 1) := by
    have h1 : ((X2 ℓ : ℕ) : ℝ) ≤ ((2 ^ (ℓ + 1) : ℕ) : ℝ) := by exact_mod_cast hX2le
    have h2 : ((2 ^ (ℓ + 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((ℓ : ℝ) + 1) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring
    linarith
  have hX2geR : (2 : ℝ) ^ (ℓ : ℝ) ≤ ((X2 ℓ : ℕ) : ℝ) := by
    have h1 : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((X2 ℓ : ℕ) : ℝ) := by exact_mod_cast hX2ge
    have h2 : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ (ℓ : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]; norm_num
    linarith
  let P := (2 : ℝ) ^ ((ℓ : ℝ) * (1 - δ))
  let D := (2 : ℝ) ^ ((ℓ : ℝ) * δ)
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by norm_num) _
  have hPge1 : 1 ≤ P := Real.one_le_rpow (by norm_num) (by positivity)
  have hPD : (2 : ℝ) ^ (ℓ : ℝ) = P * D := by
    dsimp only [P, D]
    rw [← Real.rpow_add (by norm_num), show (ℓ : ℝ) * (1 - δ) + (ℓ : ℝ) * δ = (ℓ : ℝ) by ring]
  have hM2 : C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) ≤ 2 * C * P := by
    have h1 : ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) ≤ ((2 : ℝ) ^ ((ℓ : ℝ) + 1)) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) hX2leR (by linarith)
    have h1' : ((2 : ℝ) ^ ((ℓ : ℝ) + 1)) ^ (1 - δ) = (2 : ℝ) ^ (((ℓ : ℝ) + 1) * (1 - δ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1'] at h1
    have h2 : (2 : ℝ) ^ (((ℓ : ℝ) + 1) * (1 - δ)) ≤ 2 * P := by
      have h3 : (2 : ℝ) ^ (((ℓ : ℝ) + 1) * (1 - δ)) = P * (2 : ℝ) ^ (1 - δ) := by
        dsimp only [P]
        rw [← Real.rpow_add (by norm_num),
          show ((ℓ : ℝ) + 1) * (1 - δ) = (ℓ : ℝ) * (1 - δ) + (1 - δ) by ring]
      rw [h3]
      have h4 : (2 : ℝ) ^ (1 - δ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show (1 - δ) ≤ 1 by linarith)
        simpa using this
      nlinarith
    nlinarith
  have hM1 : C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) ≤ 2 * C * P := by
    have h1 : ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) ≤ ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX1le) (by linarith)
    nlinarith
  have hJ2le : J ^ 2 ≤ 1 := by
    have h1 : J ^ 2 = 6561 / (4096 * (ℓ : ℝ) ^ 4) := by rw [hJ]; ring
    rw [h1]
    have hℓ4 : (256 : ℝ) ^ 4 ≤ (ℓ : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hℓR 4
    have h3 : (0 : ℝ) < 4096 * (ℓ : ℝ) ^ 4 := by positivity
    rw [div_le_one h3]
    linarith
  have hJ2 : J ^ 2 / 192 = 6561 / (786432 * (ℓ : ℝ) ^ 4) := by rw [hJ]; ring
  have hrel : P * D * (6561 / (786432 * (ℓ : ℝ) ^ 4)) ≤ (5 / 2) * C * P + P := by
    have hL : P * D * (6561 / (786432 * (ℓ : ℝ) ^ 4)) ≤ ((X2 ℓ : ℕ) : ℝ) * (J ^ 2 / 192) := by
      rw [hJ2, ← hPD]
      exact mul_le_mul_of_nonneg_right hX2geR (by positivity)
    linarith
  have hD1 : D * (6561 / (786432 * (ℓ : ℝ) ^ 4)) ≤ (5 / 2) * C + 1 := by
    have h1 : P * (D * (6561 / (786432 * (ℓ : ℝ) ^ 4))) ≤ P * ((5 / 2) * C + 1) := by linarith
    exact le_of_mul_le_mul_left h1 hPpos
  have hD2 : D ≤ K * (ℓ : ℝ) ^ 4 := by
    have hc : 0 < 6561 / (786432 * (ℓ : ℝ) ^ 4) := by positivity
    have h1 := (le_div_iff₀ hc).mpr hD1
    have h2 : ((5 / 2) * C + 1) / (6561 / (786432 * (ℓ : ℝ) ^ 4)) =
        ((5 / 2) * C + 1) * (786432 * (ℓ : ℝ) ^ 4) / 6561 := by
      field_simp
    rw [h2] at h1
    have h5 : ((5 / 2) * C + 1) * 786432 / 6561 ≤ 300 * C + 120 := by nlinarith
    have h6 : 0 ≤ (ℓ : ℝ) ^ 4 := by positivity
    have h4 : ((5 / 2) * C + 1) * (786432 * (ℓ : ℝ) ^ 4) / 6561 ≤ (300 * C + 120) * (ℓ : ℝ) ^ 4 := by
      calc ((5 / 2) * C + 1) * (786432 * (ℓ : ℝ) ^ 4) / 6561
          = (((5 / 2) * C + 1) * 786432 / 6561) * (ℓ : ℝ) ^ 4 := by ring
        _ ≤ (300 * C + 120) * (ℓ : ℝ) ^ 4 := mul_le_mul_of_nonneg_right h5 h6
    rw [hK]
    linarith
  have hβD : D = ((2 : ℝ) ^ δ) ^ ℓ := by
    dsimp only [D]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  linarith

theorem not_Claim : ¬ Claim := by
  rintro ⟨δ, C, hδ0, hδ1, hC, T, hT⟩
  have hβ : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ0
  obtain ⟨ℓ, hℓp, hℓM, hℓgrow⟩ :=
    exists_prime_pow_gt hβ (K := 300 * C + 120) (by linarith) (max (max 256 T) 16)
  have hℓ256 : 256 ≤ ℓ := le_trans (le_max_left 256 T) (le_trans (le_max_left _ _) hℓM)
  have hℓT : T ≤ ℓ := le_trans (le_max_right 256 T) (le_trans (le_max_left _ _) hℓM)
  have hℓR : (256 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ256
  have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have h2ℓ : 4 ≤ 2 ^ ℓ := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (show 2 ≤ ℓ by omega)
    norm_num at h
    exact h
  have hX2 : X2 ℓ = X1 ℓ + 1 := by unfold X1 X2; rw [hpow]; omega
  have hX1ge : 2 ^ ℓ ≤ X1 ℓ := by unfold X1; rw [hpow]; omega
  have hX2ge : 2 ^ ℓ ≤ X2 ℓ := by unfold X2; rw [hpow]; omega
  have hX1le : X1 ℓ ≤ 2 ^ (ℓ + 1) := by unfold X1; exact Nat.sub_le _ _
  have hX2le : X2 ℓ ≤ 2 ^ (ℓ + 1) := by unfold X2; exact Nat.sub_le _ _
  have hℓ2 : ℓ ≤ 2 ^ ℓ := Nat.le_of_lt Nat.lt_two_pow_self
  have hT1 : T ≤ X1 ℓ := le_trans (le_trans hℓT hℓ2) hX1ge
  have hT2 : T ≤ X2 ℓ := le_trans (le_trans hℓT hℓ2) hX2ge
  have h14 : 14 ≤ X2 ℓ := le_trans (le_trans (by decide : 14 ≤ 2 ^ 8)
    (pow_le_pow_right₀ (by norm_num) (by omega : 8 ≤ ℓ))) hX2ge
  have hm1 : ∑ n ∈ targets (X1 ℓ),
      (series ℓ n - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)) ^ 2 ≤
      C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    have h := hT (X1 ℓ) hT1
    unfold moment at h
    rwa [log_X1 (by omega)] at h
  have hm2 : ∑ n ∈ targets (X2 ℓ),
      (series (ℓ + 1) n - (count (X2 ℓ) n : ℝ) / scale (X2 ℓ)) ^ 2 ≤
      C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    have h := hT (X2 ℓ) hT2
    unfold moment at h
    rwa [log_X2 (by omega)] at h
  let ε1 : ℕ → ℝ := fun n => series ℓ n - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)
  let ε2 : ℕ → ℝ := fun n => series (ℓ + 1) n - (count (X2 ℓ) n : ℝ) / scale (X2 ℓ)
  let J : ℝ := 81 / (64 * (ℓ : ℝ) ^ 2)
  have hJpos : 0 < J := by positivity
  have hcard := band_card_diff (ℓ := ℓ) (by omega)
  have hlow := band_lower (ℓ := ℓ) (by omega)
  have hlow1 : 2 ^ (ℓ / 2) ≤ (band (X1 ℓ)).card :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hlow.1
  have hlow2 : 2 ^ (ℓ / 2) ≤ (band (X2 ℓ)).card :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) hlow.2
  have hkey : ∀ n : ℕ, |ε1 n| ≤ J / 4 → J ^ 2 / 4 ≤ ε2 n ^ 2 := by
    intro n hn
    have hJ : J ≤ |series (ℓ + 1) n - series ℓ n| := by
      simpa [J] using abs_series_jump_prime (ℓ := ℓ) (n := n) (by omega) hℓp
    have hb : |(count (X2 ℓ) n : ℝ) / scale (X2 ℓ) - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)| ≤ J / 4 := by
      have h := abs_b_diff (ℓ := ℓ) (n := n) hℓ256 hcard (count_diff (ℓ := ℓ) (n := n) (by omega))
        hlow1 hlow2 (nat_le_two_pow hℓ256)
      simpa [J] using h
    have htri : |series (ℓ + 1) n - series ℓ n| ≤
        |ε2 n| + |ε1 n| + |(count (X2 ℓ) n : ℝ) / scale (X2 ℓ) - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)| := by
      have h1 : series (ℓ + 1) n - series ℓ n = ε2 n - ε1 n +
          ((count (X2 ℓ) n : ℝ) / scale (X2 ℓ) - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ)) := by
        dsimp only [ε1, ε2]; ring
      rw [h1]
      have h2 := abs_add_le (ε2 n - ε1 n)
        ((count (X2 ℓ) n : ℝ) / scale (X2 ℓ) - (count (X1 ℓ) n : ℝ) / scale (X1 ℓ))
      have h3 := abs_sub_le (ε2 n) 0 (ε1 n)
      simp only [sub_zero, zero_sub, abs_neg] at h3
      linarith
    have h4 : J / 2 ≤ |ε2 n| := by linarith
    have h5 : (J / 2) ^ 2 ≤ |ε2 n| ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    rw [sq_abs] at h5
    linarith
  have hm1' : ∑ n ∈ targets (X1 ℓ), ε1 n ^ 2 ≤ C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    simpa [ε1] using hm1
  have hm2' : ∑ n ∈ targets (X2 ℓ), ε2 n ^ 2 ≤ C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    simpa [ε2] using hm2
  let p : ℕ → Prop := fun n => |ε1 n| ≤ J / 4
  let S1 := targets (X1 ℓ)
  let S2 := targets (X2 ℓ)
  let Good := S2.filter p
  let Bad2 := S2.filter (fun n => ¬ p n)
  let Bad := S1.filter (fun n => ¬ p n)
  have hsplit : Good.card + Bad2.card = S2.card :=
    Finset.card_filter_add_card_filter_not p (s := S2)
  have hbad2sub : Bad2 ⊆ Bad ∪ ({2 * X1 ℓ + 1, 2 * X1 ℓ + 2} : Finset ℕ) := by
    intro n hn
    have hn2 : n ∈ S2 := (Finset.mem_filter.mp hn).1
    have hnp : ¬ p n := (Finset.mem_filter.mp hn).2
    by_cases h1 : n ∈ S1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hnp⟩)
    · have hn2' := Finset.mem_filter.mp hn2
      have hn2'' := Finset.mem_Icc.mp hn2'.1
      have hnS1 : X1 ℓ ≤ n := by omega
      have hgt : 2 * X1 ℓ < n := by
        by_contra hle
        have hle' : n ≤ 2 * X1 ℓ := Nat.le_of_not_lt hle
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnS1, hle'⟩, hn2'.2⟩)
      have hle : n ≤ 2 * X1 ℓ + 2 := by omega
      exact Finset.mem_union_right Bad (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)
  have hbad2card : (Bad2.card : ℝ) ≤ (Bad.card : ℝ) + 2 := by
    have h := Finset.card_le_card hbad2sub
    have h2 := Finset.card_union_le Bad ({2 * X1 ℓ + 1, 2 * X1 ℓ + 2} : Finset ℕ)
    have h3 : ({2 * X1 ℓ + 1, 2 * X1 ℓ + 2} : Finset ℕ).card ≤ 2 := by
      have h := Finset.card_insert_le (2 * X1 ℓ + 1) ({2 * X1 ℓ + 2} : Finset ℕ)
      rw [Finset.card_singleton] at h
      omega
    have h4 : Bad2.card ≤ Bad.card + 2 := by omega
    exact_mod_cast h4
  have hG0 : (Good.card : ℝ) * (J ^ 2 / 4) ≤ C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    refine le_trans (card_mul_le_sum Good (fun n => ε2 n ^ 2) (J ^ 2 / 4) ?_) ?_
    · intro n hn
      exact hkey n (Finset.mem_filter.mp hn).2
    · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) hm2'
  have hB0 : (Bad.card : ℝ) * (J ^ 2 / 16) ≤ C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) := by
    refine le_trans (card_mul_le_sum Bad (fun n => ε1 n ^ 2) (J ^ 2 / 16) ?_) ?_
    · intro n hn
      have hnp : ¬ p n := (Finset.mem_filter.mp hn).2
      have h1 : J / 4 < |ε1 n| := lt_of_not_ge hnp
      have h2 : (J / 4) ^ 2 ≤ |ε1 n| ^ 2 := pow_le_pow_left₀ (by linarith) h1.le 2
      rw [sq_abs] at h2
      linarith
    · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) hm1'
  have hmain : ((X2 ℓ : ℕ) : ℝ) * (J ^ 2 / 192) ≤
      C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) / 4 + C * ((X1 ℓ : ℕ) : ℝ) ^ (1 - δ) + J ^ 2 / 8 := by
    have hpos : 0 < J ^ 2 / 16 := by positivity
    have hS : ((X2 ℓ : ℕ) : ℝ) / 12 ≤ (Good.card : ℝ) + (Bad2.card : ℝ) := by
      have h := targets_card_lower (X := X2 ℓ) h14
      have hcast : ((Good.card : ℕ) : ℝ) + ((Bad2.card : ℕ) : ℝ) = ((S2.card : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      linarith
    have h1 := mul_le_mul_of_nonneg_right hS hpos.le
    have h2 := mul_le_mul_of_nonneg_right hbad2card hpos.le
    have hG : (Good.card : ℝ) * (J ^ 2 / 16) ≤ C * ((X2 ℓ : ℕ) : ℝ) ^ (1 - δ) / 4 := by
      have : (Good.card : ℝ) * (J ^ 2 / 16) = (Good.card * (J ^ 2 / 4)) / 4 := by ring
      linarith
    have hX : ((X2 ℓ : ℕ) : ℝ) / 12 * (J ^ 2 / 16) = ((X2 ℓ : ℕ) : ℝ) * (J ^ 2 / 192) := by ring
    linarith
  exact tail_of_main hδ0 hδ1 hC rfl rfl hX2le hX2ge (by omega) hℓR hmain hℓgrow

end Refute4aecd5

theorem refutation_main : ¬ (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - ↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card / ↑x3) / ((1 : ℝ) - (1 : ℝ) / ↑x3) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + ↑(x3 x6).card) / (↑x6 + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - ↑(x4 x7 x8) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, (x1 (Nat.log (2 : ℕ) (x11 + (2 : ℕ))) x13 - ↑(x4 x11 x13) / x6 x11) ^ (2 : ℕ) ≤ x9 * ↑x11 ^ ((1 : ℝ) - x8)) := by
  intro h
  change Refute4aecd5.Claim at h
  exact Refute4aecd5.not_Claim h

open Refute4aecd5 Floor in
theorem Conjectures.Cuts.Refuteaea40cc62964df38a387dd67 : ¬ (have x1 : ℕ → ℕ → ℝ := fun (x1 x2 : ℕ) => (27 / 2 : ℝ) * ∏ x3 ∈ Finset.Ico (5 : ℕ) x1 with Nat.Prime x3, ((1 : ℝ) - ↑[(0 : ℕ), x3 - (2 : ℕ), x2 % x3, (x2 + (2 : ℕ)) % x3].toFinset.card / ↑x3) / ((1 : ℝ) - (1 : ℝ) / ↑x3) ^ (4 : ℕ); let x2 : ℕ → Prop := fun (x2 : ℕ) => Nat.Prime x2 ∧ (x2 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ Finset.Icc (1 : ℕ) x3 | (2 : ℕ) * x3 ≤ x4 ^ (2 : ℕ) ∧ x4 ^ (3 : ℕ) ≤ x3 ^ (2 : ℕ)}; have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x3 x4 | x6 ≤ x5 ∧ x2 x6 ∧ x2 (x5 - x6)}.card; have x5 : ℕ → Finset ℕ := fun (x5 : ℕ) => {x6 ∈ Finset.Icc x5 ((2 : ℕ) * x5) | x6 % (6 : ℕ) = (4 : ℕ)}; have x6 : ℕ → ℝ := fun (x6 : ℕ) => ((1 : ℝ) + ↑(x3 x6).card) / (↑x6 + (1 : ℝ)) ^ (1 / 32 : ℝ); have x7 : ℕ → ℕ → ℝ := fun (x7 x8 : ℕ) => Max.max (0 : ℝ) (x1 (Nat.log (2 : ℕ) (x7 + (2 : ℕ))) x8 - ↑(x4 x7 x8) / x6 x7); ∃ (x8 : ℝ) (x9 : ℝ), (0 : ℝ) < x8 ∧ x8 < (1 : ℝ) ∧ (0 : ℝ) < x9 ∧ ∃ (x10 : ℕ), ∀ (x11 : ℕ), x10 ≤ x11 → ∑ x13 ∈ x5 x11, (x1 (Nat.log (2 : ℕ) (x11 + (2 : ℕ))) x13 - ↑(x4 x11 x13) / x6 x11) ^ (2 : ℕ) ≤ x9 * ↑x11 ^ ((1 : ℝ) - x8)) := by
  first
  | exact refutation_main
