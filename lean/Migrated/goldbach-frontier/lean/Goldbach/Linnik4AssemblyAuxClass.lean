import Goldbach.Linnik4PairsAuxBound

/-!
# Module 4H, part 4: class-restricted model correlations in additive form

The additive (target) form of 4P's `Linnik4PairsAuxClass`, for a target `n` and the summands
`m ∈ (lo, hi]`, `hi < n`, in a class `x` mod 3 with `x` and `n - x` units:

* `class_count_add`: `#{m : m ≡ x (3), d₁ ∣ m, d₂ ∣ n - m} = (hi - lo) g3(d₁, d₂, n) + θ`, `|θ| ≤ 1`;
* `model_model_add`: `Σ g(m) g(n - m) = (hi - lo) S3(n)/3 + O(W₁²)`;
* `lam_model_add`: `Σ Λ(m) g(n - m) = (hi - lo) sing R (3n)/2 + O(W₁ √x L²)` (GRH at modulus `3d`);
* `S3_sub_le`, `sing_sub_S3_le`: `S3/3` and `sing R (3n)/2` are within `M d(3n)/(R/3+1)^{1/4}` of
  `2 C₂ localMass3 n` resp. of each other (`T3_approx`);
* `divisor_small'`: that error is `o(1)` at `R = Q₂ X` uniformly in `n ≤ 2N`.
-/

namespace Goldbach

open Finset Filter Linnik Linnik4 ModelCount Linnik4Pairs
open scoped Classical

noncomputable section

namespace Linnik4Assembly

local notation "Λv" => ArithmeticFunction.vonMangoldt

/-- Summands of a class in `(lo, hi]`. -/
def clsI (lo hi x : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun m => m % 3 = x)

lemma dvd_sub_iff_modEq {d m n : ℕ} (hmn : m ≤ n) : d ∣ n - m ↔ m ≡ n [MOD d] :=
  (Nat.modEq_iff_dvd' hmn).symm

theorem class_count_add (lo hi n x d1 d2 : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxn : (n + 3 - x) % 3 ≠ 0) (hhi : hi < n) (hlh : lo ≤ hi) (h1 : 0 < d1) (h2 : 0 < d2) :
    |((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ) -
      ((hi : ℝ) - lo) * g3 d1 d2 n| ≤ 1 := by
  unfold g3
  by_cases h3 : 3 ∣ d1 ∨ 3 ∣ d2
  · rw [if_pos h3, mul_zero, sub_zero]
    have hE : (clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun m hm hdm => ?_
      have hm' := mem_filter.mp hm
      have hmI := mem_Ioc.mp hm'.1
      have hmx := hm'.2
      rcases h3 with h | h
      · have := h.trans hdm.1; omega
      · have := h.trans hdm.2; omega
    rw [hE]; simp
  rw [if_neg h3]
  push Not at h3
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3.2 x n
  have hset : (clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m) =
      {m ∈ Ioc lo hi | m ≡ 0 [MOD d1] ∧ m ≡ r [MOD 3 * d2]} := by
    ext m
    simp only [clsI, mem_filter, mem_Ioc, Nat.modEq_zero_iff_dvd, hk, mod3_iff hx3]
    constructor
    · rintro ⟨⟨⟨hm1, hm2⟩, hmx⟩, hd1, hd2⟩
      exact ⟨⟨hm1, hm2⟩, hd1, hmx, (dvd_sub_iff_modEq (by omega)).mp hd2⟩
    · rintro ⟨⟨hm1, hm2⟩, hd1, hmx, hd2⟩
      exact ⟨⟨⟨hm1, hm2⟩, hmx⟩, hd1, (dvd_sub_iff_modEq (by omega)).mpr hd2⟩
  rw [hset]
  have hb := card_pair_bound lo hi d1 (3 * d2) r h1 (by omega) hlh
  have hg : Nat.gcd d1 (3 * d2) = Nat.gcd d1 d2 :=
    Nat.Coprime.gcd_mul_left_cancel_right d2 (not_three_coprime h3.1).symm
  have hdiv : Nat.gcd d1 d2 ∣ r ↔ Nat.gcd d1 d2 ∣ n := hrd.dvd_iff (Nat.gcd_dvd_right d1 d2)
  have hgt : gterm d1 (3 * d2) r = gterm d1 d2 n / 3 := by
    unfold gterm
    rw [hg]
    by_cases hgc : Nat.gcd d1 d2 ∣ n
    · rw [if_pos (hdiv.mpr hgc), if_pos hgc]; push_cast; field_simp
    · rw [if_neg (fun h => hgc (hdiv.mp h)), if_neg hgc]; simp
  rw [hgt] at hb
  exact hb

theorem model_model_add (R lo hi n x : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxn : (n + 3 - x) % 3 ≠ 0) (hhi : hi < n) (hlh : lo ≤ hi) :
    |∑ m ∈ clsI lo hi x, modelR R m * modelR R (n - m) - ((hi : ℝ) - lo) * (S3 R n / 3)| ≤
      weightTotal R ^ 2 := by
  have hexp : ∑ m ∈ clsI lo hi x, modelR R m * modelR R (n - m) =
      ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 *
        ((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ) := by
    simp only [modelR]
    exact pair_expand _ (Icc 1 R) (fun m => m) (fun m => n - m) (modelWeight R)
  rw [hexp, ← sum_g3]
  have h := quad_error (Icc 1 R) (modelWeight R)
    (fun d1 d2 => ((((clsI lo hi x).filter (fun m => d1 ∣ m ∧ d2 ∣ n - m)).card : ℕ) : ℝ))
    (fun d1 d2 => g3 d1 d2 n) ((hi : ℝ) - lo) 1 (fun d1 hd1 d2 hd2 =>
      class_count_add lo hi n x d1 d2 hx3 hx hxn hhi hlh (mem_Icc.mp hd1).1 (mem_Icc.mp hd2).1)
  rw [one_mul] at h
  exact h

theorem lam_model_add (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧
    ∀ X R lo hi n t : ℕ, 3 ≤ X → 3 * R ≤ X → hi ≤ Y X → lo ≤ hi → hi < n → t < 3 →
      t % 3 ≠ 0 → (n + 3 - t) % 3 ≠ 0 →
      |∑ m ∈ clsI lo hi t, Λv m * modelR R (n - m) - ((hi : ℝ) - lo) * (sing R (3 * n) / 2)| ≤
        weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X R lo hi n t hX hR hhiY hlh hhi hx3 hx hxn => ?_⟩
  have hB : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 := by positivity
  have hexp : ∑ m ∈ clsI lo hi t, Λv m * modelR R (n - m) =
      ∑ d ∈ Icc 1 R, modelWeight R d *
        ∑ m ∈ (clsI lo hi t).filter (fun m => d ∣ n - m), Λv m := by
    simp only [modelR, sum_filter, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun m _ => by split_ifs <;> ring
  rw [hexp, ← sum_delta3]
  refine weighted_sum_error R _ _ _ _ fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hdR : d ≤ R := (mem_Icc.mp hd).2
  by_cases h3 : 3 ∣ d
  · have hE : (clsI lo hi t).filter (fun m => d ∣ n - m) = ∅ := by
      refine filter_eq_empty_iff.mpr fun m hm hdm => ?_
      have hm' := mem_filter.mp hm
      have hmI := mem_Ioc.mp hm'.1
      have hmx := hm'.2
      have := h3.trans hdm
      omega
    have hδ : delta3 n d = 0 := by
      unfold delta3
      rw [if_neg]
      intro hcop
      have := Nat.Coprime.coprime_dvd_left h3 hcop
      exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 n) this) (by norm_num)
    rw [hE, hδ, sum_empty]; simpa using hB
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 t n
  have hset : (clsI lo hi t).filter (fun m => d ∣ n - m) =
      (Ioc lo hi).filter (fun m => m ≡ r [MOD 3 * d]) := by
    ext m
    simp only [clsI, mem_filter, mem_Ioc, hk, mod3_iff hx3]
    constructor
    · rintro ⟨⟨⟨hm1, hm2⟩, hmx⟩, hdm⟩
      exact ⟨⟨hm1, hm2⟩, hmx, (dvd_sub_iff_modEq (by omega)).mp hdm⟩
    · rintro ⟨⟨hm1, hm2⟩, hmx, hdm⟩
      exact ⟨⟨⟨hm1, hm2⟩, hmx⟩, (dvd_sub_iff_modEq (by omega)).mpr hdm⟩
  rw [hset, ← re_classSum]
  have hp := hprime X (3 * d) r lo hi hX (by omega) (by omega) hlh hhiY
  rw [dens_crt hd0 h3 hx hr3 hrd Iff.rfl] at hp
  have hcc : ((hi - lo : ℕ) : ℂ) * ((delta3 n d : ℝ) : ℂ) =
      (((((hi : ℝ) - lo) * delta3 n d) : ℝ) : ℂ) := by
    push_cast [Nat.cast_sub hlh]; ring
  rw [hcc] at hp
  exact (abs_re_sub_le _ _).trans hp

/-! ## The truncated series against `2 C₂ localMass3 n` -/

lemma series_three_mul {n : ℕ} (hn : 0 < n) (he : Even n) :
    series (3 * n) = 4 * C₂ * localMass3 n := by
  unfold series
  rw [if_pos ⟨by omega, he.mul_left 3⟩, localMass_three_mul (by omega)]
  ring

lemma rpow_quarter_mono {R : ℕ} :
    (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ ((R : ℝ) + 1) ^ (1/4 : ℝ) := by
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have : ((R / 3 : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.div_le_self R 3
  linarith

/-- Both `T3 R n` and `T3 (R/3) n` are within `τ` of `(2/3) 𝔖(3n)`. -/
lemma T3_both (twin : lk_twin) : ∃ M : ℝ, 0 < M ∧ ∀ n R : ℕ, 0 < n → Even n →
    |T3 R n - 2 / 3 * series (3 * n)| ≤
        M * ((3 * n).divisors.card : ℝ) / (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ∧
    |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤
        M * ((3 * n).divisors.card : ℝ) / (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by
  obtain ⟨M, hM, hT⟩ := T3_approx twin
  refine ⟨M, hM, fun n R hn he => ⟨?_, ?_⟩⟩
  · have h := hT n R hn he
    have hu : 0 < (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
    rw [le_div_iff₀ hu]
    calc |T3 R n - 2 / 3 * series (3 * n)| * (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
        ≤ |T3 R n - 2 / 3 * series (3 * n)| * ((R : ℝ) + 1) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left rpow_quarter_mono (abs_nonneg _)
      _ ≤ _ := h
  · have h := hT n (R / 3) hn he
    have hu : 0 < (((R / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
    rw [le_div_iff₀ hu]
    exact h

lemma S3_sub_le {τ : ℝ} {R n : ℕ} (hn : 0 < n) (he : Even n)
    (h1 : |T3 R n - 2 / 3 * series (3 * n)| ≤ τ) (h2 : |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤ τ) :
    |S3 R n / 3 - 2 * C₂ * localMass3 n| ≤ τ := by
  rw [S3_eq]
  have hs := series_three_mul hn he
  have e : (T3 R n + 5 / 4 * T3 (R / 3) n) / 3 - 2 * C₂ * localMass3 n =
      (T3 R n - 2 / 3 * series (3 * n)) / 3 + 5 / 12 * (T3 (R / 3) n - 2 / 3 * series (3 * n)) := by
    rw [hs]; ring
  rw [e]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith

lemma sing_sub_S3_le {τ : ℝ} {R n : ℕ}
    (h1 : |T3 R n - 2 / 3 * series (3 * n)| ≤ τ) (h2 : |T3 (R / 3) n - 2 / 3 * series (3 * n)| ≤ τ) :
    |sing R (3 * n) / 2 - S3 R n / 3| ≤ τ := by
  rw [S3_eq, sing_three]
  have e : (T3 R n + T3 (R / 3) n / 2) / 2 - (T3 R n + 5 / 4 * T3 (R / 3) n) / 3 =
      ((T3 R n - 2 / 3 * series (3 * n)) - (T3 (R / 3) n - 2 / 3 * series (3 * n))) / 6 := by
    ring
  rw [e]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith

/-- The divisor function against `(Q₂/3 + 1)^{1/4}`, uniformly for `c ≤ 2N`. -/
lemma divisor_small' (M : ℝ) {η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℕ, 0 < c → c ≤ 2 * Y X →
      M * ((3 * c).divisors.card : ℝ) ≤ η * ((((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  let B : ℝ := 729 * 12 * A * (M / η) ^ 24
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B] with X hX hXB
  intro c hc hcY
  have hx1 := PowerSavingShell.one_le_x hX
  set d : ℝ := ((3 * c).divisors.card : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set u3 := (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
  have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
  have hu4 : x X ^ beta4 / 3 ≤ u3 ^ 4 := by
    rw [quarter_pow (by positivity)]
    have h3 : (Q₂ X : ℝ) ≤ 3 * ((Q₂ X / 3 : ℕ) : ℝ) + 2 := by
      have : Q₂ X ≤ 3 * (Q₂ X / 3) + 2 := by omega
      exact_mod_cast this
    have := lt_Q₂_add_one X
    linarith
  have hd24 : d ^ 24 ≤ 12 * A * x X := by
    have h := hdiv (3 * c) (by omega)
    have hc' : ((3 * c : ℕ) : ℝ) ≤ 12 * x X := by
      have : 3 * c ≤ 12 * X := by unfold Y at hcY; omega
      have h' : ((3 * c : ℕ) : ℝ) ≤ ((12 * X : ℕ) : ℝ) := by exact_mod_cast this
      simpa [x] using h'
    nlinarith
  have hx6 : x X ^ 2 ≤ (x X ^ beta4) ^ 6 := by
    rw [← Real.rpow_natCast (x X ^ beta4), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (x X)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hxB : B ≤ x X := hXB
  have h6 : (M * d) ^ 24 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
    have hη24 : 0 < η ^ 24 := by positivity
    have e1 : (M * d) ^ 24 = M ^ 24 * d ^ 24 := by ring
    have e2 : (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 = η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by ring
    rw [e1, e2]
    have hMη : M ^ 24 = η ^ 24 * (M / η) ^ 24 := by field_simp
    have hB' : 729 * 12 * A * (M / η) ^ 24 ≤ x X := hxB
    have hx0 : 0 ≤ x X := by linarith
    calc M ^ 24 * d ^ 24 ≤ M ^ 24 * (12 * A * x X) := by gcongr
      _ = η ^ 24 * (12 * A * (M / η) ^ 24 * x X) := by rw [hMη]; ring
      _ ≤ η ^ 24 * (x X * x X / 729) := by
        apply mul_le_mul_of_nonneg_left _ hη24.le
        nlinarith
      _ ≤ η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by
        have : x X * x X = x X ^ 2 := by ring
        rw [this, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hη24.le
        linarith
  have h4 : (M * d) ^ 4 ≤ (η * u3) ^ 4 := by
    have hpos : 0 ≤ η ^ 4 * (x X ^ beta4 / 3) := by positivity
    have h' : (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := by
      have h6' : ((M * d) ^ 4) ^ 6 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
        rw [← pow_mul]; exact h6
      exact (pow_le_pow_iff_left₀ (pow_nonneg (by positivity) 4) hpos
        (by norm_num : (6 : ℕ) ≠ 0)).mp h6'
    calc (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := h'
      _ ≤ η ^ 4 * u3 ^ 4 := by gcongr
      _ = (η * u3) ^ 4 := by ring
  exact le_of_pow4_le (by positivity) (by positivity) h4

/-- The truncation error `τ = M d(3n)/(Q₂/3 + 1)^{1/4}` is at most `η`, uniformly in `n ≤ 2N`. -/
lemma tau_small (twin : lk_twin) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 2 * Y X → Even n →
      |T3 (Q₂ X) n - 2 / 3 * series (3 * n)| ≤ η ∧
      |T3 (Q₂ X / 3) n - 2 / 3 * series (3 * n)| ≤ η := by
  obtain ⟨M, hM, hT⟩ := T3_both twin
  filter_upwards [divisor_small' M hM hη] with X hX
  intro n hn hn2 he
  have hu : 0 < (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := by positivity
  have hd := hX n hn hn2
  have hτ : M * ((3 * n).divisors.card : ℝ) / (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ η := by
    rw [div_le_iff₀ hu]; exact hd
  obtain ⟨h1, h2⟩ := hT n (Q₂ X) hn he
  exact ⟨h1.trans hτ, h2.trans hτ⟩

end Linnik4Assembly
end
end Goldbach
