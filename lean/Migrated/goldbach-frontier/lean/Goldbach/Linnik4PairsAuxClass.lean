import Goldbach.Linnik4PairsAuxRam
import Goldbach.LinnikPairsAuxOverlap

/-!
# Module 4P · correlations restricted to a class mod 3

For a class `x` mod 3 with `x` and `x + c` units, and the model `g_R` at an arbitrary cutoff
(with `3R ≤ X`, so that the moduli `3d` of the prime class sums are at most `X`):

* `class_count`: `#{k ≤ M : k ≡ x (3), d₁ ∣ k, d₂ ∣ k + c} = M·g3 + θ`, `|θ| ≤ 1`;
* `model_model_class`: `Σ_{k ≡ x} g(k) g(k+c) = (N - c) S3(c)/3 + O(W₁²)`;
* `lam_model_class`, `model_lam_class`: `Σ_{k ≡ x} Λ(k) g(k+c)` and `Σ_{k ≡ x} g(k) Λ(k+c)` are
  `(N - c) sing R (3c)/2 + O(W₁ √x L²)` (GRH, modulus `3d`; the main term is the identity
  `sing_coprime`, so no truncated density is needed);
* `lam_lam_class`: the class-restricted pair bound from `PairBound3`;
* `lam_sq_class`: `Σ_{k ≡ x} Λ(k)² ≤ log N (N/2 + O(√x L²))`.
-/

namespace Goldbach

open Finset Linnik Linnik4 ModelCount
open scoped Classical

noncomputable section

namespace Linnik4Pairs

local notation "Λv" => ArithmeticFunction.vonMangoldt

/-- The class `x` mod 3 in `[1, M]`. -/
def cls3 (M x : ℕ) : Finset ℕ := (Icc 1 M).filter (fun k => k % 3 = x)

/-- `gcd(d₁,d₂)[gcd ∣ c]/(3 d₁ d₂)` if `3 ∤ d₁ d₂`, else `0`. -/
def g3 (d1 d2 c : ℕ) : ℝ := if 3 ∣ d1 ∨ 3 ∣ d2 then 0 else gterm d1 d2 c / 3

lemma dvd_add_iff_modEq {d k c : ℕ} (hd : 0 < d) : d ∣ k + c ↔ k ≡ d * c - c [MOD d] := by
  have hle : c ≤ d * c := Nat.le_mul_of_pos_left c hd
  have hz : d * c ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d c)
  constructor
  · intro h
    have e1 : k + c ≡ (d * c - c) + c [MOD d] := by
      rw [Nat.sub_add_cancel hle]
      exact (Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm
    exact Nat.ModEq.add_right_cancel' c e1
  · intro h
    have e1 : k + c ≡ (d * c - c) + c [MOD d] := Nat.ModEq.add_right c h
    rw [Nat.sub_add_cancel hle] at e1
    exact Nat.modEq_zero_iff_dvd.mp (e1.trans hz)

lemma crt3 {d : ℕ} (hd : ¬ 3 ∣ d) (a b : ℕ) : ∃ r : ℕ, r ≡ a [MOD 3] ∧ r ≡ b [MOD d] ∧
    ∀ k, (k ≡ r [MOD 3 * d] ↔ k ≡ a [MOD 3] ∧ k ≡ b [MOD d]) := by
  have hc : Nat.Coprime 3 d := (not_three_coprime hd).symm
  obtain ⟨r, hr3, hrd⟩ := Nat.chineseRemainder hc a b
  refine ⟨r, hr3, hrd, fun k => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h => ⟨h.1.trans hr3, h.2.trans hrd⟩,
    fun h => ⟨h.1.trans hr3.symm, h.2.trans hrd.symm⟩⟩

lemma mod3_iff {k x : ℕ} (hx : x < 3) : k ≡ x [MOD 3] ↔ k % 3 = x := by
  unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hx]

lemma coprime_three_of {x : ℕ} (hx : x % 3 ≠ 0) : x.Coprime 3 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

lemma coprime_sub_mul {d c : ℕ} (hd : 0 < d) : (d * c - c).Coprime d ↔ c.Coprime d := by
  rw [show d * c - c = (d - 1) * c by rw [Nat.sub_one_mul], Nat.coprime_mul_iff_left]
  have h1 : (d - 1).Coprime d := by
    have := (Nat.coprime_add_self_right (m := d - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rwa [show 1 + (d - 1) = d by omega] at this
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩

lemma coprime_of_modEq {r a m : ℕ} (h : r ≡ a [MOD m]) : r.Coprime m ↔ a.Coprime m := by
  unfold Nat.Coprime; rw [h.gcd_eq]

/-! ## Counting -/

theorem class_count (M c x d1 d2 : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0) (hxc : (x + c) % 3 ≠ 0)
    (h1 : 0 < d1) (h2 : 0 < d2) :
    |(((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℝ) - (M : ℝ) * g3 d1 d2 c| ≤ 1 := by
  unfold g3
  by_cases h3 : 3 ∣ d1 ∨ 3 ∣ d2
  · rw [if_pos h3, mul_zero, sub_zero]
    have hE : (cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c) = ∅ := by
      refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
      have hk3 := (mem_filter.mp hk).2
      rcases h3 with h | h
      · have := h.trans hdk.1; omega
      · have := h.trans hdk.2; omega
    rw [hE]; simp
  rw [if_neg h3]
  push Not at h3
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3.2 x (d2 * c - c)
  have hset : (cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c) =
      {k ∈ Ioc 0 M | k ≡ 0 [MOD d1] ∧ k ≡ r [MOD 3 * d2]} := by
    ext k
    simp only [cls3, mem_filter, mem_Icc, mem_Ioc, Nat.modEq_zero_iff_dvd, hk, mod3_iff hx3,
      dvd_add_iff_modEq h2]
    constructor
    · rintro ⟨⟨⟨hk1, hkM⟩, hkx⟩, hd1, hd2⟩; exact ⟨⟨by omega, hkM⟩, hd1, hkx, hd2⟩
    · rintro ⟨⟨hk0, hkM⟩, hd1, hkx, hd2⟩; exact ⟨⟨⟨by omega, hkM⟩, hkx⟩, hd1, hd2⟩
  rw [hset]
  have hb := card_pair_bound 0 M d1 (3 * d2) r h1 (by omega) (Nat.zero_le _)
  have hg : Nat.gcd d1 (3 * d2) = Nat.gcd d1 d2 :=
    Nat.Coprime.gcd_mul_left_cancel_right d2 (not_three_coprime h3.1).symm
  have hdiv : Nat.gcd d1 d2 ∣ r ↔ Nat.gcd d1 d2 ∣ c := by
    rw [(hrd.of_dvd (dvd_refl _)).dvd_iff (Nat.gcd_dvd_right d1 d2)]
    exact Nat.dvd_sub_iff_right (Nat.le_mul_of_pos_left c h2)
      (Dvd.dvd.mul_right (Nat.gcd_dvd_right d1 d2) c)
  have hgt : gterm d1 (3 * d2) r = gterm d1 d2 c / 3 := by
    unfold gterm
    rw [hg]
    by_cases hgc : Nat.gcd d1 d2 ∣ c
    · rw [if_pos (hdiv.mpr hgc), if_pos hgc]; push_cast; field_simp
    · rw [if_neg (fun h => hgc (hdiv.mp h)), if_neg hgc]; simp
  rw [hgt, Nat.cast_zero, sub_zero] at hb
  exact hb

/-! ## The model-model correlation -/

lemma sum_g3 (R c : ℕ) :
    ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 * g3 d1 d2 c =
      S3 R c / 3 := by
  unfold S3 D3
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun d1 _ => ?_
  rw [sum_filter]
  by_cases h1 : 3 ∣ d1
  · rw [if_neg (not_not.mpr h1), zero_div]
    exact sum_eq_zero fun d2 _ => by unfold g3; rw [if_pos (Or.inl h1)]; ring
  · rw [if_pos h1, sum_div]
    refine sum_congr rfl fun d2 _ => ?_
    unfold g3
    by_cases h2 : 3 ∣ d2
    · rw [if_pos (Or.inr h2), if_neg (not_not.mpr h2)]; ring
    · rw [if_neg (by tauto), if_pos h2]; ring

theorem model_model_class (R M c x : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxc : (x + c) % 3 ≠ 0) :
    |∑ k ∈ cls3 M x, modelR R k * modelR R (k + c) - (M : ℝ) * (S3 R c / 3)| ≤
      weightTotal R ^ 2 := by
  have hexp : ∑ k ∈ cls3 M x, modelR R k * modelR R (k + c) =
      ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 *
        ((((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℕ) : ℝ) := by
    simp only [modelR]
    exact pair_expand _ (Icc 1 R) (fun k => k) (fun k => k + c) (modelWeight R)
  rw [hexp, ← sum_g3]
  have h := quad_error (Icc 1 R) (modelWeight R)
    (fun d1 d2 => ((((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℕ) : ℝ))
    (fun d1 d2 => g3 d1 d2 c) (M : ℝ) 1 (fun d1 hd1 d2 hd2 =>
      class_count M c x d1 d2 hx3 hx hxc (mem_Icc.mp hd1).1 (mem_Icc.mp hd2).1)
  rw [one_mul] at h
  exact h

/-! ## Prime-model correlations -/

lemma weighted_sum_error (R : ℕ) (E δ : ℕ → ℝ) (A B : ℝ)
    (hE : ∀ d ∈ Icc 1 R, |E d - A * δ d| ≤ B) :
    |∑ d ∈ Icc 1 R, modelWeight R d * E d - A * ∑ d ∈ Icc 1 R, modelWeight R d * δ d| ≤
      weightTotal R * B := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold weightTotal
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [show modelWeight R d * E d - A * (modelWeight R d * δ d) =
    modelWeight R d * (E d - A * δ d) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (hE d hd) (abs_nonneg _)

/-- `δ_d = [(d, 3c) = 1]/(2 φ(d))`: the density of the class mod `3d`. -/
def delta3 (c d : ℕ) : ℝ := if d.Coprime (3 * c) then 1 / (2 * (Nat.totient d : ℝ)) else 0

lemma sum_delta3 (R c : ℕ) :
    ∑ d ∈ Icc 1 R, modelWeight R d * delta3 c d = sing R (3 * c) / 2 := by
  rw [sing_coprime, sum_div]
  refine sum_congr rfl fun d _ => ?_
  unfold delta3
  split_ifs <;> ring

/-- Density of the class of a CRT residue modulo `3d`. -/
lemma dens_crt {d r a b c : ℕ} (hd : 0 < d) (h3 : ¬ 3 ∣ d) (ha : a % 3 ≠ 0)
    (hr3 : r ≡ a [MOD 3]) (hrd : r ≡ b [MOD d]) (hb : b.Coprime d ↔ c.Coprime d) :
    dens (3 * d) r = ((delta3 c d : ℝ) : ℂ) := by
  unfold dens delta3
  have hcop : r.Coprime (3 * d) ↔ d.Coprime (3 * c) := by
    rw [Nat.coprime_mul_iff_right, coprime_of_modEq hr3, coprime_of_modEq hrd, hb,
      Nat.coprime_comm (m := d), Nat.coprime_mul_iff_right]
    have := coprime_three_of ha
    have h3d : d.Coprime 3 := not_three_coprime h3
    tauto
  by_cases hc : d.Coprime (3 * c)
  · rw [if_pos (hcop.mpr hc), if_pos hc, Nat.totient_mul (not_three_coprime h3).symm,
      Nat.totient_prime Nat.prime_three]
    push_cast; ring
  · rw [if_neg (fun h => hc (hcop.mp h)), if_neg hc]; simp

lemma re_classSum (lo hi t r : ℕ) :
    (classSum vM lo hi t r).re = ∑ n ∈ (Ioc lo hi).filter (fun n => n ≡ r [MOD t]), Λv n := by
  unfold classSum
  rw [Complex.re_sum]
  rfl

lemma abs_re_sub_le (z : ℂ) (a : ℝ) : |z.re - a| ≤ ‖z - (a : ℂ)‖ := by
  have := Complex.abs_re_le_norm (z - (a : ℂ))
  simpa using this

theorem lam_model_class (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧
    ∀ X R c t : ℕ, 3 ≤ X → 3 * R ≤ X → c ≤ Y X → t < 3 → t % 3 ≠ 0 → (t + c) % 3 ≠ 0 →
      |∑ k ∈ cls3 (Y X - c) t, Λv k * modelR R (k + c) - ((Y X : ℝ) - c) *
        (sing R (3 * c) / 2)| ≤ weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) ∧
      |∑ k ∈ cls3 (Y X - c) t, modelR R k * Λv (k + c) - ((Y X : ℝ) - c) *
        (sing R (3 * c) / 2)| ≤ weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X R c t hX hR hc hx3 hx hxc => ?_⟩
  have hB : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 := by positivity
  have hcast : (((Y X - c) - 0 : ℕ) : ℝ) = (Y X : ℝ) - c := by
    rw [Nat.sub_zero, Nat.cast_sub hc]
  have hcast' : ((Y X - c : ℕ) : ℝ) = (Y X : ℝ) - c := by rw [Nat.cast_sub hc]
  constructor
  · -- `Σ Λ(k) g(k + c)`
    have hexp : ∑ k ∈ cls3 (Y X - c) t, Λv k * modelR R (k + c) =
        ∑ d ∈ Icc 1 R, modelWeight R d *
          ∑ k ∈ (cls3 (Y X - c) t).filter (fun k => d ∣ k + c), Λv k := by
      simp only [modelR, sum_filter, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hexp, ← sum_delta3]
    refine weighted_sum_error R _ _ _ _ fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : d ≤ R := (mem_Icc.mp hd).2
    by_cases h3 : 3 ∣ d
    · have hE : (cls3 (Y X - c) t).filter (fun k => d ∣ k + c) = ∅ := by
        refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
        have := (mem_filter.mp hk).2
        have := h3.trans hdk
        omega
      have hδ : delta3 c d = 0 := by
        unfold delta3
        rw [if_neg]
        intro hcop
        have := Nat.Coprime.coprime_dvd_left h3 hcop
        exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 c) this) (by norm_num)
      rw [hE, hδ, sum_empty]; simpa using hB
    obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 t (d * c - c)
    have hset : (cls3 (Y X - c) t).filter (fun k => d ∣ k + c) =
        (Ioc 0 (Y X - c)).filter (fun k => k ≡ r [MOD 3 * d]) := by
      ext k
      simp only [cls3, mem_filter, mem_Icc, mem_Ioc, hk, mod3_iff hx3, dvd_add_iff_modEq hd0]
      constructor
      · rintro ⟨⟨⟨hk1, hkM⟩, hkx⟩, hdk⟩; exact ⟨⟨by omega, hkM⟩, hkx, hdk⟩
      · rintro ⟨⟨hk0, hkM⟩, hkx, hdk⟩; exact ⟨⟨⟨by omega, hkM⟩, hkx⟩, hdk⟩
    rw [hset, ← re_classSum]
    have hp := hprime X (3 * d) r 0 (Y X - c) hX (by omega) (by omega) (Nat.zero_le _)
      (Nat.sub_le _ _)
    rw [dens_crt hd0 h3 hx hr3 hrd (coprime_sub_mul hd0)] at hp
    have hcc : ((Y X - c - 0 : ℕ) : ℂ) * ((delta3 c d : ℝ) : ℂ) =
        ((((Y X : ℝ) - c) * delta3 c d : ℝ) : ℂ) := by
      rw [Nat.sub_zero]; push_cast [Nat.cast_sub hc]; ring
    rw [hcc] at hp
    exact (abs_re_sub_le _ _).trans hp
  · -- `Σ g(k) Λ(k + c)`
    have hexp : ∑ k ∈ cls3 (Y X - c) t, modelR R k * Λv (k + c) =
        ∑ d ∈ Icc 1 R, modelWeight R d *
          ∑ k ∈ (cls3 (Y X - c) t).filter (fun k => d ∣ k), Λv (k + c) := by
      simp only [modelR, sum_filter, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hexp, ← sum_delta3]
    refine weighted_sum_error R _ _ _ _ fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : d ≤ R := (mem_Icc.mp hd).2
    by_cases h3 : 3 ∣ d
    · have hE : (cls3 (Y X - c) t).filter (fun k => d ∣ k) = ∅ := by
        refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
        have := (mem_filter.mp hk).2
        have := h3.trans hdk
        omega
      have hδ : delta3 c d = 0 := by
        unfold delta3
        rw [if_neg]
        intro hcop
        have := Nat.Coprime.coprime_dvd_left h3 hcop
        exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 c) this) (by norm_num)
      rw [hE, hδ, sum_empty]; simpa using hB
    obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 (t + c) c
    have hshift : ∀ k, (k + c ≡ r [MOD 3 * d] ↔ k % 3 = t ∧ d ∣ k) := by
      intro k
      rw [hk, ← mod3_iff hx3, ← Nat.modEq_zero_iff_dvd]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.ModEq.add_right_cancel' c h1, Nat.ModEq.add_right_cancel' c (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.ModEq.add_right c h1, by simpa using Nat.ModEq.add_right c h2⟩
    have himg : (Ioc c (Y X)).filter (fun m => m ≡ r [MOD 3 * d]) =
        ((cls3 (Y X - c) t).filter (fun k => d ∣ k)).image (fun k => k + c) := by
      ext m
      simp only [mem_filter, mem_Ioc, mem_image, cls3, mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hmr⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + c := ⟨m - c, by omega⟩
        exact ⟨k, ⟨⟨⟨by omega, by omega⟩, ((hshift k).mp hmr).1⟩, ((hshift k).mp hmr).2⟩, rfl⟩
      · rintro ⟨k, ⟨⟨⟨hk1, hk2⟩, hkx⟩, hdk⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, (hshift k).mpr ⟨hkx, hdk⟩⟩
    rw [← sum_image (s := (cls3 (Y X - c) t).filter (fun k => d ∣ k)) (g := fun k => k + c)
      (f := Λv) (fun a _ b _ hab => Nat.add_right_cancel hab), ← himg, ← re_classSum]
    have hp := hprime X (3 * d) r c (Y X) hX (by omega) (by omega) hc le_rfl
    rw [dens_crt hd0 h3 hxc hr3 hrd Iff.rfl] at hp
    have hcc : ((Y X - c : ℕ) : ℂ) * ((delta3 c d : ℝ) : ℂ) =
        ((((Y X : ℝ) - c) * delta3 c d : ℝ) : ℂ) := by
      push_cast [Nat.cast_sub hc]; ring
    rw [hcc] at hp
    exact (abs_re_sub_le _ _).trans hp

end Linnik4Pairs
end
end Goldbach
