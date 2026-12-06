import Goldbach.DoubleSieve5Defs

/-! Exact integer intervals for the moving size tests on a stopped coordinate. -/

namespace Goldbach.DS5Pieces
open Finset
open scoped Classical
noncomputable section

def exponentBand (d n : ℝ) (bounds : ℝ × ℝ) : Prop :=
  n ^ bounds.1 ≤ d ∧ d < n ^ bounds.2

theorem fixed_band_iff {s k d g h : ℝ} (hs : 0 < s) (hk : 0 < k) (hd : 0 < d)
    (hg : 0 < g) (hh : 0 < h) :
    exponentBand d (s * k) (g, h) ↔ d ^ (1 / h) / k < s ∧ s ≤ d ^ (1 / g) / k := by
  rw [exponentBand]
  simp only [one_div]
  rw [div_lt_iff₀ hk, le_div_iff₀ hk,
    Real.rpow_inv_lt_iff_of_pos hd.le (mul_pos hs hk).le hh,
    Real.le_rpow_inv_iff_of_pos (mul_pos hs hk).le hd.le hg, and_comm]

theorem moving_band_iff {s k u g h : ℝ} (hs : 0 < s) (hk : 0 < k) (hu : 0 < u)
    (hg : g < 1) (hh : h < 1) :
    exponentBand (s * u) (s * k) (g, h) ↔
      (k ^ g / u) ^ (1 / (1 - g)) ≤ s ∧ s < (k ^ h / u) ^ (1 / (1 - h)) := by
  have hg0 : 0 < 1 - g := sub_pos.mpr hg
  have hh0 : 0 < 1 - h := sub_pos.mpr hh
  have hkg : 0 ≤ k ^ g / u := by positivity
  have hkh : 0 ≤ k ^ h / u := by positivity
  simp only [exponentBand, one_div]
  rw [Real.rpow_inv_le_iff_of_pos hkg hs.le hg0,
    Real.lt_rpow_inv_iff_of_pos hs.le hkh hh0, Real.rpow_sub hs, Real.rpow_sub hs,
    Real.rpow_one, div_le_div_iff₀ hu (Real.rpow_pos_of_pos hs _),
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hs _) hu, Real.mul_rpow hs.le hk.le,
    Real.mul_rpow hs.le hk.le, mul_comm (k ^ g) (s ^ g), mul_comm (k ^ h) (s ^ h)]

/-- An order-convex test on the positive integer support is one half-open integer interval. -/
theorem integer_interval_of_convex {Y : ℕ} (P : ℕ → Prop)
    (hconv : ∀ {a b c : ℕ}, 1 ≤ a → c ≤ Y → a ≤ b → b ≤ c → P a → P c → P b) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧
      ∀ s ∈ Icc 1 Y, P s ↔ lo < s ∧ s ≤ hi := by
  let S := (Icc 1 Y).filter P
  by_cases h : S.Nonempty
  · let a := S.min' h
    let c := S.max' h
    have ha := mem_filter.mp (min'_mem S h)
    have hc := mem_filter.mp (max'_mem S h)
    refine ⟨a - 1, c, by have := (mem_Icc.mp ha.1).2; omega, (mem_Icc.mp hc.1).2, ?_⟩
    intro s hs
    constructor
    · intro hp
      have hsS : s ∈ S := mem_filter.mpr ⟨hs, hp⟩
      have := min'_le S s hsS
      have := (mem_Icc.mp ha.1).1
      exact ⟨by omega, le_max' S s hsS⟩
    · rintro ⟨hlo, hhi⟩
      exact hconv (mem_Icc.mp ha.1).1 (mem_Icc.mp hc.1).2 (by omega) hhi ha.2 hc.2
  · refine ⟨0, 0, by omega, by omega, fun s hs => ?_⟩
    have hs0 := (mem_Icc.mp hs).1
    refine ⟨fun hp => (h ⟨s, mem_filter.mpr ⟨hs, hp⟩⟩).elim, fun h' => by omega⟩

/-- Missing bands impose no restriction, including when the corresponding cofactor is one. -/
def optionalBand (d n : ℝ) (band : Option (ℝ × ℝ)) : Prop :=
  ∀ bounds ∈ band, exponentBand d n bounds

private theorem fixed_bands_convex {a b c : ℕ} {k d : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hk : 0 < k) (hd : 0 < d) (band : Option (ℝ × ℝ))
    (hband : ∀ g ∈ band, 0 < g.1 ∧ 0 < g.2)
    (h₁ : optionalBand d (a * k) band) (h₂ : optionalBand d (c * k) band) :
    optionalBand d (b * k) band := by
  intro bounds hb
  have hpa : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hpb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpc : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  obtain ⟨hg, hh⟩ := hband bounds hb
  exact (fixed_band_iff hpb hk hd hg hh).2
    ⟨((fixed_band_iff hpa hk hd hg hh).1 (h₁ _ hb)).1.trans_le (Nat.cast_le.mpr hab),
      (Nat.cast_le.mpr hbc).trans ((fixed_band_iff hpc hk hd hg hh).1 (h₂ _ hb)).2⟩

private theorem moving_bands_convex {a b c : ℕ} {k u : ℝ} (ha : 1 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hk : 0 < k) (hu : 0 < u) (band : Option (ℝ × ℝ))
    (hband : ∀ g ∈ band, g.1 < 1 ∧ g.2 < 1)
    (h₁ : optionalBand (a * u) (a * k) band) (h₂ : optionalBand (c * u) (c * k) band) :
    optionalBand (b * u) (b * k) band := by
  intro bounds hb
  have hpa : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hpb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpc : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  obtain ⟨hg, hh⟩ := hband bounds hb
  exact (moving_band_iff hpb hk hu hg hh).2
    ⟨((moving_band_iff hpa hk hu hg hh).1 (h₁ _ hb)).1.trans (Nat.cast_le.mpr hab),
      (Nat.cast_le.mpr hbc).trans_lt ((moving_band_iff hpc hk hu hg hh).1 (h₂ _ hb)).2⟩

/-- For each long-side tuple, the product, dyad, marked-prime and group tests in (4.2)
give one interval of stopped prefixes. Either orientation uses the same statement. -/
theorem stopped_tests_interval (Y : ℕ) {k p u v : ℝ} (hk : 0 < k) (hp : 0 < p)
    (hu : 0 < u) (hv : 0 < v) (C E A : ℝ) (mark move fixed : Option (ℝ × ℝ))
    (hm : ∀ g ∈ mark, 0 < g.1 ∧ 0 < g.2)
    (hmv : ∀ g ∈ move, g.1 < 1 ∧ g.2 < 1)
    (hf : ∀ g ∈ fixed, 0 < g.1 ∧ 0 < g.2) :
    ∃ lo hi : ℕ, lo ≤ Y ∧ hi ≤ Y ∧ ∀ s ∈ Icc 1 Y,
      (C < (s : ℝ) * k ∧ (s : ℝ) * k ≤ E ∧ A ≤ (s : ℝ) * u ∧
        (s : ℝ) * u < 2 * A ∧ optionalBand p ((s : ℝ) * k) mark ∧
        optionalBand ((s : ℝ) * u) ((s : ℝ) * k) move ∧
        optionalBand v ((s : ℝ) * k) fixed) ↔ lo < s ∧ s ≤ hi := by
  apply integer_interval_of_convex
  intro a b c ha _ hab hbc h₁ h₂
  have habk := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hk.le
  have hbck := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) hk.le
  have habu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hu.le
  have hbcu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) hu.le
  exact ⟨h₁.1.trans_le habk, hbck.trans h₂.2.1, h₁.2.2.1.trans habu,
    hbcu.trans_lt h₂.2.2.2.1, fixed_bands_convex ha hab hbc hk hp mark hm h₁.2.2.2.2.1 h₂.2.2.2.2.1,
    moving_bands_convex ha hab hbc hk hu move hmv h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1,
    fixed_bands_convex ha hab hbc hk hv fixed hf h₁.2.2.2.2.2.2 h₂.2.2.2.2.2.2⟩

end
end Goldbach.DS5Pieces
