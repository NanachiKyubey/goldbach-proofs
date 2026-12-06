import Goldbach.DoubleSieve7Defs
import Goldbach.DoubleSieve5TypeI2ShellMobius
import Goldbach.DoubleSieve5TypeI2ShellPoissonScales
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Goldbach.DS7

open Finset DS5Plan DoubleSieve5TypeI2Shell
open scoped ContDiff

noncomputable section

/-- Once the common divisor is fixed, this is the coprimality condition on
the running modulus. -/
theorem gcd_mul_eq_left_iff {g h c : ℕ} (hg : 0 < g) :
    (g * h).gcd (g * c) = g ↔ h.Coprime c := by
  rw [Nat.gcd_mul_left, Nat.Coprime]
  exact ⟨fun he => (Nat.mul_left_cancel_iff hg).mp (he.trans (mul_one g).symm),
    fun he => by rw [he, mul_one]⟩

theorem mem_smallDivisorTuples_gcd {X q : ℕ} [NeZero q] {r : ℝ} {i : ShellDivisorTuple} :
    let V := tripleProduct (shellMultiples i)
    let g := q.gcd V
    i ∈ smallDivisorTuples X q r ↔
      (shellMultiples i).1 ∣ g ∧ (shellMultiples i).2.1 ∣ g ∧
        (shellMultiples i).2.2 ∣ g ∧ (V : ℝ) < x X ^ r := by
  dsimp only
  let d := shellMultiples i
  let V := tripleProduct d
  have hdiv (j : ℕ) (hj : j ∣ V) : j ∣ q.gcd V ↔ j ∣ q :=
    ⟨fun h => h.trans (Nat.gcd_dvd_left _ _), fun h => Nat.dvd_gcd h hj⟩
  have h₀ : d.1 ∣ V := by unfold V tripleProduct; exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  have h₁ : d.2.1 ∣ V := by unfold V tripleProduct; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have h₂ : d.2.2 ∣ V := by unfold V tripleProduct; exact dvd_mul_left _ _
  change _ ↔ d.1 ∣ q.gcd V ∧ d.2.1 ∣ q.gcd V ∧ d.2.2 ∣ q.gcd V ∧ _
  rw [hdiv _ h₀, hdiv _ h₁, hdiv _ h₂, smallDivisorTuples_eq_filter, Finset.mem_filter]
  rw [shellDivisorTuples, Finset.mem_filter, Finset.mem_product, Finset.mem_product, mem_divisorTriples]
  simp only [Nat.mem_divisors, d, shellMultiples]
  constructor
  · rintro ⟨⟨⟨⟨h₀, h₁, h₂⟩, _, _⟩, ht₁, ht₂⟩, hV⟩
    refine ⟨h₀, ?_, ?_, hV⟩
    · simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd h₁).mp ht₁
    · simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd h₂).mp ht₂
  · rintro ⟨h₀, he₁, he₂, hV⟩
    have hd₁ := (dvd_mul_right i.1.2.1 i.2.1).trans he₁
    have hd₂ := (dvd_mul_right i.1.2.2 i.2.2).trans he₂
    refine ⟨⟨⟨⟨h₀, hd₁, hd₂⟩, ⟨(dvd_mul_left _ _).trans he₁, NeZero.ne q⟩,
      ⟨(dvd_mul_left _ _).trans he₂, NeZero.ne q⟩⟩,
      (Nat.dvd_div_iff_mul_dvd hd₁).mpr ?_, (Nat.dvd_div_iff_mul_dvd hd₂).mpr ?_⟩, hV⟩
    · simpa only [mul_comm] using he₁
    · simpa only [mul_comm] using he₂

theorem coprime_divided_modulus_iff {g h d n : ℕ} (hd : 0 < d) (hdg : d ∣ g) :
    n.Coprime (g * h / d) ↔ n.Coprime (g / d) ∧ n.Coprime h := by
  obtain ⟨u, rfl⟩ := hdg
  have he : d * u * h = d * (u * h) := mul_assoc _ _ _
  rw [he, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, Nat.coprime_mul_iff_right]

/-- Split the short mask into a fixed part and the unit condition at `h`. -/
theorem mem_dividedShort_stratum {X g h d n : ℕ} {b : TwoSmoothBox}
    (hd : 0 < d) (hdg : d ∣ g) :
    n ∈ dividedShort X (g * h) h d b ↔
      d * n ∈ dyad X b.short ∧ n.Coprime (g / d) ∧ n.Coprime h := by
  have hh : h ∣ g * h / d := by
    obtain ⟨u, rfl⟩ := hdg
    rw [mul_assoc, Nat.mul_div_cancel_left _ hd]
    exact dvd_mul_left _ _
  rw [mem_dividedShort hd hh, coprime_divided_modulus_iff hd hdg]

/-- All representatives modulo `g*h` whose reductions modulo `h` are units. -/
def liftedNumerators (g h : ℕ) : Finset ℕ :=
  (range (g * h)).filter fun a => a.Coprime h

theorem reducedNumerators_subset_lifted (g h : ℕ) :
    reducedNumerators (g * h) ⊆ liftedNumerators g h := by
  intro a ha
  obtain ⟨har, hac⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨har, hac.coprime_dvd_right (dvd_mul_left _ _)⟩

theorem sum_reducedNumerators_le_lifted (g h : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a ∈ liftedNumerators g h, 0 ≤ F a) :
    (∑ a ∈ reducedNumerators (g * h), F a) ≤ ∑ a ∈ liftedNumerators g h, F a :=
  sum_le_sum_of_subset_of_nonneg (reducedNumerators_subset_lifted g h) (fun a ha _ => hF a ha)

private def dyadicModulusBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A fixed smooth majorant of the dyad `[1,2]`. -/
def modulusBump (u : ℝ) : ℝ := dyadicModulusBump u

theorem modulusBump_smooth : ContDiff ℝ ∞ modulusBump := dyadicModulusBump.contDiff

theorem modulusBump_nonneg (u : ℝ) : 0 ≤ modulusBump u := dyadicModulusBump.nonneg

theorem modulusBump_le_one (u : ℝ) : modulusBump u ≤ 1 := dyadicModulusBump.le_one

theorem modulusBump_support : Function.support modulusBump ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
  intro u hu
  have hu' : u ∈ Metric.ball (3 / 2 : ℝ) dyadicModulusBump.rOut :=
    dyadicModulusBump.support_eq ▸ hu
  have h : |u - (3 / 2 : ℝ)| < 1 := by simpa [Metric.mem_ball, Real.dist_eq, dyadicModulusBump] using hu'
  exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩

theorem modulusBump_one {u : ℝ} (hu : u ∈ Set.Icc (1 : ℝ) 2) : modulusBump u = 1 := by
  apply dyadicModulusBump.one_of_mem_closedBall
  change dist u (3 / 2 : ℝ) ≤ 1 / 2
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Relax the numerator set and enlarge a restricted modulus dyad using
the same positive summand throughout. -/
theorem sum_dyadic_le_bumped_lifts {g c : ℕ} {H : ℝ} {D : Finset ℕ}
    (hH : 0 < H) (hD : ∀ h ∈ D, H ≤ (h : ℝ) ∧ (h : ℝ) ≤ 2 * H ∧ h.Coprime c)
    (F : ℕ → ℕ → ℝ) (hF : ∀ h a, 0 ≤ F h a) :
    (∑ h ∈ D, ∑ a ∈ reducedNumerators (g * h), F h a) ≤
      ∑ h ∈ (Icc 1 ⌈(5 / 2 : ℝ) * H⌉₊).filter (fun h => h.Coprime c),
        modulusBump ((h : ℝ) / H) * ∑ a ∈ liftedNumerators g h, F h a := by
  calc
    _ ≤ ∑ h ∈ D, ∑ a ∈ liftedNumerators g h, F h a :=
      sum_le_sum fun h _ => sum_reducedNumerators_le_lifted g h (F h) (fun a _ => hF h a)
    _ = ∑ h ∈ D, modulusBump ((h : ℝ) / H) * ∑ a ∈ liftedNumerators g h, F h a := by
      refine sum_congr rfl fun h hh => ?_
      obtain ⟨hle, hup, _⟩ := hD h hh
      rw [modulusBump_one ⟨(le_div_iff₀ hH).mpr (by simpa using hle), (div_le_iff₀ hH).mpr hup⟩,
        one_mul]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => ?_
      · obtain ⟨hle, hup, hc⟩ := hD h hh
        have hp : 0 < h := Nat.cast_pos.mp (hH.trans_le hle)
        have hc' : (h : ℝ) ≤ (⌈(5 / 2 : ℝ) * H⌉₊ : ℕ) :=
          (show (h : ℝ) ≤ 5 / 2 * H by linarith).trans (Nat.le_ceil _)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, Nat.cast_le.mp hc'⟩, hc⟩
      · exact mul_nonneg (modulusBump_nonneg _) (sum_nonneg (fun a _ => hF h a))

def commonOffset (X : ℕ) (r : ℝ) : Set ℝ :=
  Set.Icc (-(2 * x X ^ (-1 + r))) (2 * x X ^ (-1 + r))

theorem wideOffset_subset_commonOffset {X q : ℕ} {r : ℝ} (hx : 0 < x X)
    (hq : x X ^ (1 / 2 - r) < (q : ℝ)) : wideOffset X q ⊆ commonOffset X r := by
  have hq₀ : (0 : ℝ) < q := (Real.rpow_pos_of_pos hx _).trans hq
  have hp : x X ^ (1 / 2 - r) * Real.sqrt (x X) = x X ^ (1 - r) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    congr 1
    ring
  have hΔ : deltaQ X q ≤ 2 * x X ^ (-1 + r) := by
    unfold deltaQ
    calc
      _ ≤ 2 / (x X ^ (1 / 2 - r) * Real.sqrt (x X)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hq.le (Real.sqrt_nonneg _))
      _ = _ := by rw [hp, div_eq_mul_inv, ← Real.rpow_neg hx.le]; congr 2; ring
  intro β hβ
  exact ⟨(neg_le_neg hΔ).trans hβ.1, hβ.2.trans hΔ⟩

theorem dyadic_scale_lower {X q V : ℕ} {H r : ℝ} (hx : 1 ≤ x X)
    (hq : x X ^ (1 / 2 - r) < (q : ℝ)) (hqQ : q ≤ Q X)
    (hV : 0 < V) (hVr : (V : ℝ) ≤ x X ^ r) (hh : (q / q.gcd V : ℕ) < 2 * H) :
    x X ^ (1 / 2 - 2 * r) / 2 < H := by
  have hs := (retained_reduced_modulus hx hq hqQ hV hVr).1
  linarith only [hs, hh]

end

end Goldbach.DS7
