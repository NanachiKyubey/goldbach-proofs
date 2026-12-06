import Goldbach.SemiprimeArithmetic
import Goldbach.SemiprimeShortMass

/-! Total mass and square mass of the semiprime weight on the product interval. -/

namespace Goldbach.Semiprime

open Finset Filter
open scoped Classical Topology

noncomputable section

private lemma floor_slice_endpoint (X m s : ℕ) :
    ⌊x X / ((m : ℝ) * s)⌋₊ = X / m / s := by
  rw [← div_div, Nat.floor_div_natCast, x, Nat.floor_div_eq_div]

private lemma slice_theta (X s : ℕ) :
    (∑ q ∈ spSlice X s, Real.log q) =
      Chebyshev.theta (x X / (2 * s)) - Chebyshev.theta (x X / (4 * s)) := by
  have hfloor₂ := floor_slice_endpoint X 2 s
  have hfloor₄ := floor_slice_endpoint X 4 s
  norm_num only [Nat.cast_ofNat] at hfloor₂ hfloor₄
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, hfloor₂, hfloor₄]
  have hle : X / 4 / s ≤ X / 2 / s := Nat.div_le_div_right (by omega)
  have hsplit : Nat.primesLE (X / 2 / s) \ Nat.primesLE (X / 4 / s) = spSlice X s := by
    ext q
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    simp only [spSlice, mem_filter, mem_Ioc]
    by_cases hp : q.Prime <;> simp [hp, and_comm]
  rw [← sum_sdiff_eq_sub (Nat.primesLE_mono hle), hsplit]

private lemma uniform_slice_error (H : DirichletLZerosOnLine) (p : SemiprimeParams) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ s ∈ spShort X p.γ,
      |(∑ q ∈ spSlice X s, Real.log q) - x X / (4 * s)| ≤ 3 * δ * (x X / (4 * s)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_theta_error H hδ)
  have hpow := (tendsto_rpow_atTop (show 0 < 1 - p.γ by linarith only [gamma_lt_half p])).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (3 : ℕ), hpow.eventually_ge_atTop (16 * T)] with X hX hlarge
  intro s hs
  change 16 * T ≤ x X ^ (1 - p.γ) at hlarge
  let A := x X / (4 * (s : ℝ))
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (mem_short.mp hs).1.pos
  have hA : 0 < A := by dsimp [A]; positivity
  have hs' : (s : ℝ) ≤ 4 * x X ^ p.γ := by
    have hsZ : (s : ℝ) ≤ 2 * (semiprimeZ p.γ X : ℝ) := by exact_mod_cast (mem_short.mp hs).2.2.le
    have hZ := (z_bounds (X := X) (by omega) p.γ_pos.le).2
    linarith only [hsZ, hZ]
  have ht : x X ^ (1 - p.γ) ≤ 16 * A := by
    rw [show 16 * A = x X / ((s : ℝ) / 4) by dsimp [A]; ring]
    apply (le_div_iff₀ (by positivity : 0 < (s : ℝ) / 4)).mpr
    calc
      _ ≤ x X ^ (1 - p.γ) * x X ^ p.γ :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hs'])) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hTA : T ≤ A := by linarith only [ht, hlarge]
  have hT₂ : T ≤ 2 * A := by linarith only [hTA, hA]
  have he : x X / (2 * (s : ℝ)) = 2 * A := by dsimp [A]; ring
  rw [slice_theta, he]
  change |Chebyshev.theta (2 * A) - Chebyshev.theta A - A| ≤ 3 * δ * A
  rw [show Chebyshev.theta (2 * A) - Chebyshev.theta A - A =
    (Chebyshev.theta (2 * A) - 2 * A) - (Chebyshev.theta A - A) by ring]
  calc
    _ ≤ |Chebyshev.theta (2 * A) - 2 * A| + |Chebyshev.theta A - A| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (Chebyshev.theta (2 * A) - 2 * A) (-(Chebyshev.theta A - A))
    _ ≤ δ * (2 * A) + δ * A := add_le_add (hT _ hT₂) (hT _ hTA)
    _ = _ := by ring

/-- The product interval has normalized mass `log 2 / 4`. -/
theorem mass_tendsto (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    Tendsto (fun X : ℕ => spMass X p.γ / x X) atTop (𝓝 (Real.log 2 / 4)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh := band_harmonic_tendsto H p.γ_pos
  filter_upwards [eventually_ge_atTop (3 : ℕ), uniform_slice_error H p hδ,
    hh.eventually_lt_const (show Real.log 2 < (2 : ℝ) by linarith only [Real.log_two_lt_d9]),
    (Metric.tendsto_nhds.mp hh) ε hε] with X hX hslices hupper hnear
  let harm := ∑ s ∈ spShort X p.γ, Real.log s / (s : ℝ)
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hsum : |spMass X p.γ - (x X / 4) * harm| ≤ (3 * δ * (x X / 4)) * harm := by
    rw [mass_by_slices, show (x X / 4) * harm =
      ∑ s ∈ spShort X p.γ, Real.log s * (x X / (4 * s)) by
        dsimp [harm]; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring]
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ s ∈ spShort X p.γ, |Real.log s * (∑ q ∈ spSlice X s, Real.log q) -
        Real.log s * (x X / (4 * s))| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le (spShort X p.γ)
          (fun s => Real.log s * (∑ q ∈ spSlice X s, Real.log q) - Real.log s * (x X / (4 * s)))
      _ ≤ ∑ s ∈ spShort X p.γ, Real.log s * (3 * δ * (x X / (4 * s))) := by
        refine sum_le_sum fun s hs => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hslices s hs) (Real.log_natCast_nonneg _)
      _ = _ := by dsimp [harm]; rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
  have hnorm : |spMass X p.γ / x X - harm / 4| ≤ (3 * δ / 4) * harm := calc
    _ = |spMass X p.γ - (x X / 4) * harm| / x X := by
      rw [show spMass X p.γ / x X - harm / 4 = (spMass X p.γ - (x X / 4) * harm) / x X by
        field_simp, abs_div, abs_of_pos hx]
    _ ≤ _ := (div_le_iff₀ hx).mpr (hsum.trans_eq (by ring))
  have hnear' : |harm - Real.log 2| < ε := by simpa only [Real.dist_eq, harm] using hnear
  have hupper' : harm ≤ 2 := le_of_lt hupper
  rw [Real.dist_eq]
  calc
    _ ≤ |spMass X p.γ / x X - harm / 4| + |harm / 4 - Real.log 2 / 4| := abs_sub_le ..
    _ < ε := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h := hnorm.trans (mul_le_mul_of_nonneg_left hupper' (by positivity))
      dsimp only [δ] at h
      linarith only [h, hnear', hε]

theorem mass_bounds (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, x X / 8 ≤ spMass X p.γ ∧ spMass X p.γ ≤ x X / 5 := by
  have h : ∀ᶠ X : ℕ in atTop,
      3 ≤ X ∧ x X / 8 ≤ spMass X p.γ ∧ spMass X p.γ ≤ x X / 5 := by
    have ht := mass_tendsto H p
    filter_upwards [eventually_ge_atTop (3 : ℕ), ht.eventually_const_lt
      (show (1 : ℝ) / 8 < Real.log 2 / 4 by linarith only [Real.log_two_gt_d9]), ht.eventually_lt_const
      (show Real.log 2 / 4 < (1 : ℝ) / 5 by linarith only [Real.log_two_lt_d9])] with X hX hlo hhi
    have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
    refine ⟨hX, ?_, ?_⟩
    · have h := (lt_div_iff₀ hx).mp hlo
      linarith only [h]
    · have h := (div_lt_iff₀ hx).mp hhi
      linarith only [h]
  obtain ⟨X₁, hAt⟩ := eventually_atTop.mp h
  exact ⟨X₁, (hAt X₁ le_rfl).1, fun X hX => (hAt X hX).2⟩

theorem square_mass {X : ℕ} {γ : ℝ} (hX : 3 ≤ X) (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) :
    (∑ k ∈ srI X, spWeight X γ k ^ 2) ≤ L X ^ 2 * spMass X γ := by
  rw [spMass, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [pow_two (spWeight X γ k)]
  exact mul_le_mul_of_nonneg_right (weight_le hX hZ k) (weight_nonneg X γ k)

end

end Goldbach.Semiprime
