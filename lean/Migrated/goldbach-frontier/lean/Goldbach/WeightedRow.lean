import Goldbach.PointSieve

/-!
# A finite Fejér sieve with spectrum weights

The translated Fejér weights majorize the long block in the dual quadratic form.
On a sufficiently large grid, orthogonality turns the row weighted by the squared
Fourier transform of a set into a sum over its integer differences.
-/

namespace Goldbach

open Finset
open scoped Classical

/-- Fejér weight `(1 - |j|/L)₊`. -/
noncomputable def fejerW (L : ℕ) (j : ℤ) : ℝ :=
  max 0 (1 - |(j : ℝ)| / L)

/-- The real Fejér kernel with the two zero endpoint coefficients included when `L > 0`. -/
noncomputable def fejerKernel (L : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * (e ((j : ℝ) * θ)).re

/-- The number of ordered pairs of `A` with difference `h`. -/
def diffCount (A : Finset ℤ) (h : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 = h)).card

/-- The row obtained by expanding the finite convolution with the squared Fourier transform. -/
noncomputable def weightedRow (A : Finset ℤ) (M N : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
      fejerW (2 * M) j * (diffCount A (j * n') : ℝ) * (e ((j : ℝ) * n * α)).re

/-- Ordered triples with distinct first two entries and a short-block divisor of their difference. -/
def tripleSet (A : Finset ℤ) (N : ℕ) : Finset ((ℤ × ℤ) × ℕ) :=
  ((A ×ˢ A) ×ˢ Ico N (2 * N)).filter
    (fun t => t.1.1 ≠ t.1.2 ∧ (t.2 : ℤ) ∣ t.1.1 - t.1.2)

/-- The triples whose quotient phase is within `w` of its nearest integer. -/
noncomputable def fineTriples (A : Finset ℤ) (N : ℕ) (α w : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (tripleSet A N).filter (fun t =>
    let θ := (((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
    |θ - round θ| ≤ w)

/-- The Fourier transform of `A` at the grid point `k/P`. -/
noncomputable def gridFourier (A : Finset ℤ) (P k : ℕ) : ℂ :=
  ∑ x ∈ A, e ((x : ℝ) * k / P)

private lemma card_dyadic_block (N : ℕ) : (Ico N (2 * N)).card = N := by
  rw [Nat.card_Ico]
  omega

private lemma e_zero : e 0 = 1 :=
  (Fourier.e_eq_one_iff _).2 ⟨0, by simp⟩

private lemma fejerW_nonneg (L : ℕ) (j : ℤ) : 0 ≤ fejerW L j :=
  le_max_left _ _

private lemma fejerW_le_one (L : ℕ) (j : ℤ) : fejerW L j ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

private noncomputable def fejerSeries (L : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Icc (-(L : ℤ)) L, (fejerW L j : ℂ) * e ((j : ℝ) * θ)

private lemma fejerSeries_re (L : ℕ) (θ : ℝ) : (fejerSeries L θ).re = fejerKernel L θ := by
  simp [fejerSeries, fejerKernel, Complex.re_sum, Complex.mul_re]

private lemma fejerKernel_neg (L : ℕ) (θ : ℝ) :
    fejerKernel L (-θ) = fejerKernel L θ := by
  unfold fejerKernel
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, ← Fourier.conj_e, Complex.conj_re]

/-! ## The Fejér kernel as a square -/

private lemma fejer_difference_card (L : ℕ) (j : ℤ) (hj : j ∈ Icc (-(L : ℤ)) L) :
    (((range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)).card : ℝ) =
      (L : ℝ) - |(j : ℝ)| := by
  rw [mem_Icc] at hj
  let pairs := (range L ×ˢ range L).filter (fun p => (p.1 : ℤ) - p.2 = j)
  let seconds := Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))
  have hcard : pairs.card = seconds.card := by
    refine card_nbij' (fun p => (p.2 : ℤ)) (fun q => ((q + j).toNat, q.toNat)) ?_ ?_ ?_ ?_
    · intro p hp
      change p ∈ pairs at hp
      change (p.2 : ℤ) ∈ seconds
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff]
      omega
    · intro q hq
      change q ∈ seconds at hq
      change ((q + j).toNat, q.toNat) ∈ pairs
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      simp only [pairs, mem_filter, mem_product, mem_range]
      omega
    · intro p hp
      change p ∈ pairs at hp
      simp only [pairs, mem_filter, mem_product, mem_range] at hp
      exact Prod.ext (by dsimp; omega) (by simp)
    · intro q hq
      change q ∈ seconds at hq
      simp only [seconds, mem_Ico, max_le_iff, lt_min_iff] at hq
      change (q.toNat : ℤ) = q
      omega
  have hends : max 0 (-j) ≤ min (L : ℤ) ((L : ℤ) - j) := by
    simp only [le_min_iff, max_le_iff]
    omega
  have hcardInt : (pairs.card : ℤ) = (L : ℤ) - |j| := by
    rw [hcard]
    change ((Ico (max 0 (-j)) (min (L : ℤ) ((L : ℤ) - j))).card : ℤ) = (L : ℤ) - |j|
    rw [Int.card_Ico_of_le _ _ hends]
    by_cases h : 0 ≤ j
    · rw [abs_of_nonneg h, max_eq_left (by omega), min_eq_right (by omega)]
      omega
    · rw [abs_of_neg (by omega : j < 0), max_eq_right (by omega), min_eq_left (by omega)]
  change (pairs.card : ℝ) = (L : ℝ) - |(j : ℝ)|
  exact_mod_cast hcardInt

private lemma fejerSeries_mul (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    (L : ℂ) * fejerSeries L θ =
      ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 := by
  let difference (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    (L : ℂ) * fejerSeries L θ =
        ∑ j ∈ Icc (-(L : ℤ)) L, ∑ _ ∈ (range L ×ˢ range L).filter (fun p => difference p = j),
          e ((j : ℝ) * θ) := by
      rw [fejerSeries, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      have hcount := fejer_difference_card L j hj
      have hsub : 0 ≤ (L : ℝ) - |(j : ℝ)| := by rw [← hcount]; positivity
      have hratio : 1 - |(j : ℝ)| / L = ((L : ℝ) - |(j : ℝ)|) / L := by
        rw [sub_div, div_self hLr.ne']
      have hweight : (L : ℝ) * fejerW L j =
          (((range L ×ˢ range L).filter (fun p => difference p = j)).card : ℝ) := by
        rw [fejerW, hratio, max_eq_right (div_nonneg hsub hLr.le), hcount]
        field_simp
      exact_mod_cast hweight
    _ = ∑ p ∈ range L ×ˢ range L, e ((difference p : ℝ) * θ) := by
      refine sum_fiberwise_of_maps_to' (s := range L ×ˢ range L) (t := Icc (-(L : ℤ)) L)
        (g := difference) (fun p hp => ?_) (fun j => e ((j : ℝ) * θ))
      simp only [mem_product, mem_range] at hp
      rw [mem_Icc]
      dsimp [difference]
      omega
    _ = _ := by
      rw [← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [Fourier.conj_e, ← Fourier.e_add]
      congr 1
      push_cast [difference]
      ring

private lemma fejerSeries_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fejerSeries L θ = ((‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    eq_div_iff (Nat.cast_ne_zero.mpr hL.ne'), mul_comm]
  exact fejerSeries_mul L hL θ

/-- The normalized square of the geometric sum equals the Fejér kernel. -/
theorem fejerKernel_eq_norm_sq_div (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fejerKernel L θ = ‖∑ n ∈ range L, e ((n : ℝ) * θ)‖ ^ 2 / (L : ℝ) := by
  simpa only [fejerSeries_re, Complex.ofReal_re] using
    congrArg Complex.re (fejerSeries_eq_norm_sq_div L hL θ)

private lemma fejerSeries_eq_ofReal (L : ℕ) (hL : 0 < L) (θ : ℝ) :
    fejerSeries L θ = (fejerKernel L θ : ℂ) := by
  rw [fejerSeries_eq_norm_sq_div L hL, fejerKernel_eq_norm_sq_div L hL]

/-- The Fejér kernel is nonnegative. Its order-zero value is one. -/
theorem fejerKernel_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ fejerKernel L θ := by
  by_cases hL : 0 < L
  · rw [fejerKernel_eq_norm_sq_div L hL]
    positivity
  · have : L = 0 := by omega
    subst L
    simp [fejerKernel, fejerW, e_zero]

/-! ## The translated majorant and the bilinear sieve -/

private lemma norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.norm_exp_ofReal_mul_I (2 * Real.pi * θ)

private lemma fejer_energy_le {ι : Type*} (S : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (L : ℕ) (hL : 0 < L) :
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2 ≤
      ∑ r ∈ S, ∑ s ∈ S, ‖c r‖ * ‖c s‖ * fejerKernel L (x r - x s) := by
  let energy : ℝ :=
    ∑ j ∈ Icc (-(L : ℤ)) L, fejerW L j * ‖∑ r ∈ S, c r * e ((j : ℝ) * x r)‖ ^ 2
  have hexpand : (energy : ℂ) =
      ∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ) := by
    calc
      (energy : ℂ) =
          ∑ j ∈ Icc (-(L : ℤ)) L, ∑ r ∈ S, ∑ s ∈ S,
            (c r * (starRingEnd ℂ) (c s)) *
              ((fejerW L j : ℂ) * e ((j : ℝ) * (x r - x s))) := by
        simp only [energy, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine sum_congr rfl fun j _ => ?_
        rw [← Complex.mul_conj', map_sum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [map_mul, Fourier.conj_e]
        have hphase : e ((j : ℝ) * x r) * e (-((j : ℝ) * x s)) =
            e ((j : ℝ) * (x r - x s)) := by
          rw [← Fourier.e_add]
          congr 1
          ring
        rw [← hphase]
        ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum, ← fejerSeries_eq_ofReal L hL]
        rfl
  calc
    energy = ‖(energy : ℂ)‖ :=
      (Complex.norm_of_nonneg (sum_nonneg fun j _ =>
        mul_nonneg (fejerW_nonneg L j) (sq_nonneg _))).symm
    _ = ‖∑ r ∈ S, ∑ s ∈ S, c r * (starRingEnd ℂ) (c s) * (fejerKernel L (x r - x s) : ℂ)‖ := by
      rw [hexpand]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_)
      refine sum_le_sum fun s _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (fejerKernel_nonneg _ _)]

private lemma block_energy_le_fejer (M : ℕ) (hM : 2 ≤ M) (f : ℤ → ℂ) :
    ∑ m ∈ Ico M (2 * M), ‖f (m : ℤ)‖ ^ 2 ≤
      4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖f (j + ((3 * M / 2 : ℕ) : ℤ))‖ ^ 2 := by
  let center : ℕ := 3 * M / 2
  let shift (m : ℕ) : ℤ := (m : ℤ) - (center : ℤ)
  let g (j : ℤ) : ℝ := fejerW (2 * M) j * ‖f (j + (center : ℤ))‖ ^ 2
  have hshift (m : ℕ) (hm : m ∈ Ico M (2 * M)) : -(M : ℤ) ≤ shift m ∧ shift m ≤ (M : ℤ) := by
    rw [mem_Ico] at hm
    dsimp [shift, center]
    omega
  have hsubset : (Ico M (2 * M)).image shift ⊆
      Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    have := hshift m hm
    rw [mem_Icc]
    omega
  have hinj : Function.Injective shift := by
    intro m m' h
    dsimp [shift] at h
    omega
  have hweight (m : ℕ) (hm : m ∈ Ico M (2 * M)) : 1 ≤ 4 * fejerW (2 * M) (shift m) := by
    have h := hshift m hm
    have habs : |(shift m : ℝ)| ≤ (M : ℝ) :=
      abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    have hL : 0 < ((2 * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * M by omega)
    have hhalf : |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hL]
      push_cast
      linarith
    have hmax := le_max_right (0 : ℝ) (1 - |(shift m : ℝ)| / ((2 * M : ℕ) : ℝ))
    unfold fejerW
    linarith
  calc
    _ ≤ ∑ m ∈ Ico M (2 * M), 4 * g (shift m) := by
      refine sum_le_sum fun m hm => ?_
      dsimp [g]
      rw [show shift m + (center : ℤ) = (m : ℤ) by exact sub_add_cancel _ _, ← mul_assoc]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hweight m hm) (sq_nonneg ‖f (m : ℤ)‖)
    _ = 4 * ∑ j ∈ (Ico M (2 * M)).image shift, g j := by
      rw [mul_sum, sum_image hinj.injOn]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ =>
          mul_nonneg (fejerW_nonneg (2 * M) j) (sq_nonneg _))) (by norm_num)

private noncomputable def fejerRowKernel (M N : ℕ) (x y : ℝ) : ℝ :=
  ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
    fejerKernel (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)

private lemma fejerRowKernel_nonneg (M N : ℕ) (x y : ℝ) : 0 ≤ fejerRowKernel M N x y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => fejerKernel_nonneg _ _

private lemma fejerRowKernel_symm (M N : ℕ) (x y : ℝ) :
    fejerRowKernel M N x y = fejerRowKernel M N y x := by
  unfold fejerRowKernel
  rw [sum_comm]
  refine sum_congr rfl fun n' _ => sum_congr rfl fun n _ => ?_
  simpa only [neg_sub] using
    (fejerKernel_neg (2 * M) ((n : ℝ) * x - (n' : ℝ) * y)).symm

-- This is the symmetric Schur step in PointSieve, applied to the Fejér rows.
private lemma fejer_schur {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (w : ι → ℝ)
    (hK : ∀ r s, 0 ≤ K r s) (hSymm : ∀ r s, K r s = K s r)
    (B : ℝ) (hB : ∀ r, ∑ s, K r s ≤ B) :
    ∑ r, ∑ s, w r * w s * K r s ≤ B * ∑ r, w r ^ 2 := by
  have hswap : (∑ r, ∑ s, w s ^ 2 * K r s) = ∑ r, ∑ s, w r ^ 2 * K r s := by
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun s _ => by rw [hSymm r s]
  calc
    _ ≤ ∑ r, ∑ s, (w r ^ 2 + w s ^ 2) / 2 * K r s := by
      refine sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w r - w s)]) (hK r s)
    _ = ((∑ r, ∑ s, w r ^ 2 * K r s) + (∑ r, ∑ s, w s ^ 2 * K r s)) / 2 := by
      simp_rw [div_mul_eq_mul_div₀, add_mul, ← sum_div, sum_add_distrib]
    _ = ∑ r, w r ^ 2 * ∑ s, K r s := by
      rw [hswap]
      simp only [mul_sum]
      ring
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun r _ => by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB r) (sq_nonneg _)

private lemma fejer_dual_energy_le {ι : Type*} [Fintype ι] (b : ℕ → ℂ) (M N : ℕ) (hM : 2 ≤ M)
    (Bb : ℝ) (hb : ∀ n, ‖b n‖ ≤ Bb) (α : ι → ℝ) (c : ι → ℂ) (B : ℝ)
    (hB : ∀ r, ∑ s, fejerRowKernel M N (α r) (α s) ≤ B) :
    ∑ m ∈ Ico M (2 * M),
      ‖∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))‖ ^ 2 ≤
      4 * Bb ^ 2 * (B * ∑ r, ‖c r‖ ^ 2) := by
  let S : Finset (ι × ℕ) := univ ×ˢ Ico N (2 * N)
  let x (p : ι × ℕ) : ℝ := (p.2 : ℝ) * α p.1
  let u (m : ℤ) : ℂ := ∑ p ∈ S, (c p.1 * b p.2) * e ((m : ℝ) * x p)
  let center : ℕ := 3 * M / 2
  let cShift (p : ι × ℕ) : ℂ := (c p.1 * b p.2) * e ((center : ℝ) * x p)
  have hL : 0 < 2 * M := by omega
  have hBb : 0 ≤ Bb := (norm_nonneg _).trans (hb 0)
  have huNat (m : ℕ) :
      u (m : ℤ) = ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r)) := by
    simp only [u, S, x, sum_product, Int.cast_natCast, mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
    rw [mul_assoc, ← mul_assoc (m : ℝ) (n : ℝ)]
  have huShift (j : ℤ) :
      u (j + (center : ℤ)) = ∑ p ∈ S, cShift p * e ((j : ℝ) * x p) := by
    unfold u cShift
    refine sum_congr rfl fun p _ => ?_
    simp only [Int.cast_add, Int.cast_natCast, add_mul, Fourier.e_add]
    ring
  have hcShift (p : ι × ℕ) : ‖cShift p‖ = ‖c p.1‖ * ‖b p.2‖ := by
    simp [cShift, norm_e]
  let K (r s : ι) := fejerRowKernel M N (α r) (α s)
  have hgroup :
      (∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) =
        ∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s := by
    simp only [S, x, sum_product]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [K, fejerRowKernel, mul_sum]
  simp_rw [← huNat]
  calc
    _ ≤ 4 * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * ‖u (j + (center : ℤ))‖ ^ 2 :=
      block_energy_le_fejer M hM u
    _ ≤ 4 * ∑ p ∈ S, ∑ q ∈ S, ‖cShift p‖ * ‖cShift q‖ * fejerKernel (2 * M) (x p - x q) := by
      simp_rw [huShift]
      exact mul_le_mul_of_nonneg_left (fejer_energy_le S cShift x (2 * M) hL) (by norm_num)
    _ ≤ 4 * (Bb ^ 2 *
        ∑ p ∈ S, ∑ q ∈ S, ‖c p.1‖ * ‖c q.1‖ * fejerKernel (2 * M) (x p - x q)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simp only [mul_sum]
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      rw [hcShift, hcShift, pow_two, mul_mul_mul_comm, mul_right_comm _ (‖b p.2‖ * ‖b q.2‖)]
      rw [mul_comm (Bb * Bb)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _) (hb _) (norm_nonneg _) hBb)
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fejerKernel_nonneg _ _))
    _ = 4 * Bb ^ 2 * (∑ r, ∑ s, ‖c r‖ * ‖c s‖ * K r s) := by rw [hgroup]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fejer_schur K (fun r => ‖c r‖) (fun r s => fejerRowKernel_nonneg M N (α r) (α s))
        (fun r s => fejerRowKernel_symm M N (α r) (α s)) B hB) (by positivity)

/-- The Fejér bilinear sieve for a finite family of real frequencies. -/
theorem fejer_bilinear_sieve {ι : Type*} [Fintype ι] (a b : ℕ → ℂ) (M N : ℕ)
    (hM : 2 ≤ M) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb)
    (α : ι → ℝ) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ r, ∑ s, ∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
      fejerKernel (2 * M) ((n : ℝ) * α r - (n' : ℝ) * α s) ≤ B) :
    ∑ r, ‖bilinSum a b M N (α r)‖ ^ 2 ≤ 4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B := by
  let T (r : ι) : ℂ := bilinSum a b M N (α r)
  let c (r : ι) : ℂ := (starRingEnd ℂ) (T r)
  let u (m : ℕ) : ℂ := ∑ r, c r * (∑ n ∈ Ico N (2 * N), b n * e ((m : ℝ) * n * α r))
  let total : ℝ := ∑ r, ‖T r‖ ^ 2
  have htotal : 0 ≤ total := sum_nonneg fun _ _ => sq_nonneg _
  have hdual : (total : ℂ) = ∑ m ∈ Ico M (2 * M), a m * u m := by
    calc
      (total : ℂ) = ∑ r, c r * T r := by
        simp only [total, Complex.ofReal_sum, Complex.ofReal_pow, c, Complex.conj_mul']
      _ = _ := by
        simp only [T, bilinSum, u, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => sum_congr rfl fun r _ => sum_congr rfl fun n _ => ?_
        ring
  have hcoeff : ∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2 ≤ (M : ℝ) * Ba ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ Ico M (2 * M), Ba ^ 2 :=
        sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_dyadic_block]
  have henergy : ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 ≤ 4 * Bb ^ 2 * (B * total) := by
    simpa only [u, c, Complex.norm_conj, total] using
      fejer_dual_energy_le b M N hM Bb hb α c B hB
  have htotalSq : total ^ 2 ≤ (4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * B) * total := by
    calc
      total ^ 2 = ‖∑ m ∈ Ico M (2 * M), a m * u m‖ ^ 2 := by
        rw [← hdual, Complex.norm_of_nonneg htotal]
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ * ‖u m‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [norm_mul] using norm_sum_le (Ico M (2 * M)) (fun m => a m * u m)) 2
      _ ≤ (∑ m ∈ Ico M (2 * M), ‖a m‖ ^ 2) * ∑ m ∈ Ico M (2 * M), ‖u m‖ ^ 2 :=
        sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (M : ℝ) * Ba ^ 2 * (4 * Bb ^ 2 * (B * total)) :=
        mul_le_mul hcoeff henergy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  change total ≤ _
  by_cases ht : total = 0
  · rw [ht]
    positivity
  · exact le_of_mul_le_mul_right (by simpa only [pow_two] using htotalSq)
      (lt_of_le_of_ne htotal (Ne.symm ht))

/-! ## The weighted row on a finite grid -/

private lemma grid_correlation (A : Finset ℤ) (D : ℤ) (P : ℕ)
    (hA : A ⊆ Icc 0 D) (h : ℤ) (hsize : D + |h| < (P : ℤ)) :
    ∑ k ∈ range P, ((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) * e (-((h : ℝ) * k / P)) =
      (P : ℂ) * (diffCount A h : ℂ) := by
  by_cases hP : 0 < P
  · have horth := Fourier.kernel_sum P hP A A (fun _ => 1) (fun _ => 1)
      (fun x k => e ((x : ℝ) * k / P))
      (fun y k => (starRingEnd ℂ) (e ((y : ℝ) * k / P)))
      (fun k => e (-((h : ℝ) * k / P))) (fun x y => x - y - h) (by
        intro x y k
        rw [Fourier.conj_e, ← Fourier.e_add, ← Fourier.e_add]
        congr 1
        push_cast
        ring)
    calc
      _ = ∑ k ∈ range P, (∑ x ∈ A, e ((x : ℝ) * k / P)) *
          (∑ y ∈ A, (starRingEnd ℂ) (e ((y : ℝ) * k / P))) * e (-((h : ℝ) * k / P)) := by
        refine sum_congr rfl fun k _ => ?_
        rw [← map_sum, Complex.ofReal_pow, ← Complex.mul_conj', gridFourier]
      _ = ∑ x ∈ A, ∑ y ∈ A, if (P : ℤ) ∣ x - y - h then (P : ℂ) else 0 := by
        simpa only [one_mul] using horth
      _ = ∑ p ∈ A ×ˢ A, if p.1 - p.2 = h then (P : ℂ) else 0 := by
        rw [sum_product]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have hx' := mem_Icc.mp (hA hx)
        have hy' := mem_Icc.mp (hA hy)
        have hwrap : (P : ℤ) ∣ x - y - h ↔ x - y = h := by
          constructor
          · intro hdvd
            have hz : x - y - h = 0 := by
              apply Int.eq_zero_of_abs_lt_dvd hdvd
              rw [abs_lt]
              have hh₁ := le_abs_self h
              have hh₂ := neg_le_abs h
              omega
            omega
          · intro hh
            rw [hh, sub_self]
            exact dvd_zero _
        simp only [hwrap]
      _ = _ := by
        rw [← sum_filter]
        simp [diffCount, nsmul_eq_mul, mul_comm]
  · have hzero : P = 0 := by omega
    simp [hzero]

/-- At a fixed short-block index, the grid convolution selects the difference `j * n'`. -/
theorem weightedRow_identity (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N)
    (γ : ℝ) (n' : ℕ) (hn' : n' ∈ Ico N (2 * N)) :
    ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
        fejerKernel (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
      (P : ℝ) * ∑ j ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ),
        fejerW (2 * M) j * (diffCount A (j * n') : ℝ) * (e ((j : ℝ) * γ)).re := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  have hprod (j : ℤ) (hj : j ∈ J) : |j * (n' : ℤ)| ≤ 4 * (M : ℤ) * (N : ℤ) := by
    have hj' := abs_le.mpr (mem_Icc.mp hj)
    have hn'pos : 0 < (n' : ℤ) := by
      have := (mem_Ico.mp hn').1
      omega
    have hn'le : (n' : ℤ) ≤ ((2 * N : ℕ) : ℤ) := by exact_mod_cast (mem_Ico.mp hn').2.le
    rw [abs_mul, abs_of_pos hn'pos]
    calc
      _ ≤ ((2 * M : ℕ) : ℤ) * ((2 * N : ℕ) : ℤ) :=
        mul_le_mul hj' hn'le hn'pos.le (by positivity)
      _ = _ := by push_cast; ring
  have hcomplex :
      ∑ k ∈ range P, ((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) *
          fejerSeries (2 * M) (γ - (n' : ℝ) * ((k : ℝ) / P)) =
        (P : ℂ) * ∑ j ∈ J, (fejerW (2 * M) j : ℂ) *
          (diffCount A (j * n') : ℂ) * e ((j : ℝ) * γ) := by
    calc
      _ = ∑ k ∈ range P, ∑ j ∈ J, ((fejerW (2 * M) j : ℂ) * e ((j : ℝ) * γ)) *
          (((‖gridFourier A P k‖ ^ 2 : ℝ) : ℂ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P))) := by
        simp only [fejerSeries, mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
        have hphase : e ((j : ℝ) * (γ - (n' : ℝ) * ((k : ℝ) / P))) =
            e ((j : ℝ) * γ) * e (-(((j * (n' : ℤ) : ℤ) : ℝ) * k / P)) := by
          rw [← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [hphase]
        ring
      _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [← mul_sum, grid_correlation A D P hA _ (by linarith only [hprod j hj, hP])]
        ring
  simpa only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, zero_add, sub_zero, fejerSeries_re] using
    congrArg Complex.re hcomplex

/-- Summing the fixed-index identity gives the spectrum-weighted row at every real phase. -/
theorem weightedRow_grid_identity (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ)) (hN : 1 ≤ N) (α : ℝ) :
    ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
        (∑ n ∈ Ico N (2 * N), ∑ n' ∈ Ico N (2 * N),
          fejerKernel (2 * M) ((n : ℝ) * α - (n' : ℝ) * ((k : ℝ) / P))) =
      (P : ℝ) * weightedRow A M N α := by
  simp only [weightedRow, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n' hn' => ?_
  simpa only [mul_assoc, mul_sum] using
    weightedRow_identity A D P M N hA hP hN ((n : ℝ) * α) n' hn'

/-- On a large spectrum, the weighted row controls the bilinear mean square. -/
theorem weighted_schur (A : Finset ℤ) (D : ℤ) (P M N : ℕ)
    (hA : A ⊆ Icc 0 D) (hP : D + 4 * (M : ℤ) * (N : ℤ) < (P : ℤ))
    (hM : 2 ≤ M) (hN : 1 ≤ N) (E : Finset ℕ) (hE : E ⊆ range P)
    (η W : ℝ) (hη : 0 < η) (hW : 0 ≤ W) (hAne : A.Nonempty)
    (hSpec : ∀ k ∈ E, η * (A.card : ℝ) ≤ ‖gridFourier A P k‖)
    (hRow : ∀ k ∈ E, weightedRow A M N ((k : ℝ) / P) ≤ W)
    (a b : ℕ → ℂ) (Ba Bb : ℝ) (ha : ∀ m, ‖a m‖ ≤ Ba) (hb : ∀ n, ‖b n‖ ≤ Bb) :
    ∑ k ∈ E, ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2 ≤
      4 * (M : ℝ) * Ba ^ 2 * Bb ^ 2 * (P : ℝ) * W / (η * (A.card : ℝ)) ^ 2 := by
  let α (k : E) : ℝ := ((k : ℕ) : ℝ) / P
  let C : ℝ := (η * (A.card : ℝ)) ^ 2
  have hcard : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hAne
  have hC : 0 < C := by dsimp [C]; positivity
  have hrows (r : E) :
      ∑ s : E, fejerRowKernel M N (α r) (α s) ≤ (P : ℝ) * W / C := by
    rw [le_div_iff₀ hC]
    calc
      _ = ∑ k ∈ E, C * fejerRowKernel M N (α r) ((k : ℝ) / P) := by
        rw [mul_comm, mul_sum]
        exact E.sum_coe_sort (fun k => C * fejerRowKernel M N (α r) ((k : ℝ) / P))
      _ ≤ ∑ k ∈ E, ‖gridFourier A P k‖ ^ 2 *
          fejerRowKernel M N (α r) ((k : ℝ) / P) := by
        refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (fejerRowKernel_nonneg _ _ _ _)
        exact pow_le_pow_left₀ (by positivity) (hSpec k hk) 2
      _ ≤ ∑ k ∈ range P, ‖gridFourier A P k‖ ^ 2 *
          fejerRowKernel M N (α r) ((k : ℝ) / P) :=
        sum_le_sum_of_subset_of_nonneg hE (fun k _ _ =>
          mul_nonneg (sq_nonneg _) (fejerRowKernel_nonneg _ _ _ _))
      _ = (P : ℝ) * weightedRow A M N (α r) :=
        weightedRow_grid_identity A D P M N hA hP hN (α r)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRow r r.property) (Nat.cast_nonneg P)
  have hB : 0 ≤ (P : ℝ) * W / C := by positivity
  have hsieve := fejer_bilinear_sieve a b M N hM Ba Bb ha hb α _ hB hrows
  change (∑ r : E, (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2) r) ≤ _ at hsieve
  rw [E.sum_coe_sort (fun k : ℕ => ‖bilinSum a b M N ((k : ℝ) / P)‖ ^ 2)] at hsieve
  simpa only [C, div_eq_mul_inv, mul_assoc] using hsieve

/-! ## Counting the near-integer quotient phases -/

private lemma diffCount_zero (A : Finset ℤ) : diffCount A 0 = A.card := by
  have hdiag : (A ×ˢ A).filter (fun p => p.1 - p.2 = 0) = A.diag := by
    ext p
    simp only [mem_filter, mem_product, sub_eq_zero, mem_diag]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp, he ▸ hp⟩, he⟩
  rw [diffCount, hdiag, diag_card]

private lemma dirBlock_zero (N : ℕ) : dirBlock N 0 = (N : ℂ) := by
  simp only [dirBlock, mul_zero, e_zero, sum_const, nsmul_eq_mul, mul_one, card_dyadic_block]

private def dividingPairs (A : Finset ℤ) (n : ℕ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2)

private lemma sum_tripleSet {R : Type*} [AddCommMonoid R] (A : Finset ℤ) (N : ℕ)
    (f : (ℤ × ℤ) × ℕ → R) :
    ∑ t ∈ tripleSet A N, f t =
      ∑ n ∈ Ico N (2 * N), ∑ p ∈ dividingPairs A n, f (p, n) := by
  simp only [tripleSet, dividingPairs, sum_filter, sum_product_right]

private lemma quotient_fiber (A : Finset ℤ) (n : ℕ) (hn : 0 < n) (j : ℤ) (hj : j ≠ 0) :
    (dividingPairs A n).filter (fun p => (p.1 - p.2) / (n : ℤ) = j) =
      (A ×ˢ A).filter (fun p => p.1 - p.2 = j * n) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  ext p
  simp only [dividingPairs, mem_filter]
  constructor
  · rintro ⟨⟨hp, _, hdvd⟩, hquot⟩
    refine ⟨hp, ?_⟩
    rw [← hquot, Int.ediv_mul_cancel hdvd]
  · rintro ⟨hp, hdiff⟩
    have hne : p.1 ≠ p.2 := by
      intro he
      rw [he, sub_self] at hdiff
      exact (mul_ne_zero hj hnz) hdiff.symm
    refine ⟨⟨hp, hne, ⟨j, ?_⟩⟩, ?_⟩
    · rw [hdiff, mul_comm]
    · rw [hdiff, Int.mul_ediv_cancel _ hnz]

private lemma sum_nonzero_differences_le (A : Finset ℤ) (n : ℕ) (hn : 0 < n)
    (J : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j ∈ J.erase 0, (diffCount A (j * n) : ℝ) * f j ≤
      ∑ p ∈ dividingPairs A n, f ((p.1 - p.2) / (n : ℤ)) := by
  let quotient (p : ℤ × ℤ) := (p.1 - p.2) / (n : ℤ)
  calc
    _ = ∑ j ∈ J.erase 0, ∑ _ ∈ (dividingPairs A n).filter (fun p => quotient p = j), f j := by
      refine sum_congr rfl fun j hj => ?_
      change _ = ∑ _ ∈ (dividingPairs A n).filter (fun p => (p.1 - p.2) / (n : ℤ) = j), f j
      rw [quotient_fiber A n hn j (mem_erase.mp hj).1, sum_const, nsmul_eq_mul, diffCount]
    _ = ∑ p ∈ (dividingPairs A n).filter (fun p => quotient p ∈ J.erase 0), f (quotient p) :=
      sum_fiberwise_eq_sum_filter' (dividingPairs A n) (J.erase 0) quotient f
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf (quotient p))

private lemma weightedRow_le_blockNorms (A : Finset ℤ) (M N : ℕ) (hN : 1 ≤ N) (α : ℝ) :
    weightedRow A M N α ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) +
      ∑ t ∈ tripleSet A N,
        ‖dirBlock N ((((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α)‖ := by
  let J := Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
  let U (j : ℤ) := dirBlock N ((j : ℝ) * α)
  have hrow : weightedRow A M N α =
      ∑ n ∈ Ico N (2 * N), ∑ j ∈ J, fejerW (2 * M) j * (diffCount A (j * n) : ℝ) * (U j).re := by
    unfold weightedRow
    rw [sum_comm]
    refine sum_congr rfl fun n' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [U, dirBlock, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show (n : ℝ) * ((j : ℝ) * α) = (j : ℝ) * n * α by ring]
  have hJ0 : (0 : ℤ) ∈ J := by
    change (0 : ℤ) ∈ Icc (-((2 * M : ℕ) : ℤ)) ((2 * M : ℕ) : ℤ)
    rw [mem_Icc]
    omega
  have hdiag (n : ℕ) : fejerW (2 * M) 0 * (diffCount A (0 * n) : ℝ) * (U 0).re =
      (N : ℝ) * (A.card : ℝ) := by
    simp [U, fejerW, diffCount_zero, dirBlock_zero, mul_comm]
  rw [hrow, sum_tripleSet]
  calc
    _ ≤ ∑ n ∈ Ico N (2 * N), ((N : ℝ) * (A.card : ℝ) +
        ∑ p ∈ dividingPairs A n, ‖U ((p.1 - p.2) / (n : ℤ))‖) := by
      refine sum_le_sum fun n hn => ?_
      have hnpos : 0 < n := hN.trans (mem_Ico.mp hn).1
      rw [← add_sum_erase _ _ hJ0, hdiag]
      refine add_le_add le_rfl ((sum_le_sum fun j _ => ?_).trans
        (sum_nonzero_differences_le A n hnpos J (fun j => ‖U j‖) (fun _ => norm_nonneg _)))
      have hW : fejerW (2 * M) j * (U j).re ≤ ‖U j‖ :=
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (fejerW_nonneg _ _)).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (fejerW_le_one (2 * M) j) (norm_nonneg (U j)))
      calc
        _ = (diffCount A (j * n) : ℝ) * (fejerW (2 * M) j * (U j).re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_dyadic_block]

/-- The row is bounded by its diagonal and a single cutoff on the quotient phases. -/
theorem weightedRow_bound (A : Finset ℤ) (M N : ℕ) (hN : 1 ≤ N) (Λ : ℝ) (hΛ : 0 < Λ) (α : ℝ) :
    weightedRow A M N α ≤
      (N : ℝ) * ((N : ℝ) * (A.card : ℝ) + (fineTriples A N α (Λ / (N : ℝ))).card +
        ((tripleSet A N).card : ℝ) / (2 * Λ)) := by
  let θ (t : (ℤ × ℤ) × ℕ) := (((t.1.1 - t.1.2) / (t.2 : ℤ) : ℤ) : ℝ) * α
  let close (t : (ℤ × ℤ) × ℕ) : Prop := |θ t - round (θ t)| ≤ Λ / (N : ℝ)
  have hFine : (tripleSet A N).filter close = fineTriples A N α (Λ / (N : ℝ)) := by
    ext t
    simp only [fineTriples, mem_filter, close, θ]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcut : 0 < Λ / (N : ℝ) := div_pos hΛ hNr
  have hfar (t : (ℤ × ℤ) × ℕ) (ht : ¬ close t) :
      ‖dirBlock N (θ t)‖ ≤ (N : ℝ) / (2 * Λ) := by
    have hdist : Λ / (N : ℝ) < |θ t - round (θ t)| := lt_of_not_ge ht
    have hne : θ t - round (θ t) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hdist
      exact (not_lt_of_ge hcut.le) hdist
    calc
      _ ≤ 1 / (2 * |θ t - round (θ t)|) := dirBlock_norm_le_inv N (θ t) hne
      _ ≤ 1 / (2 * (Λ / (N : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdist.le (by norm_num))
      _ = _ := by field_simp
  have hnorms : ∑ t ∈ tripleSet A N, ‖dirBlock N (θ t)‖ ≤
      (N : ℝ) * (fineTriples A N α (Λ / (N : ℝ))).card +
        ((N : ℝ) / (2 * Λ)) * (tripleSet A N).card := by
    rw [← sum_filter_add_sum_filter_not (tripleSet A N) close]
    refine add_le_add ?_ ?_
    · calc
        _ ≤ ∑ _ ∈ (tripleSet A N).filter close, (N : ℝ) :=
          sum_le_sum fun t _ => dirBlock_norm_le N (θ t)
        _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm, hFine]
    · calc
        _ ≤ ∑ _ ∈ (tripleSet A N).filter (fun t => ¬ close t), (N : ℝ) / (2 * Λ) :=
          sum_le_sum fun t ht => hfar t (mem_filter.mp ht).2
        _ = ((N : ℝ) / (2 * Λ)) * ((tripleSet A N).filter (fun t => ¬ close t)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
          (by positivity)
  calc
    _ ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) + ∑ t ∈ tripleSet A N, ‖dirBlock N (θ t)‖ :=
      weightedRow_le_blockNorms A M N hN α
    _ ≤ (N : ℝ) * ((N : ℝ) * (A.card : ℝ)) +
        ((N : ℝ) * (fineTriples A N α (Λ / (N : ℝ))).card +
          ((N : ℝ) / (2 * Λ)) * (tripleSet A N).card) := add_le_add le_rfl hnorms
    _ = _ := by ring

/-- A uniform divisor bound for the nonzero differences bounds the number of ordered triples. -/
theorem tripleSet_card_le (A : Finset ℤ) (D : ℤ) (N Dv : ℕ) (hA : A ⊆ Icc 0 D)
    (hDv : ∀ h : ℤ, 1 ≤ |h| → |h| ≤ D →
      ((Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ h)).card ≤ Dv) :
    (tripleSet A N).card ≤ Dv * A.card ^ 2 := by
  calc
    _ = ∑ p ∈ A ×ˢ A,
        ((Ico N (2 * N)).filter (fun n : ℕ => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2)).card := by
      simp only [tripleSet, card_eq_sum_ones, sum_filter, sum_product]
    _ ≤ ∑ _ ∈ A ×ˢ A, Dv := by
      refine sum_le_sum fun p hp => ?_
      by_cases he : p.1 = p.2
      · simp [he]
      · have hsub :
            (Ico N (2 * N)).filter (fun n : ℕ => p.1 ≠ p.2 ∧ (n : ℤ) ∣ p.1 - p.2) ⊆
              (Ico N (2 * N)).filter (fun n : ℕ => (n : ℤ) ∣ p.1 - p.2) := by
          intro n hn
          obtain ⟨hn', _, hdvd⟩ := mem_filter.mp hn
          exact mem_filter.mpr ⟨hn', hdvd⟩
        have hx := mem_Icc.mp (hA (mem_product.mp hp).1)
        have hy := mem_Icc.mp (hA (mem_product.mp hp).2)
        refine (card_le_card hsub).trans (hDv (p.1 - p.2) ?_ ?_)
        · have hpos := abs_pos.mpr (sub_ne_zero.mpr he)
          omega
        · rw [abs_le]
          omega
    _ = _ := by simp [sum_const, card_product, pow_two, mul_comm]

end Goldbach
