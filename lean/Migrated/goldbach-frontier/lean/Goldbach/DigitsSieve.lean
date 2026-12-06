import Goldbach.DigitsDefs
import Goldbach.DigitsSieveAuxKernel
import Goldbach.DigitsSieveAuxSep

/-!
# Goldbach.DigitsSieve (module M6): the discrete large sieve for the digit transform

`dg_large_sieve_of : dg_large_sieve` from `dg_split`, `dg_digits`, `dg_moment`.

Route (all steps proved in the `Goldbach.DigitsSieveAux*` files or here):

1. `S_k(θ) = S_j(θ) S_{k-j}(g^j θ)` (`dg_split`) and `‖S_{k-j}‖ ≤ (g-1)^{k-j}` (`dg_digits`), so
   `‖S_k(x)‖ ≤ (g-1)^{k-j} ‖S_j(x)‖`.
2. `A_j ⊆ [0, g^j)` (`dg_digits`).  `large_sieve_abstract` (`DigitsSieveAuxKernel`: inversion on
   `ℤ/D`, `D = g^j`, Dirichlet kernel bound, `farey_count` of `DigitsSieveAuxFarey`) gives, for
   points that are `1/N`-separated modulo `1` with `N = R² ≤ D`,
   `∑_x ‖S_j(x)‖ ≤ (3 + log N) ∑_{ℓ<D} ‖S_j(ℓ/D)‖`.
3. The Farey points `h/q`, `q ≤ R`, `gcd(h, q) = 1` are `1/R²`-separated (`farey_sep`,
   `DigitsSieveAuxSep`).
4. `∑_{ℓ<D} ‖S_j(ℓ/D)‖ = D · moment g b j j 1 ≤ D M^j` (`dg_moment` at `(k, K, p) = (j, j, 1)`).
-/

namespace Goldbach

open Finset Filter
open Goldbach.Digits
open Goldbach.DigitsSieve

/-- **M6.** The discrete large sieve over the Farey points of order `R ≤ g^{j/2}`. -/
theorem dg_large_sieve_of (hs : dg_split) (hd : dg_digits) (hm : dg_moment) :
    dg_large_sieve := by
  intro g b k j R M hg hb hjk hR hRj hM
  have hg0 : 0 < g := by omega
  have hD : 0 < g ^ j := pow_pos hg0 j
  have hN : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  -- Step 1: peel off the high digits
  have hA : ∀ x : ℝ,
      ‖digitSum g b k x‖ ≤ ((g : ℝ) - 1) ^ (k - j) * ‖digitSum g b j x‖ := by
    intro x
    have h1 := (hs g b j (k - j) x).1
    rw [Nat.add_sub_of_le hjk] at h1
    rw [h1, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hd g b (k - j) hg hb).2.2.2 _) (norm_nonneg _)
  have hsub : digitSet g b j ⊆ range (g ^ j) := (hd g b j hg hb).2.1
  -- the Farey pairs `(q, h)`
  obtain ⟨r, hr_def⟩ : ∃ r : Finset (ℕ × ℕ), r =
      (Icc 1 R ×ˢ range R).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) := ⟨_, rfl⟩
  have hr : ∀ p : ℕ × ℕ, p ∈ r ↔
      p.1 ∈ Icc 1 R ∧ p.2 ∈ (range p.1).filter (fun h => Nat.Coprime h p.1) := by
    intro p
    simp only [hr_def, mem_filter, mem_product, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h4, h5⟩
    · rintro ⟨⟨h1, h2⟩, h4, h5⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4, h5⟩
  have hsum : ∑ q ∈ Icc 1 R, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖digitSum g b k ((h : ℝ) / q)‖ = ∑ p ∈ r, ‖digitSum g b k ((p.2 : ℝ) / p.1)‖ :=
    (sum_finset_product' r (Icc 1 R) (fun q => (range q).filter (fun h => Nat.Coprime h q)) hr
      (f := fun q h => ‖digitSum g b k ((h : ℝ) / q)‖)).symm
  rw [hsum]
  -- Step 3: separation
  have hsep : ∀ p ∈ r, ∀ p' ∈ r, p ≠ p' → ∀ n : ℤ,
      (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ |(p.2 : ℝ) / p.1 - (p'.2 : ℝ) / p'.1 - n| := by
    intro p hp p' hp' hne n
    obtain ⟨q, h⟩ := p
    obtain ⟨q', h'⟩ := p'
    have h1 := (hr (q, h)).1 hp
    have h2 := (hr (q', h')).1 hp'
    simp only [mem_filter, mem_Icc, mem_range] at h1 h2
    exact farey_sep R q h q' h' h1.1.1 h1.1.2 h1.2.1 h1.2.2 h2.1.1 h2.1.2 h2.2.1 h2.2.2 hne n
  -- Step 2: the abstract large sieve
  have hLS := large_sieve_abstract r (fun p => (p.2 : ℝ) / p.1) (R ^ 2) hN hsep
    (digitSet g b j) (g ^ j) hD hsub hRj
  -- Step 4: the moment
  have hmom : ∑ ℓ ∈ range (g ^ j), ‖digitSum g b j ((ℓ : ℝ) / ((g ^ j : ℕ) : ℝ))‖ ≤
      ((g ^ j : ℕ) : ℝ) * M ^ j := by
    have h := hm g b j j 1 M hg one_pos le_rfl hM
    unfold moment at h
    simp only [Real.rpow_one] at h
    rw [div_le_iff₀ (by exact_mod_cast hD)] at h
    linarith
  have hlog : Real.log ((R ^ 2 : ℕ) : ℝ) = 2 * Real.log R := by
    rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlogR : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR)
  calc ∑ p ∈ r, ‖digitSum g b k ((p.2 : ℝ) / p.1)‖
      ≤ ∑ p ∈ r, ((g : ℝ) - 1) ^ (k - j) * ‖digitSum g b j ((p.2 : ℝ) / p.1)‖ :=
        sum_le_sum (fun p _ => hA _)
    _ = ((g : ℝ) - 1) ^ (k - j) * ∑ p ∈ r, ‖digitSum g b j ((p.2 : ℝ) / p.1)‖ := by
        rw [mul_sum]
    _ ≤ ((g : ℝ) - 1) ^ (k - j) * ((3 + Real.log ((R ^ 2 : ℕ) : ℝ)) *
          ∑ ℓ ∈ range (g ^ j), ‖digitSum g b j ((ℓ : ℝ) / ((g ^ j : ℕ) : ℝ))‖) :=
        mul_le_mul_of_nonneg_left hLS (pow_nonneg hg1 _)
    _ ≤ ((g : ℝ) - 1) ^ (k - j) * ((3 + Real.log ((R ^ 2 : ℕ) : ℝ)) *
          (((g ^ j : ℕ) : ℝ) * M ^ j)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hg1 _)
        refine mul_le_mul_of_nonneg_left hmom ?_
        rw [hlog]; linarith
    _ = (3 + 2 * Real.log R) * ((g : ℝ) - 1) ^ (k - j) * (g : ℝ) ^ j * M ^ j := by
        rw [hlog, Nat.cast_pow]; ring

end Goldbach
