import Goldbach.DigitsAssemblyAux

/-!
# Goldbach.DigitsAssembly (module M8 of Theorem D_g)

The assembly of the three headline statements of `Goldbach.DigitsDefs`, each proved from exactly the
interfaces that `DigitsDefs` allows module M8 to use:

* `dg_prime_powers_of (hd : dg_digits) : dg_prime_powers`
* `dg_quantitative_of (he : dg_error) (hm : dg_main) (ht : dg_threshold) : dg_quantitative`
* `dg_target_of (hd : dg_digits) (he : dg_error) (hm : dg_main) (ht : dg_threshold)
    (hs : dg_singular_pos) : dg_target`

Proofs.

* `dg_prime_powers`: `Λ(m) - [m prime] log m = npL m` for every `m`, `npL ≥ 0`, `a ↦ N - a` is
  injective on `A ⊆ [0, N)` with image in `(0, N]`, and `∑_{m ≤ N} npL m ≤ 2 √N log N`
  (`Exc.sum_npL_le`).
* `dg_quantitative`: triangle inequality between `digitLam`, `digitModel`, `𝔖_A(N)(g-1)^k`.
  `dg_main` at `ε/2`; `dg_error`, `N < g^{k+1}` and `log N ≤ (k+1) log g` give
  `|digitLam - digitModel| ≤ (C g^{3/4} (log g)^B (k+1)^B ρ^k)(g-1)^k` with
  `ρ = g^{3/4} M(g)/(g-1) < 1` (`dg_threshold` (i)); `(k+1)^B ρ^k → 0` and `k = ⌊log_g N⌋ → ∞`.
* `dg_target`: `dg_quantitative` at `ε = 1/4` and `𝔖_A(N) ≥ 1/2` give `digitLam ≥ (g-1)^k/4`; with
  `N < g^{k+1}` and `g^{99/100} ≤ g - 1` (`dg_threshold` (iii)) this is `≥ N^{99/100}/(4 g^{99/100})`,
  which beats `2 √N log N` for large `N`; so `digitPrime > 0` and some `a ∈ A` has `N - a` prime,
  and `b ∉ digits_g a` by `dg_digits`.

Pure real analysis lives in `Goldbach.DigitsAssemblyAux`. Everything is in namespace `Goldbach`
(helper lemmas in `Goldbach.DigitsAssembly`).
-/

namespace Goldbach.DigitsAssembly

open Finset Filter Goldbach.Digits

/-- Natural subtraction guard: every element of `dset g b N` is `< N` (from `dg_digits`). -/
theorem dset_lt {g b N : ℕ} (hd : dg_digits) (hg : 2 ≤ g) (hb : b < g) (hN : 1 ≤ N) :
    ∀ a ∈ dset g b N, a < N := by
  intro a ha
  have h1 := (hd g b (kdig g N) hg hb).2.1 ha
  have h2 : g ^ kdig g N ≤ N := Nat.pow_log_le_self g (by omega)
  exact lt_of_lt_of_le (Finset.mem_range.1 h1) h2

/-- `Λ(N - a) - [N - a prime] log(N - a)` summed over `A` is the sum of `npL (N - a)`. -/
theorem lam_sub_prime (g b N : ℕ) :
    digitLam g b N - digitPrime g b N = ∑ a ∈ dset g b N, Exc.npL (N - a) := by
  unfold digitLam digitPrime
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hp : (N - a).Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    simp [Exc.npL, hp]
  · rw [if_neg hp, Exc.npL_of_not_prime hp]
    ring

/-- `∑_{a ∈ A} npL (N - a) ≤ ∑_{m ∈ (0, N]} npL m` when `A ⊆ [0, N)`. -/
theorem sum_npL_dset_le {g b N : ℕ} (hlt : ∀ a ∈ dset g b N, a < N) :
    ∑ a ∈ dset g b N, Exc.npL (N - a) ≤ ∑ m ∈ Ioc 0 N, Exc.npL m := by
  have hinj : Set.InjOn (fun a => N - a) (dset g b N : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hlt x (Finset.mem_coe.1 hx)
    have h2 := hlt y (Finset.mem_coe.1 hy)
    simp only at hxy
    omega
  calc ∑ a ∈ dset g b N, Exc.npL (N - a)
      = ∑ m ∈ (dset g b N).image (fun a => N - a), Exc.npL m := (Finset.sum_image hinj).symm
    _ ≤ ∑ m ∈ Ioc 0 N, Exc.npL m := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => Exc.npL_nonneg m)
        intro m hm
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
        have := hlt a ha
        exact Finset.mem_Ioc.2 ⟨by omega, by omega⟩

end Goldbach.DigitsAssembly

namespace Goldbach

open Finset Filter Goldbach.Digits Goldbach.DigitsAssembly

/-- Proper prime powers cost at most `2 √N log N`; on primes `Λ = log`. -/
theorem dg_prime_powers_of (hd : dg_digits) : dg_prime_powers := by
  intro g b N hg hb hN
  have hlt := dset_lt hd hg hb hN
  rw [lam_sub_prime]
  exact ⟨Finset.sum_nonneg (fun a _ => Exc.npL_nonneg _),
    (sum_npL_dset_le hlt).trans (Exc.sum_npL_le hN)⟩

/-- Under GRH the digit-restricted von Mangoldt sum is `𝔖_A(N)(g-1)^k (1 + o(1))`. -/
theorem dg_quantitative_of (he : dg_error) (hm : dg_main) (ht : dg_threshold) :
    dg_quantitative := by
  intro H g b hg hb ε hε
  obtain ⟨C, B, hC, herr⟩ := he H
  have hg3 : 3 ≤ g := le_trans (by norm_num) hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast (by omega : 2 ≤ g)
  obtain ⟨hρ, -, -⟩ := ht g hg
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hGpos : 0 < (g : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hg0 _
  have hlogg : 0 ≤ Real.log g := Real.log_natCast_nonneg g
  have hMpos : 0 < Mbound g := by unfold Mbound; linarith
  have hρ0 : 0 < (g : ℝ) ^ (3 / 4 : ℝ) * Mbound g / ((g : ℝ) - 1) := by positivity
  have hρ1 : (g : ℝ) ^ (3 / 4 : ℝ) * Mbound g / ((g : ℝ) - 1) < 1 := by
    rw [div_lt_one hg1]
    exact hρ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (decay_aux hρ0 hρ1 B (C * (g : ℝ) ^ (3 / 4 : ℝ) * Real.log g ^ B) (ε / 2) (half_pos hε))
  filter_upwards [hm g b hg hb (ε / 2) (half_pos hε), eventually_ge_atTop (16 ^ 12),
    eventually_ge_atTop g, eventually_ge_atTop (g ^ k₀)] with N hmain h16 hgN hk
  have hk0 : k₀ ≤ kdig g N := Nat.le_log_of_pow_le (by omega) hk
  have hNlt : N < g ^ (kdig g N + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hN1 : 1 ≤ N := by omega
  have h1 := herr g b N hg3 hb h16 hgN
  have h2 := err_rel (g := g) (N := N) (k := kdig g N) (B := B) (C := C) (M := Mbound g)
    (by omega) hC.le hMpos.le hNlt hN1
  have h3 := hk₀ (kdig g N) hk0
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hg1.le (kdig g N))
  have h5 : |digitLam g b N - digitModel g b N| ≤ ε / 2 * ((g : ℝ) - 1) ^ kdig g N :=
    h1.trans (h2.trans h4)
  calc |digitLam g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N|
      ≤ |digitLam g b N - digitModel g b N| +
        |digitModel g b N - singA g b N * ((g : ℝ) - 1) ^ kdig g N| := abs_sub_le _ _ _
    _ ≤ ε / 2 * ((g : ℝ) - 1) ^ kdig g N + ε / 2 * ((g : ℝ) - 1) ^ kdig g N :=
        add_le_add h5 hmain
    _ = ε * ((g : ℝ) - 1) ^ kdig g N := by ring

/-- Existence: under GRH, for `g ≥ 10^5` and any `b < g`, every large `N` is `p + a` with `p` prime
and `b ∉ digits_g a`. -/
theorem dg_target_of (hd : dg_digits) (he : dg_error) (hm : dg_main) (ht : dg_threshold)
    (hs : dg_singular_pos) : dg_target := by
  intro H g b hg hb
  have hg3 : 3 ≤ g := le_trans (by norm_num) hg
  have hg2 : 2 ≤ g := by omega
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg2' : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
  have hq := dg_quantitative_of he hm ht H g b hg hb (1 / 4) (by norm_num)
  have hpp := dg_prime_powers_of hd
  obtain ⟨-, -, h99⟩ := ht g hg
  have hγ : 0 < (g : ℝ) ^ (99 / 100 : ℝ) := Real.rpow_pos_of_pos hg0 _
  have hbig := big_aux (c := 8 * (g : ℝ) ^ (99 / 100 : ℝ)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hq.and (hbig.and (eventually_ge_atTop g)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hq', hbig', hgN⟩ := hN₀ N hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlt := dset_lt hd hg2 hb hN1
  have hsing := hs g b N hg3 hb hgN
  have hP : 0 ≤ ((g : ℝ) - 1) ^ kdig g N := pow_nonneg hg1.le _
  -- `digitLam ≥ (g-1)^k / 4`
  have hlam : 1 / 4 * ((g : ℝ) - 1) ^ kdig g N ≤ digitLam g b N := by
    have h1 := (abs_le.1 hq').1
    have h2 := mul_le_mul_of_nonneg_right hsing hP
    linarith
  -- `(g-1)^k γ ≥ N^{99/100}`
  have hA := pow_lower (g := g) (N := N) (k := kdig g N) (by omega) h99
    (Nat.lt_pow_succ_log_self (by omega) N)
  have hC' : (N : ℝ) ^ (99 / 100 : ℝ) = Real.sqrt N * (N : ℝ) ^ (49 / 100 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num
  have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have h6 : Real.sqrt N * (8 * (g : ℝ) ^ (99 / 100 : ℝ) * Real.log N) <
      (N : ℝ) ^ (99 / 100 : ℝ) := by
    rw [hC']
    exact mul_lt_mul_of_pos_left hbig' hs0
  have h7 : (8 * Real.sqrt N * Real.log N) * (g : ℝ) ^ (99 / 100 : ℝ) <
      ((g : ℝ) - 1) ^ kdig g N * (g : ℝ) ^ (99 / 100 : ℝ) := by
    nlinarith [h6, hA]
  have h8 : 8 * Real.sqrt N * Real.log N < ((g : ℝ) - 1) ^ kdig g N :=
    lt_of_mul_lt_mul_right h7 hγ.le
  -- `digitPrime > 0`
  obtain ⟨hpp1, hpp2⟩ := hpp g b N hg2 hb hN1
  have hpos : 0 < digitPrime g b N := by linarith
  have hex : ∃ a ∈ dset g b N, (N - a).Prime := by
    by_contra hne
    have h0 : digitPrime g b N = 0 := by
      unfold digitPrime
      refine Finset.sum_eq_zero (fun a ha => ?_)
      exact (hne ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩).elim
    linarith
  obtain ⟨a, ha, hprime⟩ := hex
  refine ⟨N - a, a, hprime, (hd g b (kdig g N) hg2 hb).2.2.1 a ha, ?_⟩
  have := hlt a ha
  omega

/-- Plumbing check (no declaration is added): the whole assembly from the five allowed
hypotheses, the shape in which the final join `Goldbach.Digits` consumes this module. -/
example (hd : dg_digits) (he : dg_error) (hm : dg_main) (ht : dg_threshold)
    (hs : dg_singular_pos) : dg_target ∧ dg_quantitative ∧ dg_prime_powers :=
  ⟨dg_target_of hd he hm ht hs, dg_quantitative_of he hm ht, dg_prime_powers_of hd⟩

end Goldbach
