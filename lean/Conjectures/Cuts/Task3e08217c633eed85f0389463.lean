import Mathlib

/-!
Cut lemma for the no-three-in-line problem (route: prove-a-uniform-net-gain).

For every relative tolerance `η ∈ (0,1)`, every sufficiently large integer `n` admits a
prime `q ≡ 1 [MOD 4]` with `(1-η) n ≤ q ≤ n`.

Method (adapted from `Conjectures.QuadraticPrimes.ApLogSumLower`, which also uses
`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`).  Write
`θ₁ x = ∑ p ≤ x, p ≡ 1 [MOD 4], log p`.  Mathlib's prime number theorem in arithmetic
progressions gives `θ₁ x / x → 1 / φ 4 = 1 / 2`.  With `ε = η / 8`, for `n` large enough
`θ₁ n > (1/2-ε) n` and `θ₁ ⌊(1-η) n⌋₊ < (1/2+ε) (1-η) n ≤ (1/2-ε) n`, so the two sums
differ; hence some prime `p ≡ 1 [MOD 4]` lies in `(⌊(1-η) n⌋₊, n]`, which forces
`(1-η) n < p ≤ n`.  No estimates beyond the PNT in arithmetic progressions are used.
-/

namespace Conjectures.Cuts.Task3e08217c633eed85f0389463_aux

open Finset Real

private theorem exists_prime_one_mod_four_window (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ (∃ k : ℕ, p = 4 * k + 1) ∧ p ≤ n ∧
        (1 - η) * (n : ℝ) ≤ (p : ℝ) := by
  have hη' : 0 < 1 - η := by linarith
  have hη'' : 1 - η ≤ 1 := by linarith
  set ε : ℝ := η / 8
  have hε : 0 < ε := by positivity
  have hpnt := Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 4) (a := 1) (by decide)
  have hφ : ((Nat.totient 4 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    have h4 : Nat.totient 4 = 2 := by decide
    rw [h4]; norm_num
  rw [hφ] at hpnt
  obtain ⟨hloE, hhiE⟩ := tendsto_order.1 hpnt
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 (hloE (1 / 2 - ε) (by linarith))
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 (hhiE (1 / 2 + ε) (by linarith))
  set M : ℝ := max 1 (max X1 X2)
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hMX1 : X1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMX2 : X2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt ((M + 1) / (1 - η))
  refine ⟨N, fun n hn => ?_⟩
  have hnY : (M + 1) / (1 - η) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hy : M + 1 < (n : ℝ) * (1 - η) := (div_lt_iff₀ hη').mp hnY
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbig : M + 1 < (n : ℝ) := by nlinarith
  have hnpos : (0 : ℝ) < n := by linarith
  set m : ℕ := ⌊(1 - η) * (n : ℝ)⌋₊
  have hfloor : (1 - η) * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmM : M < (m : ℝ) := by linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hlo : (1 / 2 - ε) * (n : ℝ) <
      ∑ p ∈ Ioc 0 n with p.Prime ∧ p ≡ 1 [MOD 4], Real.log (p : ℝ) := by
    have h := hX1 (n : ℝ) (by linarith)
    rw [Nat.floor_natCast] at h
    rw [lt_div_iff₀ hnpos] at h
    exact h
  have hhi : ∑ p ∈ Ioc 0 m with p.Prime ∧ p ≡ 1 [MOD 4], Real.log (p : ℝ) <
      (1 / 2 + ε) * ((1 - η) * (n : ℝ)) := by
    have h := hX2 (m : ℝ) (by linarith)
    rw [Nat.floor_natCast] at h
    rw [div_lt_iff₀ hmpos] at h
    have hmle : (m : ℝ) ≤ (1 - η) * (n : ℝ) := Nat.floor_le (mul_nonneg hη'.le hn0)
    have hc : 0 ≤ 1 / 2 + ε := by linarith
    have hstep : (1 / 2 + ε) * (m : ℝ) ≤ (1 / 2 + ε) * ((1 - η) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hmle hc
    linarith
  have hkey : (1 / 2 + ε) * ((1 - η) * (n : ℝ)) ≤ (1 / 2 - ε) * (n : ℝ) := by
    have hpos : 0 < (n : ℝ) * η * (2 + η) / 8 :=
      div_pos (mul_pos (mul_pos hnpos hη0) (by linarith)) (by norm_num)
    have hid : (1 / 2 - ε) * (n : ℝ) - (1 / 2 + ε) * ((1 - η) * (n : ℝ)) =
        (n : ℝ) * η * (2 + η) / 8 := by
      simp only [ε]; ring
    linarith
  have hgt : (∑ p ∈ Ioc 0 m with p.Prime ∧ p ≡ 1 [MOD 4], Real.log (p : ℝ)) <
      ∑ p ∈ Ioc 0 n with p.Prime ∧ p ≡ 1 [MOD 4], Real.log (p : ℝ) := by
    linarith
  have hmn : m ≤ n := by
    have h1 : (m : ℝ) ≤ (1 - η) * (n : ℝ) := Nat.floor_le (mul_nonneg hη'.le hn0)
    have h2 : (1 - η) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast le_trans h1 h2
  have hex : ∃ p ∈ (Finset.Ioc (0 : ℕ) n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]),
      p ∉ (Finset.Ioc (0 : ℕ) m).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]) := by
    by_contra h
    push Not at h
    have hsub : (Finset.Ioc (0 : ℕ) m).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]) ⊆
        (Finset.Ioc (0 : ℕ) n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.Ioc_subset_Ioc_right hmn hp.1, hp.2⟩
    have heq : (Finset.Ioc (0 : ℕ) n).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]) =
        (Finset.Ioc (0 : ℕ) m).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4]) :=
      Finset.ext fun p => ⟨fun hp => h p hp, fun hp => hsub hp⟩
    rw [heq] at hgt
    exact lt_irrefl _ hgt
  obtain ⟨p, hpS, hpT⟩ := hex
  rw [Finset.mem_filter] at hpS hpT
  have hp0 : 0 < p := (Finset.mem_Ioc.mp hpS.1).1
  have hpn : p ≤ n := (Finset.mem_Ioc.mp hpS.1).2
  have hprime : p.Prime := hpS.2.1
  have hmod : p ≡ 1 [MOD 4] := hpS.2.2
  have hpm : m < p := by
    by_contra hle
    exact hpT ⟨Finset.mem_Ioc.mpr ⟨hp0, Nat.le_of_not_lt hle⟩, hprime, hmod⟩
  have hreal : (1 - η) * (n : ℝ) < (p : ℝ) := by
    have h2 : (m : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (hpm : m + 1 ≤ p)
    linarith
  refine ⟨p, hprime, ?_, hpn, le_of_lt hreal⟩
  refine ⟨p / 4, ?_⟩
  have hmod' : p % 4 = 1 % 4 := hmod
  have hdiv := Nat.div_add_mod p 4
  omega

end Conjectures.Cuts.Task3e08217c633eed85f0389463_aux

theorem Conjectures.Cuts.Task3e08217c633eed85f0389463 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 < (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ), Nat.Prime x7 ∧ (∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (1 : ℕ)) ∧ x7 ≤ x5 ∧ ((1 : ℝ) - x1) * ↑x5 ≤ ↑x7 := by
  intro x1 h1 h2
  obtain ⟨N, hN⟩ :=
    Conjectures.Cuts.Task3e08217c633eed85f0389463_aux.exists_prime_one_mod_four_window x1 h1 h2
  exact ⟨N, fun n hn => hN n hn⟩
