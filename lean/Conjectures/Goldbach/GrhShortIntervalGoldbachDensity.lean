import Mathlib
import Conjectures.Goldbach.WheelCoarseMean
import Conjectures.Goldbach.LogCorrelationIff

/-!
# Goldbach numbers in short intervals under GRH

The verified wheel mean `Conjectures.Goldbach.WheelCoarseMean` gives, under GRH, a lower
bound for the sum of the prime logarithmic representation function `R` over an
arithmetic progression `N, N + W, …, N + (H − 1)W`.  Specialising to `W = 2` and
combining with the elementary upper bound `R m ≤ (log 4) m log m` shows that a
positive proportion (up to a logarithm) of the even numbers in `[N, N + 2H)` are sums
of two primes as soon as `H ≥ N^(2/3)`.  The last theorem is the explicit form of
this statement.
-/

open scoped BigOperators

namespace Conjectures.Goldbach
namespace GrhShortInterval

open Finset Classical

/-- The prime logarithmic weight. -/
noncomputable def w (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0

/-- The prime logarithmic representation function. -/
noncomputable def R (n : ℕ) : ℝ := Finset.sum (Finset.range (n + 1)) (fun p => w p * w (n - p))

lemma w_nonneg (k : ℕ) : 0 ≤ w k := by
  dsimp [w]
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

lemma w_le_log {k m : ℕ} (hk : k ≤ m) (hm : 1 ≤ m) : w k ≤ Real.log (m : ℝ) := by
  dsimp [w]
  split_ifs with h
  · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast h.one_lt
    have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    exact Real.log_le_log (by linarith) hkm
  · exact Real.log_nonneg (by exact_mod_cast hm)

lemma R_nonneg (n : ℕ) : 0 ≤ R n :=
  Finset.sum_nonneg fun p _ => mul_nonneg (w_nonneg p) (w_nonneg (n - p))

/-- The Chebyshev bound `θ(m) ≤ (log 4) m` in the form needed below. -/
lemma sum_w_le (m : ℕ) : (∑ p ∈ Finset.range (m + 1), w p) ≤ Real.log 4 * (m : ℝ) := by
  have h1 : (∑ p ∈ Finset.range (m + 1), w p) =
      ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
    have hw : ∀ p, w p = if Nat.Prime p then Real.log (p : ℝ) else 0 := fun p => rfl
    simp_rw [hw]
    exact (Finset.sum_filter Nat.Prime (fun p => Real.log (p : ℝ))
      (s := Finset.range (m + 1))).symm
  have hsub : (Finset.range (m + 1)).filter Nat.Prime ⊆ (Finset.Icc 0 m).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have h2 : (∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Chebyshev.theta (m : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hpr : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  rw [h1]
  exact h2.trans (Chebyshev.theta_le_log4_mul_x (by positivity))

lemma R_le (m : ℕ) (hm : 1 ≤ m) : R m ≤ Real.log 4 * (m : ℝ) * Real.log (m : ℝ) := by
  have hR : R m ≤ (∑ p ∈ Finset.range (m + 1), w p) * Real.log (m : ℝ) := by
    calc R m = ∑ p ∈ Finset.range (m + 1), w p * w (m - p) := rfl
      _ ≤ ∑ p ∈ Finset.range (m + 1), w p * Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpm : p ≤ m := by have := Finset.mem_range.mp hp; omega
          have hmp : m - p ≤ m := Nat.sub_le _ _
          exact mul_le_mul_of_nonneg_left (w_le_log hmp hm) (w_nonneg p)
      _ = (∑ p ∈ Finset.range (m + 1), w p) * Real.log (m : ℝ) := by rw [← Finset.sum_mul]
  have hθ := sum_w_le m
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have hsum : 0 ≤ (∑ p ∈ Finset.range (m + 1), w p) := Finset.sum_nonneg fun p _ => w_nonneg p
  nlinarith

/-- Under GRH, for every sufficiently large even `N` and every `H` with
`N^2 ≤ H^3` and `2H ≤ N`, at least `H / (32 log(2N))` of the even numbers
`N, N + 2, …, N + 2(H − 1)` are sums of two primes. -/
theorem grh_short_interval_goldbach_density
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → Even N → N ^ 2 ≤ H ^ 3 → 2 * H ≤ N →
      (((Finset.range H).filter (fun h => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        p + q = N + 2 * h)).card : ℝ) ≥ (H : ℝ) / (32 * Real.log (2 * (N : ℝ))) := by
  obtain ⟨N₀, hW⟩ := WheelCoarseMean hGRH
  refine ⟨max N₀ 4096, ?_⟩
  intro N H hN heven hH1 hH2
  have hN0 : N₀ ≤ N := (Nat.le_max_left _ _).trans hN
  have hN4 : 4096 ≤ N := (Nat.le_max_right _ _).trans hN
  have hNpos : 0 < N := by omega
  have hN4R : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hU : 1 ≤ ((Finset.range 2).filter (fun a => Nat.Coprime a 2 ∧
      Nat.Coprime (N + 2 - a) 2)).card := by
    have hmem : (1 : ℕ) ∈ (Finset.range 2).filter (fun a => Nat.Coprime a 2 ∧
        Nat.Coprime (N + 2 - a) 2) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by decide, ?_⟩
      have hnd : ¬ (2 : ℕ) ∣ N + 2 - 1 := by
        obtain ⟨k, rfl⟩ := heven
        omega
      exact Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr hnd)
    exact Finset.one_le_card.mpr ⟨1, hmem⟩
  have hW' := hW N 2 H hN0 heven (by omega) (by decide) Nat.squarefree_two
    (by omega) hH1 hH2
  have hcard : (1 : ℝ) ≤ (((Finset.range 2).filter (fun a => Nat.Coprime a 2 ∧
      Nat.Coprime (N + 2 - a) 2)).card : ℝ) := by exact_mod_cast hU
  have ht2 : (Nat.totient 2 : ℝ) = 1 := by norm_num
  have hstep : (N : ℝ) * (H : ℝ) * 2 ≤
      16 * (∑ h ∈ Finset.range H, R (N + h * 2)) := by
    calc (N : ℝ) * (H : ℝ) * 2 = (N : ℝ) * (H : ℝ) * 2 * 1 := by ring
      _ ≤ (N : ℝ) * (H : ℝ) * 2 * (((Finset.range 2).filter (fun a => Nat.Coprime a 2 ∧
            Nat.Coprime (N + 2 - a) 2)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ 16 * (Nat.totient 2 : ℝ) ^ 2 * (∑ h ∈ Finset.range H, R (N + h * 2)) := hW'
      _ = 16 * (∑ h ∈ Finset.range H, R (N + h * 2)) := by rw [ht2]; ring
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  set M : ℝ := Real.log 4 * (2 * (N : ℝ)) * Real.log (2 * (N : ℝ))
  have hRle : ∀ h : ℕ, h < H → R (N + h * 2) ≤ M := by
    intro h hh
    have hm : N + h * 2 ≤ 2 * N := by omega
    have hm1 : 1 ≤ N + h * 2 := by omega
    have h1 := R_le (N + h * 2) hm1
    have h2 : ((N + h * 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm
    have h3 : Real.log ((N + h * 2 : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) h2
    have h4 : 0 ≤ Real.log ((N + h * 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have h5 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h6 : Real.log 4 * ((N + h * 2 : ℕ) : ℝ) ≤ Real.log 4 * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 h5
    have h7 : Real.log 4 * ((N + h * 2 : ℕ) : ℝ) * Real.log ((N + h * 2 : ℕ) : ℝ) ≤
        Real.log 4 * (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) :=
      mul_le_mul h6 h3 h4 (by positivity)
    linarith [h1, h7]
  set S := (Finset.range H).filter (fun h => 0 < R (N + h * 2))
  have hsumS : (∑ h ∈ Finset.range H, R (N + h * 2)) ≤ (S.card : ℝ) * M := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range H)
      (fun h => 0 < R (N + h * 2)) (fun h => R (N + h * 2))
    have hzero : (∑ h ∈ (Finset.range H).filter (fun h => ¬ 0 < R (N + h * 2)),
        R (N + h * 2)) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      have hnn : R (N + h * 2) ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hh).2
      have hnn2 : 0 ≤ R (N + h * 2) := R_nonneg _
      linarith
    rw [← hsplit, hzero, add_zero]
    calc (∑ h ∈ S, R (N + h * 2)) ≤ ∑ _h ∈ S, M :=
        Finset.sum_le_sum fun h hh => hRle h (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
      _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfinal : (H : ℝ) ≤ 32 * (S.card : ℝ) * Real.log (2 * (N : ℝ)) := by
    have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : (N : ℝ) * (H : ℝ) * 2 ≤ 16 * ((S.card : ℝ) * M) := by linarith [hstep, hsumS]
    have hMeq : M = Real.log 4 * 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by dsimp [M]; ring
    rw [hMeq] at h1
    have h2 : (N : ℝ) * ((H : ℝ) * 2) ≤
        (N : ℝ) * (16 * ((S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ))))) := by
      have heq1 : (N : ℝ) * (H : ℝ) * 2 = (N : ℝ) * ((H : ℝ) * 2) := by ring
      have heq2 : 16 * ((S.card : ℝ) * (Real.log 4 * 2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) =
          (N : ℝ) * (16 * ((S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ))))) := by ring
      linarith [h1, heq1, heq2]
    have h3 : (H : ℝ) * 2 ≤
        16 * ((S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ)))) :=
      le_of_mul_le_mul_left h2 hNposR
    have h5 : Real.log 4 * 2 * Real.log (2 * (N : ℝ)) ≤ 2 * 2 * Real.log (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hlog4]) (Real.log_nonneg (by linarith))
    have h6 : (S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ))) ≤
        (S.card : ℝ) * (2 * 2 * Real.log (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (S.card : ℝ) * (2 * 2 * Real.log (2 * (N : ℝ))) =
        4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))) := by ring
    linarith [h3, h6, h7]
  have hS_eq : S = (Finset.range H).filter (fun h => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p + q = N + 2 * h) := by
    refine Finset.filter_congr fun h _ => ?_
    have hcomm : N + 2 * h = N + h * 2 := by omega
    rw [hcomm]
    exact LogCorrelationIff (N + h * 2)
  rw [← hS_eq]
  have hlogpos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  rw [ge_iff_le, div_le_iff₀ (by positivity)]
  linarith

/-- Under GRH every interval `[N, N + 2N^(2/3) + 2]` with `N` a large even number
contains a sum of two primes. -/
theorem grh_goldbach_in_short_interval
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N ≤ p + q ∧
        ((p + q : ℕ) : ℝ) ≤ (N : ℝ) + 2 * ((N : ℝ) ^ (2 / 3 : ℝ) + 1) := by
  obtain ⟨N₀, hD⟩ := grh_short_interval_goldbach_density hGRH
  refine ⟨max N₀ 64, ?_⟩
  intro N hN heven
  have hN0 : N₀ ≤ N := (Nat.le_max_left _ _).trans hN
  have hN64 : 64 ≤ N := (Nat.le_max_right _ _).trans hN
  have hN64R : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN64
  set H := ⌈(N : ℝ) ^ (2 / 3 : ℝ)⌉₊
  have hcube : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hH1 : N ^ 2 ≤ H ^ 3 := by
    have hHge : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (H : ℝ) := Nat.le_ceil _
    have h1 : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ (H : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hHge 3
    have hH3 : (H : ℝ) ^ 3 = ((H ^ 3 : ℕ) : ℝ) := by push_cast; ring
    rw [hcube, hH3] at h1
    exact_mod_cast h1
  have hH2 : 2 * H ≤ N := by
    have hHlt : (H : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h23 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) / 4 := by
      have hr : ((N : ℝ) / 4) ^ 3 = (N : ℝ) ^ 3 / 64 := by ring
      have hle : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 / 64 := by nlinarith
      have h3 : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 3 ≤ ((N : ℝ) / 4) ^ 3 := by
        rw [hcube, hr]
        exact hle
      exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
        (by positivity : (0 : ℝ) ≤ (N : ℝ) / 4) h3
    have h2 : (2 : ℝ) * (H : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  have hD := hD N H hN0 heven hH1 hH2
  have hHpos : 0 < (H : ℝ) := by
    have hpos : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < H := Nat.ceil_pos.mpr hpos
    positivity
  have hcardpos : 0 < (((Finset.range H).filter (fun h => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p + q = N + 2 * h)).card : ℝ) := by
    have hlogpos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
    have : (0 : ℝ) < (H : ℝ) / (32 * Real.log (2 * (N : ℝ))) := div_pos hHpos (by positivity)
    linarith
  obtain ⟨h, hh⟩ := Finset.card_pos.mp (by exact_mod_cast hcardpos)
  rw [Finset.mem_filter] at hh
  rcases hh.2 with ⟨p, q, hp, hq, hpq⟩
  refine ⟨p, q, hp, hq, ?_, ?_⟩
  · omega
  · have hhlt : (h : ℝ) < (H : ℝ) := by exact_mod_cast (Finset.mem_range.mp hh.1)
    have hval : ((p + q : ℕ) : ℝ) = (N : ℝ) + 2 * (h : ℝ) := by exact_mod_cast hpq
    have hHlt : (H : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith

/-- The same statement along an arbitrary even squarefree wheel modulus `W`: under GRH,
for every large even `N` and every `W`, `H` with `W^12 ≤ N`, `N^2 ≤ H^3` and `W·H ≤ N`,
at least `H·W·#U / (64 φ(W)^2 log(2N))` of `N, N + W, …, N + (H − 1)W` are sums of two
primes, where `U` is the set of residue classes `a` mod `W` with `a` and `N + W − a`
coprime to `W`. -/
theorem grh_goldbach_density_in_progression
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ N₀ : ℕ, ∀ N W H : ℕ, N₀ ≤ N → Even N → 2 ≤ W → Even W → Squarefree W → W ^ 12 ≤ N →
      N ^ 2 ≤ H ^ 3 → W * H ≤ N →
      (((Finset.range H).filter (fun h => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
        p + q = N + h * W)).card : ℝ) ≥
        (H : ℝ) * (W : ℝ) * (((Finset.range W).filter (fun a => Nat.Coprime a W ∧
          Nat.Coprime (N + W - a) W)).card : ℝ) /
          (64 * (Nat.totient W : ℝ) ^ 2 * Real.log (2 * (N : ℝ))) := by
  obtain ⟨N₀, hW⟩ := WheelCoarseMean hGRH
  refine ⟨max N₀ 4096, ?_⟩
  intro N W H hN heven hW2 hWeven hWsq hW12 hH1 hH2
  have hN0 : N₀ ≤ N := (Nat.le_max_left _ _).trans hN
  have hN4 : 4096 ≤ N := (Nat.le_max_right _ _).trans hN
  have hN4R : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hW' := hW N W H hN0 heven hW2 hWeven hWsq hW12 hH1 hH2
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  set M : ℝ := Real.log 4 * (2 * (N : ℝ)) * Real.log (2 * (N : ℝ))
  have hRle : ∀ h : ℕ, h < H → R (N + h * W) ≤ M := by
    intro h hh
    have hhw : h * W ≤ H * W := Nat.mul_le_mul_right W (Nat.le_of_lt hh)
    have hHW : H * W = W * H := Nat.mul_comm H W
    have hm : N + h * W ≤ 2 * N := by omega
    have hm1 : 1 ≤ N + h * W := by omega
    have h1 := R_le (N + h * W) hm1
    have h2 : ((N + h * W : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm
    have h3 : Real.log ((N + h * W : ℕ) : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (by positivity) h2
    have h4 : 0 ≤ Real.log ((N + h * W : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have h5 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h6 : Real.log 4 * ((N + h * W : ℕ) : ℝ) ≤ Real.log 4 * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 h5
    have h7 : Real.log 4 * ((N + h * W : ℕ) : ℝ) * Real.log ((N + h * W : ℕ) : ℝ) ≤
        Real.log 4 * (2 * (N : ℝ)) * Real.log (2 * (N : ℝ)) :=
      mul_le_mul h6 h3 h4 (by positivity)
    linarith [h1, h7]
  set S := (Finset.range H).filter (fun h => 0 < R (N + h * W))
  have hsumS : (∑ h ∈ Finset.range H, R (N + h * W)) ≤ (S.card : ℝ) * M := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range H)
      (fun h => 0 < R (N + h * W)) (fun h => R (N + h * W))
    have hzero : (∑ h ∈ (Finset.range H).filter (fun h => ¬ 0 < R (N + h * W)),
        R (N + h * W)) = 0 := by
      refine Finset.sum_eq_zero fun h hh => ?_
      have hnn : R (N + h * W) ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hh).2
      have hnn2 : 0 ≤ R (N + h * W) := R_nonneg _
      linarith
    rw [← hsplit, hzero, add_zero]
    calc (∑ h ∈ S, R (N + h * W)) ≤ ∑ _h ∈ S, M :=
        Finset.sum_le_sum fun h hh => hRle h (Finset.mem_range.mp (Finset.mem_filter.mp hh).1)
      _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  set U := (Finset.range W).filter (fun a => Nat.Coprime a W ∧ Nat.Coprime (N + W - a) W)
  have hstep : (N : ℝ) * (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
      16 * (Nat.totient W : ℝ) ^ 2 * ((S.card : ℝ) * M) := by
    have h1 : (N : ℝ) * (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
        16 * (Nat.totient W : ℝ) ^ 2 * (∑ h ∈ Finset.range H, R (N + h * W)) := hW'
    have h2 : (∑ h ∈ Finset.range H, R (N + h * W)) ≤ (S.card : ℝ) * M := hsumS
    have h3 : 0 ≤ (16 : ℝ) * (Nat.totient W : ℝ) ^ 2 := by positivity
    nlinarith
  have hφpos : 0 < (Nat.totient W : ℝ) := by
    have : 0 < Nat.totient W := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
  have hMeq : M = Real.log 4 * 2 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by dsimp [M]; ring
  have hfinal : (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
      64 * (Nat.totient W : ℝ) ^ 2 * (S.card : ℝ) * Real.log (2 * (N : ℝ)) := by
    rw [hMeq] at hstep
    have h5 : Real.log 4 * 2 * Real.log (2 * (N : ℝ)) ≤ 2 * 2 * Real.log (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hlog4]) (Real.log_nonneg (by linarith))
    have h6 : (S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ))) ≤
        (S.card : ℝ) * (2 * 2 * Real.log (2 * (N : ℝ))) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have h7 : (S.card : ℝ) * (2 * 2 * Real.log (2 * (N : ℝ))) =
        4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))) := by ring
    have hX : (S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ))) ≤
        4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))) := by linarith [h6, h7]
    have h9 : (S.card : ℝ) * (Real.log 4 * 2 * (N : ℝ) * Real.log (2 * (N : ℝ))) =
        (N : ℝ) * ((S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ)))) := by ring
    have hA : (N : ℝ) * (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
        16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) * ((S.card : ℝ) *
          (Real.log 4 * 2 * Real.log (2 * (N : ℝ))))) := by
      have h9' : 16 * (Nat.totient W : ℝ) ^ 2 * ((S.card : ℝ) *
          (Real.log 4 * 2 * (N : ℝ) * Real.log (2 * (N : ℝ)))) =
          16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) * ((S.card : ℝ) *
            (Real.log 4 * 2 * Real.log (2 * (N : ℝ))))) := by rw [h9]
      linarith [hstep, h9']
    have hB : (N : ℝ) * ((S.card : ℝ) * (Real.log 4 * 2 * Real.log (2 * (N : ℝ)))) ≤
        (N : ℝ) * (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ)))) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have hC : 16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) * ((S.card : ℝ) *
          (Real.log 4 * 2 * Real.log (2 * (N : ℝ))))) ≤
        16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) * (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))))) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h8 : (N : ℝ) * (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
        16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) *
          (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))))) := hA.trans hC
    have h10 : (N : ℝ) * ((H : ℝ) * (W : ℝ) * ((U).card : ℝ)) ≤
        (N : ℝ) * (16 * (Nat.totient W : ℝ) ^ 2 *
          (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))))) := by
      have heq1 : (N : ℝ) * (H : ℝ) * (W : ℝ) * ((U).card : ℝ) =
          (N : ℝ) * ((H : ℝ) * (W : ℝ) * ((U).card : ℝ)) := by ring
      have heq2 : 16 * (Nat.totient W : ℝ) ^ 2 * ((N : ℝ) *
          (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))))) =
          (N : ℝ) * (16 * (Nat.totient W : ℝ) ^ 2 *
            (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))))) := by ring
      linarith [h8, heq1, heq2]
    have h11 : (H : ℝ) * (W : ℝ) * ((U).card : ℝ) ≤
        16 * (Nat.totient W : ℝ) ^ 2 * (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ)))) :=
      le_of_mul_le_mul_left h10 hNposR
    have h12 : 16 * (Nat.totient W : ℝ) ^ 2 * (4 * ((S.card : ℝ) * Real.log (2 * (N : ℝ)))) =
        64 * ((Nat.totient W : ℝ) ^ 2 * ((S.card : ℝ) * Real.log (2 * (N : ℝ)))) := by ring
    have h13 : 64 * (Nat.totient W : ℝ) ^ 2 * (S.card : ℝ) * Real.log (2 * (N : ℝ)) =
        64 * ((Nat.totient W : ℝ) ^ 2 * ((S.card : ℝ) * Real.log (2 * (N : ℝ)))) := by ring
    have hB : 0 ≤ (Nat.totient W : ℝ) ^ 2 * ((S.card : ℝ) * Real.log (2 * (N : ℝ))) :=
      mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    linarith [h11, h12, h13, hB]
  have hS_eq : S = (Finset.range H).filter (fun h => ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p + q = N + h * W) := by
    refine Finset.filter_congr fun h _ => ?_
    exact LogCorrelationIff (N + h * W)
  rw [← hS_eq]
  have hlogpos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  rw [ge_iff_le, div_le_iff₀ (by positivity)]
  have h14 : (S.card : ℝ) * (64 * (Nat.totient W : ℝ) ^ 2 * Real.log (2 * (N : ℝ))) =
      64 * (Nat.totient W : ℝ) ^ 2 * (S.card : ℝ) * Real.log (2 * (N : ℝ)) := by ring
  linarith [hfinal, h14]

end GrhShortInterval
end Conjectures.Goldbach
