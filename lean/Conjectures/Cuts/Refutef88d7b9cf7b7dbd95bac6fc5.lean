import Mathlib

/-!
Refutation of `L-goldbach-cut-18b22a9e395f0bf3761e9719`.

The filter of the counted set ends with `¬ ∃ x7 ∈ range (x6+1), … ∧ ¬ x6 ≤ x4 + x4/4`.
Hence every `x6 ≤ x4 + x4/4` trivially satisfies the negated existential, so the counted set
contains *all* `x6 ≡ 4 (mod 6)` in `[x4 + x4/6 + 1, x4 + x4/4]`, a set of size `≈ x4/12`.
For `x4 = 12·2^k` we prove `#(set) ≥ 2^k/12 = x4/144`, while the claimed bound is
`x2·x4^(1−x1) ≤ 12·x2·2^k / 2^(k·x1)`, which is smaller as soon as `2^(k·x1) > 144·x2`.
Since `x1 > 0`, taking `k = n·m` with `1/n < x1` and `m` large gives `2^(k·x1) ≥ 2^m > 144·x2`.
-/

namespace Refut

def exc (x4 : ℕ) : Finset ℕ :=
  {x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) |
    x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)),
      (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧
      Nat.Prime (x7 + (2 : ℕ)) ∧ ¬x6 ≤ x4 + x4 / (4 : ℕ)}

lemma mem_exc (N : ℕ) (hN : 22 ≤ N) (i : ℕ) (hi : i ≤ (N - 11) / 6) :
    6 * ((14 * N + 1) / 6 + 1 + i) + 4 ∈ exc (12 * N) := by
  have h6 : 12 * N / 6 = 2 * N := by omega
  have h3 : 12 * N / 3 = 4 * N := by omega
  have h4 : 12 * N / 4 = 3 * N := by omega
  unfold exc
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · omega
  · omega
  · omega
  · rintro ⟨x7, _, _, _, _, hD⟩
    exact hD (by omega)

lemma card_exc_ge (N : ℕ) (hN : 22 ≤ N) :
    ((N - 11) / 6 + 1 : ℕ) ≤ (exc (12 * N)).card := by
  have h := Finset.card_le_card_of_injOn (fun i => 6 * ((14 * N + 1) / 6 + 1 + i) + 4)
    (fun i hi => mem_exc N hN i (Finset.mem_Icc.mp hi).2)
    (fun i _ j _ hij => by dsimp only at hij; omega)
    (s := Finset.Icc 0 ((N - 11) / 6)) (t := exc (12 * N))
  rw [Nat.card_Icc] at h
  omega

lemma card_exc_real (N : ℕ) (hN : 22 ≤ N) :
    (N : ℝ) / 12 ≤ ((exc (12 * N)).card : ℝ) := by
  have hcard := card_exc_ge N hN
  have hq : 6 * ((N - 11) / 6) + 5 ≥ N - 11 := by
    have h := Nat.div_add_mod (N - 11) 6
    have hm := Nat.mod_lt (N - 11) (y := 6) (by norm_num)
    omega
  have hcast : 6 * (((N - 11) / 6 : ℕ) : ℝ) + 5 ≥ ((N - 11 : ℕ) : ℝ) := by
    have h : ((6 * ((N - 11) / 6) + 5 : ℕ) : ℝ) ≥ ((N - 11 : ℕ) : ℝ) := by exact_mod_cast hq
    push_cast at h
    linarith
  have hsub : ((N - 11 : ℕ) : ℝ) = (N : ℝ) - 11 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hNr : (22 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : (((N - 11) / 6 + 1 : ℕ) : ℝ) ≥ (N : ℝ) / 12 := by push_cast; linarith
  have h2 : (((N - 11) / 6 + 1 : ℕ) : ℝ) ≤ ((exc (12 * N)).card : ℝ) := by exact_mod_cast hcard
  linarith

end Refut

open Refut

theorem not_statement :
    ¬ (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  rintro ⟨x1, x2, hx1, hx1', hx2, x3, hx3⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / x1)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < 1 / x1 := by positivity
    exact_mod_cast this.trans hn
  have hn1 : 1 ≤ n := by omega
  have hnx : 1 < (n : ℝ) * x1 := by
    have := mul_lt_mul_of_pos_right hn hx1
    rwa [div_mul_cancel₀ _ (ne_of_gt hx1)] at this
  obtain ⟨m0, hm0⟩ := exists_nat_gt (144 * x2)
  set m := max (max m0 22) x3
  have hm22 : 22 ≤ m := le_trans (le_max_right m0 22) (le_max_left _ x3)
  have hmm0 : m0 ≤ m := le_trans (le_max_left m0 22) (le_max_left _ x3)
  have hmx3 : x3 ≤ m := le_max_right _ x3
  set k := n * m
  have hk1 : 1 ≤ k := by
    have : 0 < m := by omega
    calc 1 ≤ n := hn1
      _ = n * 1 := by ring
      _ ≤ n * m := Nat.mul_le_mul_left n (by omega)
  have hkm : m ≤ k := by
    calc m = 1 * m := by ring
      _ ≤ n * m := Nat.mul_le_mul_right m hn1
  have hkm2 : m ≤ 2 ^ k := le_trans hkm (le_of_lt (Nat.lt_two_pow_self (n := k)))
  have hN22 : 22 ≤ 2 ^ k := le_trans hm22 hkm2
  have hNx3 : x3 ≤ 2 ^ k := le_trans hmx3 hkm2
  have hup : ((exc (12 * 2 ^ k)).card : ℝ) ≤ x2 * ((12 * 2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) - x1) := by
    have h := hx3 (12 * 2 ^ k) (by omega)
    change ((exc (12 * 2 ^ k)).card : ℝ) ≤ _ at h
    exact h
  have hlow := card_exc_real (2 ^ k) hN22
  set t : ℝ := (1 : ℝ) - x1
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : t < 1 := by linarith
  have hcast : ((12 * 2 ^ k : ℕ) : ℝ) = 12 * (2 : ℝ) ^ k := by push_cast; ring
  have hrpow : ((12 * 2 ^ k : ℕ) : ℝ) ^ t ≤ 12 * (2 : ℝ) ^ ((k : ℝ) * t) := by
    rw [hcast, Real.mul_rpow (by norm_num) (by positivity)]
    have h12 : (12 : ℝ) ^ t ≤ 12 := by
      exact Real.rpow_le_self_of_one_le (by norm_num) (le_of_lt ht1)
    have h2 : ((2 : ℝ) ^ (k : ℕ)) ^ t = (2 : ℝ) ^ ((k : ℝ) * t) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2]
    exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (by norm_num) _)
  have hexp : (k : ℝ) * t = (k : ℝ) - (k : ℝ) * x1 := by
    have : t = 1 - x1 := rfl
    rw [this]; ring
  have hsub : (2 : ℝ) ^ ((k : ℝ) * t) = (2 : ℝ) ^ (k : ℝ) / (2 : ℝ) ^ ((k : ℝ) * x1) := by
    rw [hexp, Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  have hk2 : (2 : ℝ) ^ (k : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  have hkgt : (m : ℝ) < (k : ℝ) * x1 := by
    have hkeq : (k : ℝ) * x1 = (m : ℝ) * ((n : ℝ) * x1) := by
      have : k = n * m := rfl
      rw [this]; push_cast; ring
    rw [hkeq]
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    nlinarith
  have hexp2 : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * x1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hkgt)
  have hm2 : (2 : ℝ) ^ (m : ℝ) = ((2 ^ m : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; ring
  have hmg : (m : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hm0r : (144 : ℝ) * x2 < (m0 : ℝ) := hm0
  have hmm0r : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmm0
  have hB : (144 : ℝ) * x2 < (2 : ℝ) ^ ((k : ℝ) * x1) := by
    rw [hm2] at hexp2
    linarith
  have hBpos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * x1) := by positivity
  have hfinal : x2 * ((12 * 2 ^ k : ℕ) : ℝ) ^ t < ((2 ^ k : ℕ) : ℝ) / 12 := by
    have h1 : x2 * ((12 * 2 ^ k : ℕ) : ℝ) ^ t ≤ x2 * (12 * (2 : ℝ) ^ ((k : ℝ) * t)) :=
      mul_le_mul_of_nonneg_left hrpow (le_of_lt hx2)
    have h2 : x2 * (12 * (2 : ℝ) ^ ((k : ℝ) * t)) =
        12 * x2 * ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ ((k : ℝ) * x1) := by
      rw [hsub, hk2]; ring
    have h3 : 12 * x2 * ((2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ ((k : ℝ) * x1) <
        ((2 ^ k : ℕ) : ℝ) / 12 := by
      rw [div_lt_div_iff₀ hBpos (by norm_num)]
      have hApos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  linarith

open Refut in
theorem Conjectures.Cuts.Refutef88d7b9cf7b7dbd95bac6fc5 : ¬ (∃ (x1 : ℝ) (x2 : ℝ), (0 : ℝ) < x1 ∧ x1 < (1 : ℝ) ∧ (0 : ℝ) < x2 ∧ ∃ (x3 : ℕ), ∀ (x4 : ℕ), x3 ≤ x4 → ↑{x6 ∈ Finset.Icc (x4 + x4 / (6 : ℕ) + (1 : ℕ)) (x4 + x4 / (3 : ℕ)) | x6 % (6 : ℕ) = (4 : ℕ) ∧ ¬∃ x7 ∈ Finset.range (x6 + (1 : ℕ)), (Nat.Prime x7 ∧ (x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ (Nat.Prime (x6 - x7) ∧ (x6 - x7 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ)) ∧ Nat.Prime (x7 + (2 : ℕ)) ∧ ¬x6 ≤ x4 + x4 / (4 : ℕ)}.card ≤ x2 * ↑x4 ^ ((1 : ℝ) - x1)) := by
  first
  | exact not_statement
  | exact Refut.card_exc_real
  | exact Refut.card_exc_ge
  | exact Refut.mem_exc
