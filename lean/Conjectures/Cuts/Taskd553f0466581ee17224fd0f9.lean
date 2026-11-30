import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace Conjectures.Cuts.Taskd553f0466581ee17224fd0f9

theorem per_k (n d k : ℕ) (hn : 6 ≤ n) (hd : 0 < d) (hk : 2 ≤ k) :
    ({p ∈ range (n + 1) | 1 ≤ p ∧ |((d * p ^ k : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n}).card
      ≤ 8 := by
  set P := ({p ∈ range (n + 1) | 1 ≤ p ∧ |((d * p ^ k : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n})
    with hP
  by_contra hc
  have hne : P.Nonempty := by
    rw [← Finset.card_pos]; omega
  have ha : P.min' hne ∈ P := P.min'_mem hne
  have hb : P.max' hne ∈ P := P.max'_mem hne
  have hsub : P ⊆ Icc (P.min' hne) (P.max' hne) := fun x hx =>
    Finset.mem_Icc.2 ⟨P.min'_le x hx, P.le_max' x hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  set a := P.min' hne
  set b := P.max' hne
  have hab : a + 8 ≤ b := by omega
  rw [hP, Finset.mem_filter] at ha hb
  obtain ⟨_, ha1, haI⟩ := ha
  obtain ⟨_, _, hbI⟩ := hb
  have h1 : a ^ k + 8 * a ^ (k - 1) ≤ b ^ k := by
    have e : ∀ x : ℕ, x ^ k = x * x ^ (k - 1) := fun x => by
      rw [← pow_succ']; congr 1; omega
    calc a ^ k + 8 * a ^ (k - 1) = (a + 8) * a ^ (k - 1) := by rw [e a]; ring
      _ ≤ (a + 8) * (a + 8) ^ (k - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 8) ^ k := (e (a + 8)).symm
      _ ≤ b ^ k := Nat.pow_le_pow_left hab _
  have h2 : d * a ^ k ≤ (d * a ^ (k - 1)) ^ 2 := by
    have : a ^ k ≤ a ^ (2 * (k - 1)) := Nat.pow_le_pow_right ha1 (by omega)
    calc d * a ^ k ≤ (d * d) * a ^ (2 * (k - 1)) :=
          Nat.mul_le_mul (Nat.le_mul_of_pos_left d hd) this
      _ = (d * a ^ (k - 1)) ^ 2 := by rw [pow_mul]; ring
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have h1' : ((a ^ k + 8 * a ^ (k - 1) : ℕ) : ℝ) ≤ ((b ^ k : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : ((d * a ^ k : ℕ) : ℝ) ≤ ((d * a ^ (k - 1) : ℕ) : ℝ) ^ 2 := by exact_mod_cast h2
  push_cast at haI hbI h1' h2'
  rw [abs_le] at haI hbI
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h3 : (d : ℝ) * (b : ℝ) ^ k - (d : ℝ) * (a : ℝ) ^ k ≥ 8 * ((d : ℝ) * (a : ℝ) ^ (k - 1)) := by
    have := mul_le_mul_of_nonneg_left h1' hd0
    nlinarith
  have hy : 0 ≤ (d : ℝ) * (a : ℝ) ^ (k - 1) := by positivity
  have h4 : 8 * ((d : ℝ) * (a : ℝ) ^ (k - 1)) ≤ 2 * Real.sqrt n := by linarith [haI.1, hbI.2]
  have h5 : ((d : ℝ) * (a : ℝ) ^ (k - 1)) ^ 2 ≤ Real.sqrt n ^ 2 / 16 := by nlinarith
  have h7 : 7 * (n : ℝ) / 16 ≤ Real.sqrt n := by nlinarith [haI.1]
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul h7 h7 (by positivity) hs]

end Conjectures.Cuts.Taskd553f0466581ee17224fd0f9

theorem Conjectures.Cuts.Taskd553f0466581ee17224fd0f9 : (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → ∀ (x4 : ℕ), (0 : ℕ) < x4 → {x6 ∈ Finset.range (x2 + (1 : ℕ)) | IsPrimePow x6 ∧ ¬Nat.Prime x6 ∧ |↑(x4 * x6) - ↑x2 / (2 : ℝ)| ≤ √↑x2}.card ≤ (8 : ℕ) * (Nat.log (2 : ℕ) x2 + (1 : ℕ))) := by
  refine ⟨6, fun n hn d hd => ?_⟩
  set L := Nat.log 2 n with hL
  let G := ((range (L + 1)) ×ˢ (range (n + 1))).filter (fun q : ℕ × ℕ => 2 ≤ q.1 ∧ 1 ≤ q.2 ∧
    |((d * q.2 ^ q.1 : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n)
  have hsub : {r ∈ Finset.range (n + 1) | IsPrimePow r ∧ ¬Nat.Prime r ∧
      |((d * r : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n} ⊆ G.image (fun q => q.2 ^ q.1) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrn, hpp, hnp, hI⟩ := hr
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : p.Prime := Nat.prime_iff.2 hp
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      subst this; exact hnp (by simpa using hp')
    have hpk : 2 ^ k ≤ n := le_trans (Nat.pow_le_pow_left hp'.two_le k) (by omega)
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) hpk
    have hpn : p ≤ n := le_trans (Nat.le_self_pow (by omega : k ≠ 0) p) (by omega)
    refine Finset.mem_image.2 ⟨(k, p), ?_, rfl⟩
    simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hk2, hp'.one_lt.le, hI⟩
  calc _ ≤ (G.image (fun q => q.2 ^ q.1)).card := Finset.card_le_card hsub
    _ ≤ G.card := Finset.card_image_le
    _ = ∑ k ∈ range (L + 1), ({p ∈ range (n + 1) | 2 ≤ k ∧ 1 ≤ p ∧
          |((d * p ^ k : ℕ) : ℝ) - (n : ℝ) / 2| ≤ Real.sqrt n}).card := by
        simp only [G]
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ k ∈ range (L + 1), 8 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : 2 ≤ k
        · simpa only [hk, true_and] using
            Conjectures.Cuts.Taskd553f0466581ee17224fd0f9.per_k n d k hn hd hk
        · simp [hk]
    _ = 8 * (L + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
