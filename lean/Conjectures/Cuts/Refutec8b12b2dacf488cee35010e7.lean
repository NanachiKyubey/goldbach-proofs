import Mathlib

namespace Refute49bf

lemma ncard_even_Icc (n : ℕ) :
    (({x : ℕ | Even x} ∩ (↑(Finset.Icc 0 n) : Set ℕ)).ncard : ℝ) ≥ (n : ℝ) / 2 := by
  have hset : {x : ℕ | Even x} ∩ (↑(Finset.Icc 0 n) : Set ℕ)
      = (↑((Finset.Icc 0 n).filter (fun m => Even m)) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]
  have hsub : Finset.image (fun k : ℕ => k + k) (Finset.range (n / 2 + 1)) ⊆
      (Finset.Icc 0 n).filter (fun m => Even m) := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
    exact ⟨k, rfl⟩
  have hcard : (Finset.image (fun k : ℕ => k + k) (Finset.range (n / 2 + 1))).card = n / 2 + 1 := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    dsimp at hab
    omega
  have hle : n / 2 + 1 ≤ ((Finset.Icc 0 n).filter (fun m => Even m)).card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hcast : ((n / 2 + 1 : ℕ) : ℝ) ≤ (((Finset.Icc 0 n).filter (fun m => Even m)).card : ℝ) := by
    exact_mod_cast hle
  have hdiv : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod n 2
    have h2 : ((2 * (n / 2) + n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  have hmod : ((n % 2 : ℕ) : ℝ) ≤ 1 := by
    have : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have : n % 2 ≤ 1 := by omega
    exact_mod_cast this
  push_cast at hcast
  linarith

end Refute49bf

theorem refutation :
    ¬ (∀ (x1 : Set ℕ), ((∀ x2 ∈ x1, Nat.Prime x2) ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → (↑(x1 ∩ (↑(Finset.Icc (1 : ℕ) x3) : Set ℕ)).ncard : ℝ) ≤ x2 * √(↑x3 : ℝ)) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x5 : ℕ), ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → (↑x8 : ℝ) ^ ((7 / 120 : ℝ) + x3) ≤ (↑x9 : ℝ) → (↑({x13 : ℕ | Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), x14 ∈ x1 ∧ Nat.Prime x15 ∧ x14 + x15 = x13} ∩ (↑(Finset.Icc (x8 - x9) x8) : Set ℕ)).ncard : ℝ) ≤ x6 * (↑x9 : ℝ) / ((1 : ℝ) + Real.log (↑x8 : ℝ)) ^ x5) := by
  intro h
  have hempty : ((∀ x2 ∈ (∅ : Set ℕ), Nat.Prime x2) ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → (↑((∅ : Set ℕ) ∩ (↑(Finset.Icc (1 : ℕ) x3) : Set ℕ)).ncard : ℝ) ≤ x2 * √(↑x3 : ℝ)) := by
    refine ⟨fun _ hx => absurd hx (by simp), 1, by norm_num, ?_⟩
    intro x3 _
    simp
  obtain ⟨x6, hx6, x7, H⟩ := h (∅ : Set ℕ) hempty (1 / 2 : ℝ) (by norm_num) 1
  set N : ℕ := max (max x7 1) (Nat.ceil (Real.exp (2 * x6)))
  have hN1 : 1 ≤ N := le_trans (le_max_right x7 1) (le_max_left _ _)
  have hN7 : x7 ≤ N := le_trans (le_max_left x7 1) (le_max_left _ _)
  have hNexp : Real.exp (2 * x6) ≤ (N : ℝ) := by
    have h1 : Real.exp (2 * x6) ≤ (Nat.ceil (Real.exp (2 * x6)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (2 * x6)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right (max x7 1) _
    linarith
  have hlog : 2 * x6 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos (2 * x6)) hNexp
    rwa [Real.log_exp] at this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hrpow : ((N : ℝ)) ^ ((7 / 120 : ℝ) + (1 / 2 : ℝ)) ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (7 / 120 : ℝ) + 1 / 2 ≤ 1)
    rwa [Real.rpow_one] at this
  have hH := H N N hN7 (le_refl N) hrpow

  have hset : ({x13 : ℕ | Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), x14 ∈ (∅ : Set ℕ) ∧ Nat.Prime x15 ∧ x14 + x15 = x13} ∩ (↑(Finset.Icc (N - N) N) : Set ℕ))
      = ({x : ℕ | Even x} ∩ (↑(Finset.Icc 0 N) : Set ℕ)) := by
    ext x
    simp
  rw [hset] at hH
  have hlow := Refute49bf.ncard_even_Icc N
  have hL : (0 : ℝ) < 1 + Real.log (N : ℝ) := by linarith
  have hH' : (N : ℝ) / 2 ≤ x6 * (N : ℝ) / ((1 : ℝ) + Real.log (N : ℝ)) ^ (1 : ℕ) := by
    linarith
  simp only [pow_one] at hH'
  have hmul : (N : ℝ) / 2 * (1 + Real.log (N : ℝ)) ≤ x6 * (N : ℝ) := by
    have := (le_div_iff₀ hL).mp hH'
    linarith
  nlinarith

open Refute49bf in
theorem Conjectures.Cuts.Refutec8b12b2dacf488cee35010e7 : ¬ (∀ (x1 : Set ℕ), ((∀ x2 ∈ x1, Nat.Prime x2) ∧ ∃ (x2 : ℝ), (0 : ℝ) < x2 ∧ ∀ (x3 : ℕ), (2 : ℕ) ≤ x3 → (↑(x1 ∩ (↑(Finset.Icc (1 : ℕ) x3) : Set ℕ)).ncard : ℝ) ≤ x2 * √(↑x3 : ℝ)) → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x5 : ℕ), ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → x9 ≤ x8 → (↑x8 : ℝ) ^ ((7 / 120 : ℝ) + x3) ≤ (↑x9 : ℝ) → (↑({x13 : ℕ | Even x13 ∧ ¬∃ (x14 : ℕ) (x15 : ℕ), x14 ∈ x1 ∧ Nat.Prime x15 ∧ x14 + x15 = x13} ∩ (↑(Finset.Icc (x8 - x9) x8) : Set ℕ)).ncard : ℝ) ≤ x6 * (↑x9 : ℝ) / ((1 : ℝ) + Real.log (↑x8 : ℝ)) ^ x5) := by
  first
  | exact refutation
  | exact Refute49bf.ncard_even_Icc
