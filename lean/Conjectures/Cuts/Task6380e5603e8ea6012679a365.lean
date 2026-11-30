import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma real_prod_le_prod {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hih : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
         (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hih hps (le_trans hfa hfga)

private lemma prod_telescope (L : ℕ) (hL : 5 ≤ L) :
    ∏ n ∈ Finset.Ico 5 L, ((n : ℝ) / ((n : ℝ) - 1)) = ((L : ℝ) - 1) / 4 := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp
    norm_num
  | succ k hk ih =>
    rw [Finset.prod_Ico_succ_top hk, ih]
    have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hne : (k : ℝ) - 1 ≠ 0 := by linarith
    push_cast
    field_simp
    ring

theorem Conjectures.Cuts.Task6380e5603e8ea6012679a365 :
    ∃ (x1 : ℕ), ∀ (x2 x3 : ℕ), x1 ≤ x2 →
      (27 / 2 : ℝ) *
        ∏ x5 ∈ Finset.Ico (5 : ℕ) (Nat.log (2 : ℕ) (x2 + (2 : ℕ))) with Nat.Prime x5,
          ((1 : ℝ) - ↑[(0 : ℕ), x5 - (2 : ℕ), x3 % x5, (x3 + (2 : ℕ)) % x5].toFinset.card / ↑x5) /
            ((1 : ℝ) - (1 : ℝ) / ↑x5) ^ (4 : ℕ) ≤
      ↑(Nat.log (2 : ℕ) (x2 + (2 : ℕ))) ^ (4 : ℕ) := by
  refine ⟨32, fun x2 x3 hx2 => ?_⟩
  set L : ℕ := Nat.log 2 (x2 + 2)
  have hL : 5 ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have h1 :
      ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime,
        ((1 : ℝ) - ↑[(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card / (p : ℝ)) /
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (4 : ℕ) ≤
      ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) := by
    apply real_prod_le_prod
    · intro p hp
      have hp5 : 5 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hc : [(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card ≤ 4 :=
        List.toFinset_card_le _
      have hcR : ([(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card : ℝ) ≤ 4 := by
        exact_mod_cast hc
      have hnum : (0 : ℝ) ≤ 1 - ([(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card : ℝ) / (p : ℝ) := by
        have hdiv : ([(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card : ℝ) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        linarith
      have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        have hdiv : 1 / (p : ℝ) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith
      positivity
    · intro p hp
      have hp5 : 5 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hden : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
        have hdiv : 1 / (p : ℝ) < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
        linarith
      have hnum : (1 : ℝ) - ([(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card : ℝ) / (p : ℝ) ≤ 1 := by
        have hnn : (0 : ℝ) ≤ ([(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card : ℝ) / (p : ℝ) := by
          positivity
        linarith
      have heq : (1 : ℝ) / (1 - 1 / (p : ℝ)) ^ (4 : ℕ) = ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) := by
        have hpne : (p : ℝ) ≠ 0 := by linarith
        have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right hnum (by positivity)
  have h2 :
      ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) ≤
      ∏ n ∈ Finset.Ico 5 L, ((n : ℝ) / ((n : ℝ) - 1)) ^ (4 : ℕ) := by
    have hle1 : ∀ n ∈ Finset.Ico 5 L, (1 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) - 1)) ^ (4 : ℕ) := by
      intro n hn
      have hn5 : 5 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hge1 : (1 : ℝ) ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        rw [one_le_div (by linarith)]
        linarith
      exact one_le_pow₀ hge1
    have hsplit :
        ∏ n ∈ Finset.Ico 5 L, ((n : ℝ) / ((n : ℝ) - 1)) ^ (4 : ℕ) =
          (∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ)) *
          (∏ p ∈ (Finset.Ico 5 L).filter (fun p => ¬ Nat.Prime p), ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ)) :=
      (Finset.prod_filter_mul_prod_filter_not (Finset.Ico 5 L) Nat.Prime _).symm
    have hnonneg :
        (0 : ℝ) ≤ ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) :=
      Finset.prod_nonneg (fun p hp => le_trans (by norm_num) (hle1 p (Finset.mem_filter.mp hp).1))
    have hrest :
        (1 : ℝ) ≤ ∏ p ∈ (Finset.Ico 5 L).filter (fun p => ¬ Nat.Prime p), ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) := by
      simpa using real_prod_le_prod ((Finset.Ico 5 L).filter (fun p => ¬ Nat.Prime p))
        (fun _ => (1 : ℝ)) (fun p => ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ))
        (fun _ _ => by norm_num) (fun p hp => hle1 p (Finset.mem_filter.mp hp).1)
    rw [hsplit]
    nlinarith
  have h3 :
      ∏ n ∈ Finset.Ico 5 L, ((n : ℝ) / ((n : ℝ) - 1)) ^ (4 : ℕ) = (((L : ℝ) - 1) / 4) ^ (4 : ℕ) := by
    rw [Finset.prod_pow, prod_telescope L hL]
  have h4 : (((L : ℝ) - 1) / 4) ^ (4 : ℕ) ≤ ((L : ℝ) / 4) ^ (4 : ℕ) := by
    have hLR : (5 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have h5 : (27 / 2 : ℝ) * (((L : ℝ) / 4) ^ (4 : ℕ)) ≤ (L : ℝ) ^ (4 : ℕ) := by
    have hnn : (0 : ℝ) ≤ (L : ℝ) ^ (4 : ℕ) := by positivity
    nlinarith
  have hprod :
      ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime,
        ((1 : ℝ) - ↑[(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card / (p : ℝ)) /
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (4 : ℕ) ≤ ((L : ℝ) / 4) ^ (4 : ℕ) := by
    calc
      _ ≤ ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ^ (4 : ℕ) := h1
      _ ≤ ∏ n ∈ Finset.Ico 5 L, ((n : ℝ) / ((n : ℝ) - 1)) ^ (4 : ℕ) := h2
      _ = (((L : ℝ) - 1) / 4) ^ (4 : ℕ) := h3
      _ ≤ ((L : ℝ) / 4) ^ (4 : ℕ) := h4
  have hmul : (27 / 2 : ℝ) *
      ∏ p ∈ (Finset.Ico 5 L).filter Nat.Prime,
        ((1 : ℝ) - ↑[(0 : ℕ), p - 2, x3 % p, (x3 + 2) % p].toFinset.card / (p : ℝ)) /
          ((1 : ℝ) - 1 / (p : ℝ)) ^ (4 : ℕ) ≤ (27 / 2 : ℝ) * ((L : ℝ) / 4) ^ (4 : ℕ) :=
    mul_le_mul_of_nonneg_left hprod (by norm_num)
  exact le_trans hmul h5
