import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum

open Finset
namespace GBLinnikBad

def badCount (j B : ℕ) : ℕ :=
  ∑ f : Fin j → Fin 4, if ∑ i, (2 : ℕ)^((f i : ℕ)+1) < B then 1 else 0

theorem badCount_succ (j B : ℕ) :
    badCount (j+1) B = ∑ v : Fin 4, badCount j (B - 2^(v.val+1)) := by
  classical
  unfold badCount
  let e := Fin.consEquiv (fun _ : Fin (j+1) => Fin 4)
  calc
    _ = ∑ vf : Fin 4 × (Fin j → Fin 4),
        if (∑ i, (2 : ℕ)^((vf.2 i : ℕ)+1)) < B - 2^(vf.1.val+1) then 1 else 0 := by
      symm
      apply Fintype.sum_equiv e
      intro ⟨v,f⟩
      rw [Fin.consEquiv_apply, Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      have he : (∑ i, (2 : ℕ)^((f i : ℕ)+1)) < B-2^(v.val+1) ↔
          2^(v.val+1)+(∑ i, (2 : ℕ)^((f i : ℕ)+1)) < B := by omega
      by_cases hh : 2^(v.val+1)+(∑ i, (2 : ℕ)^((f i : ℕ)+1)) < B
      · simp only [hh,he.mpr hh,if_pos]
      · simp only [hh,show ¬ (∑ i, (2 : ℕ)^((f i : ℕ)+1)) < B-2^(v.val+1) from fun h => hh (he.mp h),if_neg]
    _ = _ := Fintype.sum_prod_type _

theorem badCount_zero_of_small {j B : ℕ} (h : B ≤ 2*j) : badCount j B = 0 := by
  apply Finset.sum_eq_zero
  intro f _
  have hs : 2*j ≤ ∑ i, (2 : ℕ)^((f i : ℕ)+1) := by
    calc
      2*j = ∑ _ : Fin j, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by
        simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
          (show 1 ≤ (f i).val+1 by omega))
  exact if_neg (not_lt_of_ge (h.trans hs))

def badFast : ℕ → ℕ → ℕ
  | 0,B => if B = 0 then 0 else 1
  | j+1,B => if B ≤ 2*(j+1) then 0 else
      badFast j (B-2) + badFast j (B-4) + badFast j (B-8) + badFast j (B-16)

theorem badFast_eq (j B : ℕ) : badFast j B = badCount j B := by
  induction j generalizing B with
  | zero =>
    by_cases h : B=0
    · subst B; simp [badFast,badCount]
    · simp [badFast,badCount,h,Nat.pos_of_ne_zero h]
  | succ j ih =>
    by_cases h : B ≤ 2*(j+1)
    · rw [badFast,if_pos h,badCount_zero_of_small h]
    · rw [badFast,if_neg h,badCount_succ,Fin.sum_univ_four]
      simp [ih]

theorem frozen_bad_table : List.map (fun j => badCount j 24) (List.range' 2 10) =
    [13, 35, 70, 117, 159, 148, 101, 46, 11, 1] := by
  simp only [← badFast_eq]
  decide +kernel

end GBLinnikBad
#print axioms GBLinnikBad.frozen_bad_table
