import GBLinnikFrozenUpper
import GBLinnikPrimePower
import GBLinnikFourier

open Finset
namespace GBLinnikWeights

noncomputable def wf (L m : ℕ) : ℝ :=
  if m=1 ∨ m=L then 1/3 else if m=2 ∨ m+1=L then 2/3 else 1

theorem wf_nonneg (L m : ℕ) : 0 ≤ wf L m := by
  unfold wf
  split <;> try norm_num
  split <;> norm_num

theorem indicator_sum (L k : ℕ) (hk : k < L) :
    (∑ i : Fin L, if i.val=k then (1:ℝ) else 0) = 1 := by
  rw [Fintype.sum_eq_single (⟨k,hk⟩ : Fin L)]
  · simp
  · intro i hi
    have he : i.val ≠ k := by
      intro h
      exact hi (Fin.ext h)
    simp [he]

theorem weight_sum (L : ℕ) (hL : 4 ≤ L) :
    (∑ i : Fin L, wf L (i.val+1)) = ((L-2 : ℕ) : ℝ) := by
  have hpoint (i : Fin L) : wf L (i.val+1) =
      1 - (2/3 : ℝ)*(if i.val=0 then 1 else 0) - (2/3 : ℝ)*(if i.val=L-1 then 1 else 0)
        - (1/3 : ℝ)*(if i.val=1 then 1 else 0) - (1/3 : ℝ)*(if i.val=L-2 then 1 else 0) := by
    have hi := i.isLt
    have h0 : i.val+1 = 1 ↔ i.val=0 := by omega
    have h1 : i.val+1 = 2 ↔ i.val=1 := by omega
    have h2 : i.val+1 = L ↔ i.val=L-1 := by omega
    have h3 : i.val+1+1 = L ↔ i.val=L-2 := by omega
    simp only [wf,h0,h1,h2,h3]
    split_ifs <;> first | omega | norm_num
  simp_rw [hpoint, sum_sub_distrib, ← mul_sum]
  rw [indicator_sum L 0 (by omega), indicator_sum L (L-1) (by omega),
    indicator_sum L 1 (by omega), indicator_sum L (L-2) (by omega)]
  simp [Nat.cast_sub (by omega : 2 ≤ L)]
  ring

noncomputable def weight (L : ℕ) (i : Fin L) : ℝ :=
  wf L (i.val+1) / ((L-2 : ℕ) : ℝ)

theorem weight_nonneg (L : ℕ) (i : Fin L) : 0 ≤ weight L i :=
  div_nonneg (wf_nonneg _ _) (Nat.cast_nonneg _)

theorem weight_sum_one (L : ℕ) (hL : 4 ≤ L) :
    (∑ i : Fin L, weight L i) = 1 := by
  unfold weight
  rw [← sum_div, weight_sum L hL, div_self]
  exact_mod_cast (show L-2 ≠ 0 by omega)

theorem tuple_weight_sum_one (L j : ℕ) (hL : 4 ≤ L) :
    (∑ t : Fin j → Fin L, ∏ i, weight L (t i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [weight_sum_one L hL]

end GBLinnikWeights
#print axioms GBLinnikWeights.tuple_weight_sum_one
