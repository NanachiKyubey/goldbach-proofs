import GBLinnikEnergyPairCaps

open Finset Real
noncomputable section
namespace GBLinnikEnergyTaperSum
open GBLinnikWeightedCorrelation GBLinnikEnergyPairCaps GBLinnikFejerLag GBLinnikWeights

private theorem w_bound {K : ℕ} (i : Fin K) :
    weight K i ≤ 1/((K-2:ℕ):ℝ) := by
  unfold weight wf
  split_ifs <;> apply div_le_div_of_nonneg_right <;> first | norm_num | positivity

private theorem geom4 (K : ℕ) :
   (∑ i∈range K,(4:ℝ)^(i+1)) ≤ (4/3:ℝ)*4^K := by
  induction K with
  | zero => norm_num
  | succ K h =>
    rw [sum_range_succ]
    rw [pow_succ (4:ℝ) K]
    linarith only [h]

theorem quadratic_le {K : ℕ} (hK : 4≤K) :
    (∑ i : Fin K,∑ j : Fin K,(weight K i*weight K j)*(diffFreq i j:ℝ)^2) ≤
      (8/3:ℝ)*4^K/((K-2:ℕ):ℝ) := by
  let w := weight K
  let fs := fun i : Fin K => (freq i:ℝ)^2
  have he (i : Fin K) : fs i = (4:ℝ)^(i.val+1) := by
    unfold fs freq
    push_cast
    rw [← pow_mul, mul_comm (i.val+1),pow_mul]
    norm_num
  have hq (i j : Fin K) : (diffFreq i j:ℝ)^2 ≤ fs i+fs j := by
    unfold diffFreq fs
    by_cases hi : freq i≤freq j
    · rw [max_eq_right hi,min_eq_left hi]
      have hAB : ((freq j-freq i:ℕ):ℝ) ≤ freq j := by exact_mod_cast Nat.sub_le (freq j) (freq i)
      exact (pow_le_pow_left₀ (by positivity) hAB 2).trans (le_add_of_nonneg_left (sq_nonneg (freq i:ℝ)))
    · have hj : freq j≤freq i := by omega
      rw [max_eq_left hj,min_eq_right hj]
      have hAB : ((freq i-freq j:ℕ):ℝ) ≤ freq i := by exact_mod_cast Nat.sub_le (freq i) (freq j)
      exact (pow_le_pow_left₀ (by positivity) hAB 2).trans (le_add_of_nonneg_right (sq_nonneg (freq j:ℝ)))
  have hW : (∑ i : Fin K,w i)=1 := weight_sum_one K hK
  have hFS : ∑ i : Fin K, w i*fs i ≤ (4/3:ℝ)*4^K/((K-2:ℕ):ℝ) := by
    calc
      _ ≤ ∑ i : Fin K,(1/((K-2:ℕ):ℝ))*fs i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (w_bound i) (sq_nonneg _)
      _ = (1/((K-2:ℕ):ℝ))*∑ i : Fin K, fs i := by rw [←Finset.mul_sum]
      _ ≤ _ := by
        have he' : (∑ i : Fin K, fs i)=∑ i∈range K,(4:ℝ)^(i+1) := by
          simp_rw [he]
          exact Fin.sum_univ_eq_sum_range (fun i : ℕ => (4:ℝ)^(i+1)) K
        rw [he']
        calc
          _ ≤ (1/((K-2:ℕ):ℝ))*((4/3:ℝ)*4^K) :=
            mul_le_mul_of_nonneg_left (geom4 K) (by positivity)
          _ = _ := by ring
  have hA (i : Fin K) : (∑ j : Fin K,w i*w j*(fs i+fs j)) =
      w i*fs i+w i*(∑ j : Fin K,w j*fs j) := by
    simp_rw [mul_add,Finset.sum_add_distrib]
    have hc (j : Fin K) : w i*w j*fs i = (w i*fs i)*w j := by ring
    simp_rw [hc,mul_assoc (w i),←Finset.mul_sum,hW,mul_one]
  calc
    _ ≤ ∑ i : Fin K,∑ j : Fin K,w i*w j*(fs i+fs j) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hq i j) (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
    _ = 2*(∑ i : Fin K,w i*fs i) := by
      simp_rw [hA,Finset.sum_add_distrib,←Finset.sum_mul,hW,one_mul,two_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hFS (by norm_num)).trans_eq (by ring)

def lagCap (D C : ℝ) (SU TU : ℕ→ℝ) (s : ℕ) : ℝ :=
  if s=0 then D else (C-1)*SU s+TU s

set_option maxHeartbeats 1200000 in
theorem aggregate {K : ℕ} (hK : 4≤K) (D C u : ℝ) (SU TU : ℕ→ℝ)
    (hu : 0≤u)
    (hU : ∀ s, 0<s → s<K → SU s+TU s≤4) :
    (∑ i : Fin K,∑ j : Fin K,(weight K i*weight K j)*energyCaps K D C SU TU u i j)
      ≤ (∑ s∈range K, cw K s * lagCap D C SU TU s) +
        4*u*((8/3:ℝ)*4^K/((K-2:ℕ):ℝ)) := by
  have h (i j : Fin K) : energyCaps K D C SU TU u i j ≤
      lagCap D C SU TU (lag i j) + 4*u*(diffFreq i j:ℝ)^2 := by
    unfold energyCaps lagCap
    by_cases hIJ : i=j
    · subst j
      simp [lag,diffFreq]
    · have hs : 0<lag i j := Nat.pos_of_ne_zero (fun h => hIJ ((lag_zero_iff i j).1 h))
      rw [if_neg hIJ,if_neg hs.ne']
      have hb := mul_le_mul_of_nonneg_left (hU _ hs (lag_lt i j))
        (mul_nonneg hu (sq_nonneg (diffFreq i j:ℝ)))
      linarith only [hb]
  calc
    _ ≤ ∑ i : Fin K,∑ j : Fin K,(weight K i*weight K j)*
      (lagCap D C SU TU (lag i j) + 4*u*(diffFreq i j:ℝ)^2) :=
      sum_le_sum fun i _=>sum_le_sum fun j _=>
        mul_le_mul_of_nonneg_left (h i j)
          (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
    _ = (∑ s∈range K,cw K s*lagCap D C SU TU s)+
        4*u*(∑ i : Fin K,∑ j : Fin K,(weight K i*weight K j)*(diffFreq i j:ℝ)^2) := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      rw [pair_to_lag]
      have he (i j : Fin K) : (weight K i*weight K j)*(4*u*(diffFreq i j:ℝ)^2) =
        (4*u)*((weight K i*weight K j)*(diffFreq i j:ℝ)^2) := by ring
      simp_rw [he,←Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (quadratic_le hK) (by positivity)) _

#print axioms quadratic_le
#print axioms aggregate
end GBLinnikEnergyTaperSum
