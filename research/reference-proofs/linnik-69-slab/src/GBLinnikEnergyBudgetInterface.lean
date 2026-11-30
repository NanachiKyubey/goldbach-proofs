import GBLinnikEnergyRowCast
import GBLinnikEnergyRowScalar
import GBLinnikEnergyRowLag
import GBLinnikEnergyTaperSum

open Finset MeasureTheory Set Real
noncomputable section
namespace GBLinnikEnergyBudgetInterface
open GBLinnikEnergyRowData GBLinnikEnergyTaperSum GBLinnikEnergyPairCaps
open GBLinnikEnergySubtract GBLinnikWeightedModelEnergy GBLinnikWeightedCorrelation
open GBLinnikFejerLag GBLinnikSlabs GBLinnikOuterActual
open GBLinnikMajorAnalyticCompletedZeros

set_option maxHeartbeats 2500000 in
theorem row_of_pointwise {N Q : ℕ} {x : RowItem} (hx : x∈rows)
    (hG : rightNonvanishing) (hN : 10^22≤N)
    (hSla : slab N=x.1.1) (hLo : x.1.2.lo≤N) (hHi : N≤x.1.2.hi)
    (hQ : lowerQ x.1.1 x.1.2≤Q)
    (S : ℕ→ℝ)
    (hS : ∀ s, 0<s → s≤138 → 0≤S s ∧ S s≤(SU s:ℝ))
    (hTr : ∀ i j : Fin (slab N), i≠j →
      |S (lag i j)-signedModel Q (diffFreq i j)|≤(TU (lag i j):ℝ))
    (hA : ∀ i j : Fin (slab N), i≠j →
      corr N (diffFreq i j)/((3/4:ℝ)*N) ≤ (x.2.1.cap:ℝ)*S (lag i j))
    (L : ℝ) :
    (E N (Ioc (-L) (1-L))-completedEnergy N Q)/((3/4:ℝ)*N) ≤
      (x.2.2.energy:ℝ)-14/100 := by
  let K := slab N
  let C : ℝ := x.2.1.cap
  let D : ℝ := diag x.1.2.lo x.1.2.hi (lowerQ x.1.1 x.1.2)
  let u : ℝ := 20/(3*(x.1.2.lo:ℝ)^2)
  let F := fun s => (SU s:ℝ)
  let T := fun s => (TU s:ℝ)
  have hZ := checked x hx
  dsimp only [rowGood] at hZ
  obtain ⟨hK,hK139,_,_,hcLo,_,_,_,_,hc,_,_⟩ := hZ
  have hK4 : 4≤K := by unfold K; omega
  have hK139' : K≤139 := by unfold K; omega
  have hC : 1≤C := by unfold C; exact_mod_cast hc
  have hxC : x.2.1∈GBLinnikSelbergCellData.cells :=
    (List.of_mem_zip ((List.of_mem_zip hx).2)).1
  have hxmin := (GBLinnikSelbergCellData.checked x.2.1 hxC).1
  have hlo0 : 0<x.1.2.lo :=
    lt_of_lt_of_le (by norm_num : 0<10^22) (hxmin.trans_eq hcLo)
  have hd := diagonal_bound hG hN hlo0 hLo hHi hQ
  have hu : 0≤u := by unfold u; positivity
  have hp : 2*π^2 ≤ (20:ℝ) := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have hPos : 0<(x.1.2.lo:ℝ) := by exact_mod_cast hlo0
  have hU : 2*π^2/(3*(N:ℝ)^2)≤u := by
    unfold u
    apply div_le_div₀ (by positivity) hp (by positivity)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hPos.le (by exact_mod_cast hLo) 2) (by norm_num)
  let S' := fun s => if s=0 ∨ 138<s then 0 else S s
  have hSF (s : ℕ) : 0≤S' s ∧ S' s≤F s := by
    unfold S' F
    by_cases hs : s=0 ∨ 138<s
    · rw [if_pos hs]
      refine ⟨le_rfl,?_⟩
      unfold SU
      positivity
    · simp only [if_neg hs]
      exact hS s (by omega) (by omega)
  have hpS {i j : Fin K} (hij : i≠j) : S' (lag i j)=S (lag i j) := by
    have hh := lag_lt i j
    have hz : lag i j≠0 := fun h => hij ((lag_zero_iff i j).1 h)
    unfold S'
    exact if_neg (by omega)
  have ht' : ∀ i j : Fin (slab N), i≠j →
      |S' (lag i j)-signedModel Q (diffFreq i j)|≤T (lag i j) := by
    intro i j hij
    rw [hpS hij]
    exact hTr i j hij
  have ha' : ∀ i j : Fin (slab N), i≠j →
      corr N (diffFreq i j)/((3/4:ℝ)*N)≤ C*S' (lag i j) := by
    intro i j hij
    rw [hpS hij]
    exact hA i j hij
  have hUp := energy_le_capped_sum hG hN hC hd hU hSF ht' ha' L
  have hCg : ∀ s, 0<s → s<K → F s+T s≤4 := by
    intro s hs hs'
    exact lagSU_TU_le hs (by omega)
  have hA' := hUp.trans (aggregate hK4 D C u F T hu hCg)
  have hSum : (∑ s∈range K, cw K s*lagCap D C F T s) =
      cw K 0*D+∑ s∈Finset.Ico 1 K, cw K s*((C-1)*F s+T s) := by
    have he : range K=insert 0 (Finset.Ico 1 K) := by
      ext s
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [he,sum_insert (by simp)]
    simp only [lagCap,if_pos rfl]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hs0 : s≠0 := by have := (Finset.mem_Ico.mp hs).1; omega
    rw [if_neg hs0]
  have hRad : 4*u*((8/3:ℝ)*4^K/((K-2:ℕ):ℝ)) = (radiusTerm x.1.1 x.1.2.lo:ℝ) := by
    unfold u radiusTerm
    rw [←hSla]
    push_cast
    rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,mul_comm 2 K,pow_mul]
    ring
  rw [hSum,hRad] at hA'
  have hh := energy_cast_le hx
  change _ + _ + _ + _ ≤ _ at hh
  push_cast at hh
  unfold C D F T at hA'
  dsimp only [K] at hA'
  rw [hSla] at hA'
  linarith only [hA',hh]

#print axioms row_of_pointwise
end GBLinnikEnergyBudgetInterface
