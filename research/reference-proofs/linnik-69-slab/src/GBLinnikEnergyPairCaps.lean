import GBLinnikEnergyDiagonalCharge
import GBLinnikFejerLag

open MeasureTheory Set Finset Real
noncomputable section
namespace GBLinnikEnergyPairCaps
open GBLinnikEnergySubtract GBLinnikWeightedEnergyCharges GBLinnikWeightedCorrelation
open GBLinnikWeightedModelEnergy GBLinnikEnergyDiagonalCharge GBLinnikFejerLag
open GBLinnikOuterActual GBLinnikSlabs GBLinnikMajorAnalyticCompletedZeros
open GBLinnikMajorAnalyticCompactGeometryPull

def diffFreq {K : ℕ} (i j : Fin K) : ℕ := max (freq i) (freq j)-min (freq i) (freq j)

def pairLoss (N Q : ℕ) (h : ℕ) : ℝ :=
  corr N h/((3/4:ℝ)*N)-signedModel Q h*osc N h

theorem actual_minus_model_eq {N Q : ℕ} {L : ℝ} (hN : 0<N) :
    (E N (Ioc (-L) (1-L))-completedEnergy N Q)/((3/4:ℝ)*N) =
      rowSum N (slab N) (pairLoss N Q) := by
  let R := (3/4:ℝ)*N
  have hR : R≠0 := by unfold R; positivity
  rw [actual_energy_eq,normalized_model hN]
  have hs (A B : ℕ→ℝ) : rowSum N (slab N) (fun h => A h-B h) =
      rowSum N (slab N) A-rowSum N (slab N) B := by
    unfold rowSum
    simp_rw [mul_sub,Finset.sum_sub_distrib]
  have hd (A : ℕ→ℝ) : rowSum N (slab N) (fun h => A h/R) = rowSum N (slab N) A/R := by
    unfold rowSum
    simp_rw [Finset.sum_div,mul_div_assoc]
  change (rowSum N (slab N) (corr N)-R*rowSum N (slab N) _)/R = _
  rw [sub_div,show R*rowSum N (slab N) (fun h => signedModel Q h*osc N h)/R =
    rowSum N (slab N) (fun h => signedModel Q h*osc N h) by field_simp,←hd,←hs]
  rfl

def energyCaps (K : ℕ) (diagonal C : ℝ) (SU TU : ℕ→ℝ) (u : ℝ)
    (i j : Fin K) : ℝ :=
  if i=j then diagonal else
    let s := lag i j
    (C-1)*SU s+TU s+u*(diffFreq i j:ℝ)^2*(SU s+TU s)

/-- Pointwise conversion of true Selberg upper and signed Ramanujan tail bounds
to the weighted energy table. Only the final row cap is rational data. -/
theorem energy_le_capped_sum (hG : rightNonvanishing) {N Q : ℕ} (hN : 10^22≤N)
    {C D u : ℝ} {SU TU S : ℕ→ℝ}
    (hC : 1≤C)
    (hd : (Real.log N - Real.log ((Q:ℝ)+1))/2+12*Real.log N/√(N:ℝ)≤D)
    (hU : 2*π^2/(3*(N:ℝ)^2)≤u)
    (hSu : ∀ s, 0≤S s ∧ S s≤SU s)
    (hTr : ∀ i j : Fin (slab N), i≠j →
      |S (lag i j)-signedModel Q (diffFreq i j)|≤TU (lag i j))
    (hA : ∀ i j : Fin (slab N), i≠j →
      corr N (diffFreq i j)/((3/4:ℝ)*N) ≤ C*S (lag i j))
    (L : ℝ) :
    (E N (Ioc (-L) (1-L))-completedEnergy N Q)/((3/4:ℝ)*N) ≤
      ∑ i : Fin (slab N), ∑ j : Fin (slab N),
        (GBLinnikWeights.weight (slab N) i*GBLinnikWeights.weight (slab N) j)*
          energyCaps (slab N) D C SU TU u i j := by
  have hNp : 0<N := by norm_num at hN; omega
  have hN2 : 2<N := by norm_num at hN; omega
  rw [actual_minus_model_eq hNp]
  unfold rowSum
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (GBLinnikWeights.weight_nonneg _ _)
    (GBLinnikWeights.weight_nonneg _ _))
  change pairLoss N Q (diffFreq i j)≤_
  unfold energyCaps
  by_cases hij : i=j
  · subst j
    simp only [diffFreq,max_self,min_self,Nat.sub_self,if_pos rfl]
    exact (diagonal_le (Q:=Q) hG hN).trans hd
  · rw [if_neg hij]
    let s := lag i j
    let h := diffFreq i j
    have ht := hTr i j hij
    have hs := hSu s
    have ha := hA i j hij
    have ht' : |signedModel Q h|≤SU s+TU s := by
      have hr := abs_sub_le (signedModel Q h) (S s) 0
      rw [sub_zero,abs_sub_comm (signedModel Q h) (S s),sub_zero,abs_of_nonneg hs.1] at hr
      linarith only [hr,ht,hs.2]
    have hρ := rho_correlation_loss hN2 h
    change 0≤1-osc N h ∧ 1-osc N h ≤ 2*π^2*(h:ℝ)^2/(3*(N:ℝ)^2) at hρ
    have he : 1-osc N h ≤ u*(h:ℝ)^2 := by
      apply hρ.2.trans
      rw [show (2*π^2*(h:ℝ)^2)/(3*(N:ℝ)^2) = (2*π^2/(3*(N:ℝ)^2))*(h:ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)
    have hf := offdiag_scalar ha ht ht' hρ.1 he
    have hh := mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr hC)
    unfold pairLoss
    linarith only [hf,hh]

#print axioms actual_minus_model_eq
#print axioms energy_le_capped_sum
end GBLinnikEnergyPairCaps
