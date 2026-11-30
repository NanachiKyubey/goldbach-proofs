import GBLinnikMGlobPoleBridge

open Real
namespace GBLinnikMGlobPointwise
open GBLinnikSmallPhysicalParameters GBLinnikSmallScalar
noncomputable section

def dirichletPiece (N q : ℕ) (β : ℝ) : ℂ :=
  if |β| ≤ 1/((q:ℝ)*QD (Yof N)) then pole q (Yof N) β else 0

def globalPiece (N q : ℕ) (β : ℝ) : ℂ :=
  if (q:ℝ) ≤ Qglob N ∧ |β| ≤ 1/(4*(q:ℝ)*Qglob N) then pole q (Yof N) β else 0

/-- For one common center, the residual is exactly one of cases 4–5,
or zero. Comparing distinct centers is a separate geometric step. -/
theorem same_center_transition {N q : ℕ} [NeZero q] {β : ℝ}
    (hN : (2^13-2)*2^61+4*10^18<N) (hmax : N≤2^143)
    (hqD : (q:ℝ)≤QD (Yof N)) :
    ‖dirichletPiece N q β - globalPiece N q β‖ ≤
      (if (q:ℝ) ≤ Qglob N then
        (7:ℝ)*cD/(2*π*(Yof N)^(1/4:ℝ)*Real.log (Yof N))
      else
        (299/40:ℝ)/(25*(6/5:ℝ)^(1/4:ℝ)*Real.log (Yof N))) *
      ((Yof N)^(3/4:ℝ)*Real.log (Yof N)) := by
  have hY : 0<Yof N := (by norm_num : (0:ℝ)<10^22).trans_le
    (GBLinnikCentralPrincipalGamma.physical_threshold hN)
  have hL : 0 < Real.log (Yof N) := lt_of_lt_of_le (by norm_num) (lower_log hN)
  by_cases hG : (q:ℝ)≤Qglob N
  · rw [if_pos hG]
    by_cases hd : |β|≤1/((q:ℝ)*QD (Yof N))
    · have hg := hd.trans (widths_nested (q:=q) hN)
      simp only [dirichletPiece,globalPiece,hd,hG,hg,and_self,if_true,sub_self,norm_zero]
      unfold cD
      positivity
    · by_cases hg : |β|≤1/(4*(q:ℝ)*Qglob N)
      · simp only [dirichletPiece,globalPiece,hd,hG,hg,and_self,if_true,if_false,zero_sub,norm_neg]
        exact shoulder_slab hN hmax hG (le_of_lt (lt_of_not_ge hd))
      · simp only [dirichletPiece,globalPiece,hd,hG,hg,true_and,if_false,sub_self,norm_zero]
        unfold cD
        positivity
  · rw [if_neg hG]
    by_cases hd : |β|≤1/((q:ℝ)*QD (Yof N))
    · simp only [dirichletPiece,globalPiece,hd,hG,false_and,if_true,if_false,sub_zero]
      exact large_q_slab hN hmax (le_of_lt (lt_of_not_ge hG)) hqD
    · simp only [dirichletPiece,globalPiece,hd,hG,false_and,if_false,sub_self,norm_zero]
      positivity

#print axioms same_center_transition
end
end GBLinnikMGlobPointwise
