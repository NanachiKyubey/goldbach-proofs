import GBLinnikSmallRowBound

open Real
noncomputable section
namespace GBLinnikSmallPhysicalParameters
open GBLinnikSmallScalar

def qfrac (q : ℕ) (Y : ℝ) : ℝ := (q:ℝ)/(cD*√Y)
def Umax (q : ℕ) (Y : ℝ) : ℝ := (2*π/cD)*√Y/(q:ℝ)
def Yof (N : ℕ) : ℝ := (N:ℝ)/(6/5)

lemma lower_log {N : ℕ}
    (hN : (2^13-2)*2^61+4*10^18<N) : 50 ≤ Real.log (Yof N) := by
  have hE : Real.exp 50≤(2.719:ℝ)^50 := by
    rw [show (50:ℝ)=(50:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le GBLinnikE2Scalar.e1_bounds.2 _
  have hNd : (18888854245460153466880:ℕ) < N := by simpa using hN
  have hN' : (18888854245460153466880:ℝ) < (N:ℝ) := by exact_mod_cast hNd
  have hY : (2.719:ℝ)^50 ≤ Yof N := by
    unfold Yof
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<6/5)).2
    have hA : (2.719:ℝ)^50*(6/5) ≤ 18888852552449028997120 := by norm_num
    linarith
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hE.trans hY))).2 (hE.trans hY)

lemma uparams {q : ℕ} [NeZero q] {Y : ℝ} (hY : 1<Y)
    (hQ : (q:ℝ) ≤ (23/2500:ℝ)*√Y) :
    let u := qfrac q Y
    let U := Umax q Y
    0<u ∧ u≤1/250 ∧ U = 2*π/(u*cD^2) ∧
      (q:ℝ)=u*cD*√Y ∧ U≤(2*π/cD)*√Y := by
  intro u U
  have hY' : 0<Y := by linarith
  have hc : 0<cD := by unfold cD; norm_num
  have hq : 0<(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast NeZero.pos q
  have hS : 0<√Y := Real.sqrt_pos.2 hY'
  refine ⟨div_pos hq (mul_pos hc hS),?_,?_,?_,?_⟩
  · unfold u qfrac
    apply (div_le_iff₀ (mul_pos hc hS)).2
    unfold cD
    convert hQ using 1 <;> ring
  · unfold U Umax u qfrac
    field_simp [hq.ne',hc.ne',hS.ne']
  · unfold u qfrac
    field_simp [hc.ne',hS.ne']
  · unfold U Umax
    exact div_le_self (by positivity) hq1

#print axioms lower_log
#print axioms uparams
end GBLinnikSmallPhysicalParameters
